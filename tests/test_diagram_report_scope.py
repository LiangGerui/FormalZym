from fractions import Fraction
from math import prod
import unittest
from unittest.mock import patch

import z3

from FormalZym.verification.categorical_diagrams import (
    CategoricalLawMorphism,
    QuantitySpec,
    TypedInterfaceObject,
    compose_parallel_tensor,
    compose_sequential,
    verify_diagram_commutativity,
)

class DiagramReportScopeTests(unittest.TestCase):
    def test_bounds_and_grid_examples_are_counterexamples(self):
        slope = Fraction(1, 2**22)
        self.assertEqual(slope.limit_denominator(1_000_000), 0)
        self.assertGreater(slope, Fraction(1, 10_000_000))
        nodes = tuple(Fraction(k, 4) for k in range(5))

        def sampled_polynomial(x):
            return prod(x - t for t in nodes)

        self.assertEqual([sampled_polynomial(t) for t in nodes], [0] * 5)
        self.assertEqual(sampled_polynomial(Fraction(1, 8)), Fraction(105, 32768))


    def test_duplicate_wire_names_are_rejected(self):
        wire = QuantitySpec("x", "1", 0.0, 1.0)
        with self.assertRaisesRegex(ValueError, "unique"):
            TypedInterfaceObject("invalid", (wire, wire))

    def test_inconclusive_z3_never_becomes_a_grid_success(self):
        box = TypedInterfaceObject("unit", (QuantitySpec("x", "1", 0.0, 1.0),))
        path = CategoricalLawMorphism.from_exact_affine("identity", box, box, {"x": (0, {"x": 1})})
        solver_type = z3.Solver
        checks = (
            ("admissible", path.verify_domain_admissibility),
            ("commutes", lambda: verify_diagram_commutativity(path, path)),
        )
        verdicts = (
            (1, z3.unknown, "z3_premise_unknown"),
            (1, z3.unsat, "z3_premise_unsatisfiable"),
            (2, z3.unknown, "z3_implication_unknown"),
        )

        for result_key, check in checks:
            for stop_at, interruption, reason in verdicts:
                with self.subTest(check=result_key, phase=reason):
                    calls = []
                    real_solver = solver_type()
                    original_check = real_solver.check

                    def interrupted_check(*args):
                        if len(calls) + 1 == stop_at:
                            calls.append(interruption)
                            return interruption
                        observed = original_check(*args)
                        calls.append(observed)
                        return observed

                    class SolverWithInterruption:
                        def __getattr__(self, name):
                            return getattr(real_solver, name)

                        def check(self):
                            return interrupted_check()

                        def reason_unknown(self):
                            return "controlled test interruption"

                    with patch.object(z3, "Solver", return_value=SolverWithInterruption()):
                        report = check()

                    self.assertFalse(report[result_key])
                    self.assertEqual(report["execution_status"], "execution_failed")
                    self.assertEqual(report["proof_scope"], "no_symbolic_conclusion")
                    self.assertEqual(report["reason"], reason)
                    self.assertEqual(len(calls), stop_at)
                    if stop_at == 2:
                        self.assertEqual(calls[0], z3.sat)

    def test_rational_result_is_not_a_floating_point_proof(self):
        box = TypedInterfaceObject("unit", (QuantitySpec("x", "1", 0.0, 1.0),))
        path = CategoricalLawMorphism.from_exact_affine("identity", box, box, {"x": (0, {"x": 1})})
        domain_report = path.verify_domain_admissibility()
        path_report = verify_diagram_commutativity(path, path, tol=0.125)
        self.assertTrue(domain_report["affine_z3_checked"])
        self.assertTrue(path_report["affine_z3_checked"])
        self.assertEqual(path_report["tested_tolerance"], 0.125)
        for report in (domain_report, path_report):
            self.assertEqual(report["proof_target"], "represented_rational_affine_model")
            self.assertFalse(report["floating_point_execution_proved"])


    def test_tensor_retains_prefix_when_target_box_is_reused(self):
        box = TypedInterfaceObject("unit", (QuantitySpec("x", "1", 0.0, 1.0),))
        shift = Fraction(1, 2**26)
        excursion = CategoricalLawMorphism.from_exact_affine("shift", box, box, {"x": (shift, {"x": 1})})
        reset = CategoricalLawMorphism.from_exact_affine("reset", box, box, {"x": (Fraction(1, 2), {})})
        identity = CategoricalLawMorphism.from_exact_affine("identity", box, box, {"x": (0, {"x": 1})})
        path = compose_sequential(excursion, reset, verify_admissibility=False)

        # The terminal map returns 1/2, but the earlier exact prefix reaches 1 + shift.
        self.assertTrue(box.contains({"x": float(1 + shift)}))  # finite-grid tolerance is not the box
        self.assertFalse(path.verify_domain_admissibility()["admissible"])
        for side, product in (
            ("L", compose_parallel_tensor(path, identity)),
            ("R", compose_parallel_tensor(identity, path)),
        ):
            with self.subTest(side=side):
                report = product.verify_domain_admissibility()
                self.assertFalse(report["admissible"])
                self.assertFalse(report["bounded_affine_domain_verified"])
                self.assertEqual(report["failed_output_wire"], f"{side}.x")
                self.assertEqual(report["max_image_bound"], float(1 + shift))

    def test_distinct_terminal_map_is_checked_on_the_reused_box(self):
        box = TypedInterfaceObject("unit", (QuantitySpec("x", "1", 0.0, 1.0),))
        shift = Fraction(1, 2**26)
        path = CategoricalLawMorphism(
            "staged affine form", box, box,
            lambda state: {"x": state["x"] + float(shift)},
            affine_bounds={"x": (shift, {"x": 1})},
            _affine_step_obligations=((box, {"x": (0, {"x": 1})}, box),),
        )
        report = path.verify_domain_admissibility()
        self.assertFalse(report["admissible"])
        self.assertEqual(report["failed_output_wire"], "x")
        self.assertEqual(report["max_image_bound"], float(1 + shift))


    def test_finite_terminal_scope_uses_the_left_grid_not_the_intersection(self):
        small = TypedInterfaceObject("small", (QuantitySpec("x", "1", 0, 1),))
        large = TypedInterfaceObject("large", (QuantitySpec("x", "1", 0, 2),))
        small_path = CategoricalLawMorphism("small constant", small, small, lambda _: {"x": Fraction(3, 5)})
        large_path = CategoricalLawMorphism("large constant", large, small, lambda _: {"x": Fraction(3, 5)})

        sampled_small = verify_diagram_commutativity(small_path, large_path, grid_points_per_dim=3, tol=0)
        self.assertEqual(sampled_small["proof_scope"], "finite_grid_check")
        self.assertEqual(sampled_small["verdict"], "verified")
        self.assertEqual(sampled_small["checked_grid_points"], 3)
        self.assertFalse(sampled_small["path_domains_verified"])
        self.assertFalse(sampled_small["equality_verified"])

        sampled_large = verify_diagram_commutativity(large_path, small_path, grid_points_per_dim=3, tol=0)
        self.assertEqual(sampled_large["execution_status"], "execution_failed")
        self.assertEqual(sampled_large["verdict"], "inconclusive")
        self.assertEqual(sampled_large["reason"], "domain_mismatch_on_sample")
        self.assertEqual(sampled_large["sample"], {"x": 2})
        self.assertEqual(sampled_large["checked_grid_points"], 2)
        self.assertFalse(sampled_large["commutes"])

    def test_empty_axis_product_has_a_sample_but_no_current_exact_box_uplift(self):
        unit = TypedInterfaceObject("empty axis product", ())
        path = CategoricalLawMorphism.from_exact_affine("empty-coordinate identity", unit, unit, {})
        self.assertEqual(unit.sample_admissible_grid(8), [{}])
        self.assertEqual(path({}), {})
        with patch.object(z3, "Solver", side_effect=AssertionError("zero-axis box is outside exact scope")) as solver:
            admissibility = path.verify_domain_admissibility(grid_points_per_dim=8)
            terminal = verify_diagram_commutativity(path, path, grid_points_per_dim=8, tol=0)
        solver.assert_not_called()
        for report in (admissibility, terminal):
            self.assertEqual(report["proof_scope"], "finite_grid_check")
            self.assertEqual(report["verdict"], "verified")
            self.assertEqual(report["checked_grid_points"], 1)
        self.assertFalse(admissibility["bounded_affine_domain_verified"])
        self.assertFalse(terminal["bounded_affine_commutativity_verified"])
        self.assertFalse(terminal["equality_verified"])
        self.assertFalse(terminal["path_domains_verified"])


if __name__ == "__main__":
    unittest.main()
