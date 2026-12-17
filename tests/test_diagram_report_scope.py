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


if __name__ == "__main__":
    unittest.main()
