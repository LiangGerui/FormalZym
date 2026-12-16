"""Check report projection, active BER end-chemistry/conformal cascades, and abstract counterexamples."""
import argparse
import ast
from contextlib import redirect_stdout
from fractions import Fraction
import io
import json
from math import prod
from pathlib import Path
from typing import Optional, Tuple
import unittest

from FormalZym.verification import (
    ConformalEnzymeEnvelope,
    DNAEndChemistryState,
    build_ber_end_chemistry_cascade_diagram,
    compose_conformal_kinetic_cascade,
)

SOURCE = Path(__file__).resolve().parents[1] / "verification" / "categorical_diagrams.py"


def inert_report(certificate):
    tree = ast.parse(SOURCE.read_text(encoding="utf-8"))
    main = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == "main")
    scope = {
        "argparse": argparse,
        "json": json,
        "Optional": Optional,
        "Tuple": Tuple,
        "build_ber_pathway_string_diagram": lambda: {
            "admissibility_certificate": certificate,
            "lean_kernel_verified": False,
            "execution_status": "computation_completed" if certificate.get("admissible") else "execution_failed",
        },
    }
    unit = ast.Module(body=[main], type_ignores=[])
    exec(compile(unit, str(SOURCE), "exec"), scope)
    stdout = io.StringIO()
    with redirect_stdout(stdout):
        status = scope["main"](())
    return status, json.loads(stdout.getvalue())


class DiagramReportScopeTests(unittest.TestCase):
    def test_legacy_verifier_flag_is_not_published_as_a_proof(self):
        for certificate in (
            {"admissible": True, "universal_proof": True},
            {"admissible": True, "universal_proof": False},
            {"admissible": False},
        ):
            with self.subTest(certificate=certificate):
                rc, report = inert_report(certificate)
                self.assertEqual(rc, 0)
                self.assertIsNone(report["ber_universal_proof"])
                self.assertEqual(report["ber_universal_proof_status"], "not_established")
                self.assertIs(report["ber_reported_verifier_flag"], certificate.get("universal_proof"))
                self.assertIs(report["ber_admissible"], certificate["admissible"])
                self.assertIs(report["lean_kernel_verified"], False)
                self.assertEqual(
                    report["execution_status"],
                    "computation_completed" if certificate["admissible"] else "execution_failed",
                )
                self.assertEqual(report["admissibility_evidence"], "verifier_output_not_independent_validation")

    def test_active_ber_end_chemistry_and_conformal_kinetic_cascades(self):
        ber_diag = build_ber_end_chemistry_cascade_diagram(verify_with_lean=False)
        self.assertIs(ber_diag["verified"], True)
        self.assertIs(ber_diag["composable"], True)
        self.assertEqual(ber_diag["execution_status"], "computation_completed")

        s0 = DNAEndChemistryState("lesion_dsDNA", "intact_5p", "intact_3p", "uracil")
        s1 = DNAEndChemistryState("ap_site_dsDNA", "intact_5p", "intact_3p", "abasic")
        s2 = DNAEndChemistryState("gapped_dsDNA", "drp_5p", "oh_3p", "none")
        kin = compose_conformal_kinetic_cascade(
            [
                ConformalEnzymeEnvelope(
                    name="UDG",
                    substrate=s0,
                    product=s1,
                    vmax_lo_um_s=1.0,
                    vmax_hi_um_s=2.0,
                    km_lo_um=0.5,
                    km_hi_um=1.0,
                    alpha=0.05,
                    delta_g_kcal_mol=-4.5,
                    family_id="dna_repair_glycosylases",
                    ec_number="3.2.2.27",
                ),
                ConformalEnzymeEnvelope(
                    name="APE1",
                    substrate=s1,
                    product=s2,
                    vmax_lo_um_s=5.0,
                    vmax_hi_um_s=8.0,
                    km_lo_um=0.5,
                    km_hi_um=1.5,
                    alpha=0.05,
                    delta_g_kcal_mol=-5.0,
                    family_id="nucleases_dnase",
                    ec_number="3.1.25.1",
                ),
            ],
            verify_with_lean=False,
        )
        self.assertIs(kin["verified"], True)
        self.assertIs(kin["conformal_flux_safe"], True)
        self.assertEqual(kin["execution_status"], "computation_completed")

    def test_bounds_and_grid_examples_are_counterexamples(self):
        slope = Fraction(1, 2**22)
        self.assertEqual(slope.limit_denominator(1_000_000), 0)
        self.assertGreater(slope, Fraction(1, 10_000_000))
        nodes = tuple(Fraction(k, 4) for k in range(5))

        def sampled_polynomial(x):
            return prod(x - t for t in nodes)

        self.assertEqual([sampled_polynomial(t) for t in nodes], [0] * 5)
        self.assertEqual(sampled_polynomial(Fraction(1, 8)), Fraction(105, 32768))


if __name__ == "__main__":
    unittest.main()
