"""Zero-float pytest suite verifying AST compliance and all 5 exact algebraic suites."""
from __future__ import annotations

import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import ast_zero_float_audit
import exact_verify


def test_ast_zero_float_audit() -> None:
    assert ast_zero_float_audit.main() == 0


def test_suite1_plaquette_duality() -> None:
    res = exact_verify.verify_suite1_plaquette_duality()
    assert res["status"] == "PASS"
    assert res["gauss_invariant_dim_2x2"] == 16
    assert res["d4_invariance_verified"] is True


def test_suite2_perturbation_and_creutz() -> None:
    res = exact_verify.verify_suite2_perturbation_and_creutz()
    assert res["status"] == "PASS"
    assert res["E_sc"][0] == "-12"
    assert res["E_sc"][2] == "-1/2"
    assert res["E_wc"][2] == "-9"


def test_suite3_prescription_and_shared_vertex() -> None:
    res = exact_verify.verify_suite3_prescription_and_shared_vertex()
    assert res["status"] == "PASS"
    assert res["ghz4_sectors_2x2"] == 4
    assert res["F_ehs_2x2_g0_squared"] == "1/4"
    assert res["exact_factorization_3x2_g0"] is True


def test_suite4_universal_loop_algebra_bounds() -> None:
    res = exact_verify.verify_suite4_universal_loop_algebra_bounds()
    assert res["status"] == "PASS"
    assert res["coherence_derivative_identity_verified"] is True
    assert res["lw_ring_2x2_exact_F_petz_sq"] == "1/2"


def test_suite5_torus_self_duality() -> None:
    res = exact_verify.verify_suite5_torus_self_duality()
    assert res["status"] == "PASS"
    assert res["kramers_wannier_duality_exact"] is True
