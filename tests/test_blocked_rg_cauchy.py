"""Zero-float pytest suite mirroring all 5 Lean 4.36.0 modules of ARR-2026-70T922KQ6294MT24 (v2)."""

from __future__ import annotations

import json
import sys
from fractions import Fraction
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT / "src") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "src"))

import verify_zero_float as vzf  # noqa: E402


def test_suite_0_ast_zero_float() -> None:
    res = vzf.audit_zero_float_ast([
        REPO_ROOT / "src" / "verify_zero_float.py",
        REPO_ROOT / "tests" / "test_blocked_rg_cauchy.py",
    ])
    assert res["status"] == "PASS"
    assert res["violations"] == 0


def test_suite_1_coarse_marginal_tower() -> None:
    res = vzf.verify_coarse_marginal_tower()
    assert res["status"] == "PASS"
    assert res["dual_indicator_exact"] is True
    assert Fraction(res["total_coarse_l1"]) <= Fraction(res["delta0"]) + Fraction(res["delta1"])


def test_suite_2_transport_and_truncation() -> None:
    res = vzf.verify_transport_and_truncation()
    assert res["status"] == "PASS"
    assert Fraction(res["truncation_err"]) <= Fraction(res["sharp_osc_bound"])
    assert Fraction(res["sharp_osc_bound"]) < Fraction(res["v1_lemma_7_3_bound"])
    assert res["boltzmann_tilt_exact"] is True
    assert res["duhamel_M5_exact"] is True


def test_suite_3_blocking_floors_and_volume() -> None:
    res = vzf.verify_blocking_floors_and_volume()
    assert res["status"] == "PASS"
    assert res["pair_avg_sup_lip"] == "1"
    assert res["abelian_path_sup_lip"] == "2"
    assert res["uniform_avg_sum_I"] == "1"
    assert res["max_block_sum_I"] == "16"
    for row in res["volume_table_k0_to_8"]:
        assert Fraction(row["l2_root_times_4mk"]) == Fraction(1)


def test_suite_4_summability_and_v1_errata() -> None:
    res = vzf.verify_summability_and_v1_errata()
    assert res["status"] == "PASS"
    err = res["v1_remark_5_3"]
    assert err["exact_exponent_at_eps0"] == 1024
    assert err["v1_text_claimed"] == 210
    assert err["v1_abstract_claimed"] == 1668
    lo_eps = Fraction(err["tight_rational_bracket_1668"][0])
    hi_eps = Fraction(err["tight_rational_bracket_1668"][1])
    assert (2 * (1 + lo_eps)) ** 10 < 1668 < (2 * (1 + hi_eps)) ** 10


def test_summary_json_reproducibility() -> None:
    summary = vzf.run_all_suites()
    out_path = REPO_ROOT / "data" / "verification_summary.json"
    assert out_path.exists()
    on_disk = json.loads(out_path.read_text(encoding="utf-8"))
    assert on_disk == summary
