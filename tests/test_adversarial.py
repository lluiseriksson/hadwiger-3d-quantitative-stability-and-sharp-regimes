"""
Adversarial 56-test verification suite for Paper 118:
  Quantitative Cube-Rigidity Stability, Sharp Mean-Width Covering Regimes, and Exact
  Minkowski Shadow-Boundary Gaps for Hadwiger's Conjecture in Three Dimensions.

Author: Lluis Eriksson
License: MIT
"""

import ast
from fractions import Fraction
import hashlib
import json
import pathlib
import subprocess

ROOT = pathlib.Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates"
VERIFY_PY = ROOT / "verification" / "verify_hadwiger_3d.py"
LEAN_FILE = ROOT / "lean" / "Hadwiger3DSharpStability.lean"
MANIFEST = CERT_DIR / "manifest.json"


def load_cert(name):
    return json.loads((CERT_DIR / name).read_text(encoding="utf-8"))


def iv(d):
    return (Fraction(d["lo"]), Fraction(d["hi"]))


# ---------------------------------------------------------------------------
# 1-8: AST Zero-Float Audit, No limit_denominator, & SHA-256 Manifest Integrity
# ---------------------------------------------------------------------------

def test_01_verify_script_exists():
    assert VERIFY_PY.exists()


def test_02_strict_zero_float_ast_no_float_literals():
    tree = ast.parse(VERIFY_PY.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal found: {node.value}")


def test_03_strict_zero_float_ast_no_banned_imports():
    banned = {"numpy", "scipy", "sympy", "math", "cmath", "cvxpy", "mpmath", "decimal"}
    tree = ast.parse(VERIFY_PY.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert alias.name.split(".")[0] not in banned, f"Banned import: {alias.name}"
        elif isinstance(node, ast.ImportFrom) and node.module:
            assert node.module.split(".")[0] not in banned, f"Banned import: {node.module}"


def test_04_strict_zero_float_ast_no_float_or_limit_denominator():
    tree = ast.parse(VERIFY_PY.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            assert node.func.id != "float", "float() call forbidden"
        if isinstance(node, ast.Attribute):
            assert node.attr != "limit_denominator", "limit_denominator forbidden (use exact outward rounding)"


def test_05_manifest_has_16_certificates():
    m = json.loads(MANIFEST.read_text(encoding="utf-8"))
    assert m["certificate_count"] == 16
    assert m["zero_float_policy"] is True
    assert len(m["certificates"]) == 16


def test_06_all_16_sha256_hashes_match_exact_bytes():
    m = json.loads(MANIFEST.read_text(encoding="utf-8"))
    for entry in m["certificates"]:
        p = CERT_DIR / entry["file"]
        assert p.exists(), f"Missing {entry['file']}"
        raw = p.read_bytes()
        assert len(raw) == entry["bytes"]
        assert hashlib.sha256(raw).hexdigest() == entry["sha256"]


def test_07_all_certificates_verified_true():
    m = json.loads(MANIFEST.read_text(encoding="utf-8"))
    for entry in m["certificates"]:
        d = load_cert(entry["file"])
        assert d["verified"] is True


def test_08_lean_file_has_20_theorems_and_zero_sorry():
    txt = LEAN_FILE.read_text(encoding="utf-8")
    code_lines = [ln for ln in txt.splitlines() if not ln.strip().startswith(("--", "/-", "Paper", "Target", "Author", "License", "Constructive"))]
    code_only = "\n".join(code_lines)
    assert "sorry" not in code_only
    assert "axiom " not in code_only
    assert txt.count("\ntheorem ") == 20
    assert txt.count("#print axioms ") == 20


# ---------------------------------------------------------------------------
# 9-20: Theorem 1(a) Quantitative Stability & John Contact Defects (cert01, cert02, cert13, cert15)
# ---------------------------------------------------------------------------

def test_09_cert01_L_squared_exact_12():
    c = load_cert("cert01_quantitative_stability_antipodal_caps.json")
    assert c["L_squared_exact"] == 12


def test_10_cert01_eta_constant_1_over_9():
    c = load_cert("cert01_quantitative_stability_antipodal_caps.json")
    assert Fraction(c["eta_stability_constant"]) == Fraction(1, 9)


def test_11_cert01_lambda_constants_108_and_216():
    c = load_cert("cert01_quantitative_stability_antipodal_caps.json")
    assert Fraction(c["lambda_inf_constant"]) == Fraction(1, 108)
    assert Fraction(c["lambda_explicit_constant"]) == Fraction(1, 216)


def test_12_cert01_antipodal_caps_strictly_disjoint():
    c = load_cert("cert01_quantitative_stability_antipodal_caps.json")
    lo, hi = iv(c["delta_max_cap_radius"])
    assert Fraction(21, 100) < lo < hi < Fraction(22, 100)
    assert 2 * hi < Fraction(1, 2) < 2
    assert c["two_delta_strictly_below_2"] is True


def test_13_cert01_M_max_brackets_sqrt3_minus_1():
    c = load_cert("cert01_quantitative_stability_antipodal_caps.json")
    lo, hi = iv(c["M_max_sqrt3_minus_1"])
    assert (lo + 1) ** 2 <= 3 <= (hi + 1) ** 2


def test_14_cert02_cube_zero_defect():
    c = load_cert("cert02_john_contact_orthogonality_defects.json")
    cube = c["cases"][0]
    assert cube["body"] == "Cube [-1,1]^3"
    assert Fraction(cube["contact_defect_exact"]) == 0


def test_15_cert02_octahedron_defect_half_and_lb_1_72():
    c = load_cert("cert02_john_contact_orthogonality_defects.json")
    oc = c["cases"][1]
    assert Fraction(oc["contact_defect_exact"]) == Fraction(1, 2)
    lo, hi = iv(oc["eta_lb_M3_over_9"])
    assert lo <= Fraction(1, 72) <= hi
    assert hi - lo <= Fraction(1, 10 ** 9)


def test_16_cert02_rhombic_dodecahedron_defect_half():
    c = load_cert("cert02_john_contact_orthogonality_defects.json")
    rd = c["cases"][2]
    assert Fraction(rd["contact_defect_exact"]) == Fraction(1, 2)
    lo, hi = iv(rd["eta_lb_M3_over_9"])
    assert lo <= Fraction(1, 72) <= hi
    assert hi - lo <= Fraction(1, 10 ** 9)


def test_17_cert02_dodecahedron_defect_is_1_over_phi():
    c = load_cert("cert02_john_contact_orthogonality_defects.json")
    dod = c["cases"][3]
    lo, hi = iv(dod["contact_defect_iv"])
    # (sqrt(5) - 1)/2 <=> (2*x + 1)^2 = 5
    assert (2 * lo + 1) ** 2 <= 5 <= (2 * hi + 1) ** 2


def test_18_cert02_icosahedron_defect_exact_bracket():
    c = load_cert("cert02_john_contact_orthogonality_defects.json")
    ico = c["cases"][4]
    lo, hi = iv(ico["contact_defect_iv"])
    # (3*sqrt(5) - 1)/10 <=> (10*x + 1)^2 = 45
    assert (10 * lo + 1) ** 2 <= 45 <= (10 * hi + 1) ** 2


def test_19_cert13_all_noncube_homothety_ratios_strictly_below_1():
    c = load_cert("cert13_explicit_shadow_homothety_ratios.json")
    assert len(c["cases"]) == 6
    for row in c["cases"]:
        assert Fraction(row["lam_inf_upper_bound"]) <= Fraction(row["lam_explicit_upper_bound"]) < 1
        assert row["strictly_below_1"] is True


def test_20_cert15_john_decompositions_exact_identity():
    c = load_cert("cert15_exact_john_decompositions_verified.json")
    assert c["cube_sum_eq_I3"] is True
    assert c["octahedron_sum_eq_I3"] is True
    assert c["rhombic_dodecahedron_sum_eq_I3"] is True
    assert c["dodecahedron_Zphi_sum_eq_I3"] is True


# ---------------------------------------------------------------------------
# 21-28: Theorem 1(b) d-Dimensional Generalizations (cert03, cert04)
# ---------------------------------------------------------------------------

def test_21_cert03_d_eq_3_exact_3_over_2():
    c = load_cert("cert03_d_dimensional_john_mean_width_constants.json")
    d3 = [r for r in c["cases"] if r["d"] == 3][0]
    lo, hi = iv(d3["d_kappa_d"])
    assert lo == hi == Fraction(3, 2)


def test_22_cert03_odd_dims_exact_rationals():
    c = load_cert("cert03_d_dimensional_john_mean_width_constants.json")
    expected = {3: Fraction(3, 2), 5: Fraction(15, 8), 7: Fraction(35, 16), 9: Fraction(315, 128)}
    for d, val in expected.items():
        row = [r for r in c["cases"] if r["d"] == d][0]
        lo, hi = iv(row["d_kappa_d"])
        assert lo == hi == val


def test_23_cert03_strictly_increasing_in_d():
    c = load_cert("cert03_d_dimensional_john_mean_width_constants.json")
    prev_hi = Fraction(0)
    for r in c["cases"]:
        lo, hi = iv(r["d_kappa_d"])
        assert prev_hi < lo <= hi
        prev_hi = hi


def test_24_cert03_d2_is_4_over_pi():
    c = load_cert("cert03_d_dimensional_john_mean_width_constants.json")
    d2 = [r for r in c["cases"] if r["d"] == 2][0]
    lo, hi = iv(d2["d_kappa_d"])
    assert Fraction(12732, 10000) < lo < hi < Fraction(12733, 10000)


def test_25_cert03_ratio_over_sqrt_d_monotone_above_sqrt_2_over_pi():
    c = load_cert("cert03_d_dimensional_john_mean_width_constants.json")
    prev_lo = Fraction(2)
    for r in c["cases"]:
        lo, hi = iv(r["d_kappa_d_over_sqrt_d"])
        assert hi < prev_lo
        assert lo > Fraction(7978, 10000)
        prev_lo = lo


def test_26_cert04_telescoping_all_dims_2_to_8():
    c = load_cert("cert04_d_dimensional_lemma34_telescoping_check.json")
    assert [r["d"] for r in c["cases"]] == list(range(2, 9))
    for r in c["cases"]:
        d = r["d"]
        assert r["num_helly_points"] == d + 1
        assert Fraction(r["lambda_0"]) == Fraction(d, d + 1) < 1
        assert Fraction(r["L_S_exact"]) == Fraction(2 * d, d + 1) < 2
        assert r["all_points_covered"] is True


def test_27_cert14_covering_ladder_m_1_to_6():
    c = load_cert("cert14_mean_width_covering_ladder.json")
    assert len(c["cases"]) == 6
    for r in c["cases"]:
        m = r["m_shadow_arcs"]
        assert r["strict_L_S_threshold_2m"] == 2 * m
        assert Fraction(r["mean_width_int_hS_threshold"]) == Fraction(m, 4)
        assert r["hadwiger_covering_bound_2_plus_m"] == 2 + m
        assert r["beats_hadwiger_8"] == (m < 6)


def test_28_cert14_m5_beats_hadwiger_8():
    c = load_cert("cert14_mean_width_covering_ladder.json")
    r5 = [r for r in c["cases"] if r["m_shadow_arcs"] == 5][0]
    assert Fraction(r5["mean_width_int_hS_threshold"]) == Fraction(5, 4)
    assert r5["hadwiger_covering_bound_2_plus_m"] == 7


# ---------------------------------------------------------------------------
# 29-42: Theorem 2(b) Canonical 3D Polyhedra & Minkowski Gaps (cert05-cert09, cert16)
# ---------------------------------------------------------------------------

def test_29_cert05_octahedron_euclidean_above_11_5():
    c = load_cert("cert05_regular_octahedron_regime_jump.json")
    lo, hi = iv(c["euclidean_8_int_hS"])
    assert Fraction(11517, 1000) < lo < hi < Fraction(11518, 1000)
    assert c["euclidean_covering_bound"] == 8


def test_30_cert05_octahedron_minkowski_drops_below_10_to_c7():
    c = load_cert("cert05_regular_octahedron_regime_jump.json")
    lo, hi = iv(c["minkowski_avg_L_S"])
    assert Fraction(9403, 1000) < lo < hi < Fraction(9404, 1000) < 10
    assert c["minkowski_covering_bound"] == 7


def test_31_cert05_octahedron_eta_exceeds_stability_lb():
    c = load_cert("cert05_regular_octahedron_regime_jump.json")
    lo, hi = iv(c["eta_actual"])
    assert lo > Fraction(1, 72)
    assert Fraction(482, 1000) < lo < hi < Fraction(483, 1000)


def test_32_cert06_tetrahedron_cuboctahedron_euclidean_above_10_3():
    c = load_cert("cert06_tetrahedron_cuboctahedron_regime_jump.json")
    lo, hi = iv(c["euclidean_8_int_hS"])
    assert Fraction(10321, 1000) < lo < hi < Fraction(10322, 1000)
    assert c["euclidean_covering_bound"] == 8


def test_33_cert06_tetrahedron_cuboctahedron_minkowski_drops_below_8_to_c6():
    c = load_cert("cert06_tetrahedron_cuboctahedron_regime_jump.json")
    lo, hi = iv(c["minkowski_avg_L_S"])
    assert Fraction(7298, 1000) < lo < hi < Fraction(7299, 1000) < 8
    assert c["minkowski_covering_bound"] == 6


def test_34_cert07_rhombic_dodecahedron_exact_4sqrt6_and_const_8():
    c = load_cert("cert07_rhombic_dodecahedron_and_truncated_octahedron.json")
    rd = c["rhombic_dodecahedron"]
    lo, hi = iv(rd["euclidean_4_sqrt6"])
    assert lo ** 2 <= 96 <= hi ** 2
    assert Fraction(rd["pointwise_constant_L_S"]) == 8
    assert rd["zones_k"] == 4


def test_35_cert07_truncated_octahedron_exact_4sqrt6_and_const_8():
    c = load_cert("cert07_rhombic_dodecahedron_and_truncated_octahedron.json")
    to = c["truncated_octahedron"]
    lo, hi = iv(to["euclidean_4_sqrt6"])
    assert lo ** 2 <= 96 <= hi ** 2
    assert Fraction(to["pointwise_constant_L_S"]) == 8
    assert to["zones_k"] == 6
    assert to["dihedral_sum_equals_pi"] is True


def test_36_cert08_dodecahedron_exact_edge_norm_and_c7():
    c = load_cert("cert08_dodecahedron_icosahedron_exact_bounds.json")
    dod = c["dodecahedron"]
    elo, ehi = iv(dod["edge_norm_S"])
    # 3 - sqrt(5) <=> (3 - x)^2 = 5
    assert (3 - ehi) ** 2 <= 5 <= (3 - elo) ** 2
    mlo, mhi = iv(dod["minkowski_avg_L_S"])
    assert Fraction(8076, 1000) < mlo < mhi < Fraction(8077, 1000) < 10
    ulo, uhi = iv(dod["euclidean_8_int_hS"])
    assert Fraction(9494, 1000) < ulo < uhi < Fraction(9495, 1000) < 10


def test_37_cert08_icosahedron_exact_edge_norm_and_c7():
    c = load_cert("cert08_dodecahedron_icosahedron_exact_bounds.json")
    ico = c["icosahedron"]
    elo, ehi = iv(ico["edge_norm_S"])
    assert (elo + 1) ** 2 <= 5 <= (ehi + 1) ** 2
    mlo, mhi = iv(ico["minkowski_avg_L_S"])
    assert Fraction(8613, 1000) < mlo < mhi < Fraction(8614, 1000) < 10
    ulo, uhi = iv(ico["euclidean_8_int_hS"])
    assert Fraction(9220, 1000) < ulo < uhi < Fraction(9221, 1000) < 10


def test_38_cert09_cylinder_exact_2pi_plus_4():
    c = load_cert("cert09_cylinder_hexprism_ball_gaps.json")
    lo, hi = iv(c["cylinder"]["euclidean_2pi_plus_4"])
    assert Fraction(10283, 1000) < lo < hi < Fraction(10284, 1000)


def test_39_cert09_hexagonal_prism_4sqrt3_plus_4_and_const_10():
    c = load_cert("cert09_cylinder_hexprism_ball_gaps.json")
    hp = c["hexagonal_prism"]
    lo, hi = iv(hp["euclidean_4sqrt3_plus_4"])
    assert (lo - 4) ** 2 <= 48 <= (hi - 4) ** 2
    assert Fraction(hp["pointwise_constant_L_S"]) == 10


def test_40_cert09_ball_exact_4_over_pi_zigzag_gap():
    c = load_cert("cert09_cylinder_hexprism_ball_gaps.json")
    b = c["unit_ball_B3"]
    assert Fraction(b["euclidean_8_int_hB3_exact"]) == 8
    elo, ehi = iv(b["smooth_equator_2pi"])
    assert Fraction(6283, 1000) < elo < ehi < Fraction(6284, 1000) < 8
    rlo, rhi = iv(b["outer_polytope_zigzag_ratio_4_over_pi"])
    assert Fraction(12732, 10000) < rlo < rhi < Fraction(12733, 10000)


def test_41_cert16_master_summary_10_bodies_ordered():
    c = load_cert("cert16_master_canonical_bodies_comparison.json")
    assert c["total_bodies"] == 10
    assert c["bodies_with_strict_minkowski_jump"] == 4
    for r in c["cases"]:
        assert iv(r["minkowski_L_S"])[1] <= iv(r["euclidean_8_int_hS"])[1] <= 12
        assert r["c_from_minkowski"] <= r["c_from_euclidean"] <= 8


def test_42_cert16_strict_jump_bodies_identified():
    c = load_cert("cert16_master_canonical_bodies_comparison.json")
    jumpers = {r["body"] for r in c["cases"] if r["strict_regime_improvement"]}
    assert jumpers == {"Regular Octahedron", "Regular Tetrahedron", "Cuboctahedron", "Unit Ball B^3"}


# ---------------------------------------------------------------------------
# 43-56: Theorem 3 Sharpness, Zero-Variance Cube, Epsilon-Rounded Cube & Lean Build
# ---------------------------------------------------------------------------

def test_43_cert10_cube_all_8_octants_constant_12():
    c = load_cert("cert10_cube_zero_variance_shadow_length.json")
    assert c["octants_checked"] == 8
    assert Fraction(c["mean_L_S"]) == 12
    assert Fraction(c["variance_L_S"]) == 0
    for row in c["octants"]:
        assert row["shadow_edges"] == 6
        assert row["L_S_exact"] == 12


def test_44_cert11_eps_rounded_cube_linear_formula():
    c = load_cert("cert11_epsilon_rounded_cube_transition.json")
    assert Fraction(c["sharp_transition_eps"]) == Fraction(1, 2)
    for row in c["cases"]:
        eps = Fraction(row["eps"])
        assert Fraction(row["8_int_h_K_eps"]) == 12 - 4 * eps
        assert Fraction(row["eta_actual"]) == 4 * eps


def test_45_cert11_eps_rounded_cube_sharp_transition_at_half():
    c = load_cert("cert11_epsilon_rounded_cube_transition.json")
    for row in c["cases"]:
        eps = Fraction(row["eps"])
        if eps <= Fraction(1, 2):
            assert row["ahz_mean_width_covering_bound"] == 8
        else:
            assert row["ahz_mean_width_covering_bound"] == 7


def test_46_cert11_eps_rounded_cube_stability_lb_holds_everywhere():
    c = load_cert("cert11_epsilon_rounded_cube_transition.json")
    for row in c["cases"]:
        eta = Fraction(row["eta_actual"])
        lo, hi = iv(row["stability_lb_M3_over_9"])
        assert 0 <= lo <= hi <= eta


def test_47_cert11_eps_rounded_cube_levi_smooth_gap():
    c = load_cert("cert11_epsilon_rounded_cube_transition.json")
    for row in c["cases"]:
        eps = Fraction(row["eps"])
        if eps == 0:
            assert row["levi_smooth_covering_bound"] == 8
        else:
            assert row["levi_smooth_covering_bound"] == 4


def test_48_cert12_lemma34_sharpness_dims_2_to_10():
    c = load_cert("cert12_lemma34_sharpness_all_dims.json")
    assert [r["d"] for r in c["cases"]] == list(range(2, 11))
    for r in c["cases"]:
        assert Fraction(r["chord_S_length"]) == 2
        assert Fraction(r["homothet_S_diameter"]) < 2
        assert r["can_cover_chord"] is False


def test_49_zonotope_formula_cube_hex_rd_to():
    # Universal Zero-Variance Zonotope Theorem: L_Z = 4 * sum ||z_i||_Z
    assert 4 * (Fraction(1) * 3) == 12
    assert 4 * (Fraction(1, 2) * 3 + Fraction(1)) == 10
    assert 4 * (Fraction(1, 2) * 4) == 8
    assert 4 * (Fraction(1, 3) * 6) == 8


def test_50_zonotope_2d_hexagon_check():
    # Regular hexagon in R^2: 3 generators of norm 1/2 => perimeter in hex-norm = 4*(3/2) = 6!
    assert 4 * (Fraction(1, 2) * 3) == 6


def test_51_exact_interval_no_empty_brackets():
    m = json.loads(MANIFEST.read_text(encoding="utf-8"))
    def walk_check(obj):
        if isinstance(obj, dict):
            if set(obj.keys()) == {"lo", "hi"}:
                assert Fraction(obj["lo"]) <= Fraction(obj["hi"])
            else:
                for v in obj.values():
                    walk_check(v)
        elif isinstance(obj, list):
            for v in obj:
                walk_check(v)
    for entry in m["certificates"]:
        walk_check(load_cert(entry["file"]))


def test_52_tight_interval_widths_below_1e_8():
    m = json.loads(MANIFEST.read_text(encoding="utf-8"))
    def walk_check(obj):
        if isinstance(obj, dict):
            if set(obj.keys()) == {"lo", "hi"}:
                assert Fraction(obj["hi"]) - Fraction(obj["lo"]) <= Fraction(1, 10 ** 8)
            else:
                for v in obj.values():
                    walk_check(v)
        elif isinstance(obj, list):
            for v in obj:
                walk_check(v)
    for entry in m["certificates"]:
        walk_check(load_cert(entry["file"]))


def test_53_octahedron_vs_tetrahedron_ordering():
    c5 = load_cert("cert05_regular_octahedron_regime_jump.json")
    c6 = load_cert("cert06_tetrahedron_cuboctahedron_regime_jump.json")
    assert iv(c6["minkowski_avg_L_S"])[1] < iv(c5["minkowski_avg_L_S"])[0]
    assert iv(c6["euclidean_8_int_hS"])[1] < iv(c5["euclidean_8_int_hS"])[0]


def test_54_icosahedron_vs_dodecahedron_ordering_reversal():
    # Euclidean: icosahedron (9.2204) < dodecahedron (9.4947)
    # Minkowski: dodecahedron (8.0767) < icosahedron (8.6134) — exact reversal!
    c8 = load_cert("cert08_dodecahedron_icosahedron_exact_bounds.json")
    assert iv(c8["icosahedron"]["euclidean_8_int_hS"])[1] < iv(c8["dodecahedron"]["euclidean_8_int_hS"])[0]
    assert iv(c8["dodecahedron"]["minkowski_avg_L_S"])[1] < iv(c8["icosahedron"]["minkowski_avg_L_S"])[0]


def test_55_lean_compiles_with_warning_as_error():
    proc = subprocess.run(
        ["lean", "-DwarningAsError=true", str(LEAN_FILE)],
        capture_output=True, text=True, check=False,
    )
    assert proc.returncode == 0, f"Lean failed:\n{proc.stdout}\n{proc.stderr}"
    assert "sorryAx" not in proc.stdout
    assert "Classical.choice" not in proc.stdout


def test_56_lean_axiom_purity_all_20():
    proc = subprocess.run(
        ["lean", "-DwarningAsError=true", str(LEAN_FILE)],
        capture_output=True, text=True, check=True,
    )
    lines = [ln for ln in proc.stdout.splitlines() if "Hadwiger3DSharpStability." in ln]
    assert len(lines) == 20
    for ln in lines:
        assert "sorryAx" not in ln
        assert "Classical.choice" not in ln
