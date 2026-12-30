import StellatedTower.EhrhartDefs
import StellatedTower.EhrhartCentered
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# StellatedTower.EhrhartLemmaA — Constructive-Interference Lower Bound for `h*(T_+^(d); z_k)`

For ALL `d ≥ 63` (`n = d + 1 ≥ 64`) and ALL `1 ≤ k ≤ d / 2`, at the explicit trigonometric
point `z_k = trigPoint d k = -(trigRatio d k)^(d + 1)`:

  `(-1)^k * (hStar_T d).eval z_k / (1 + (trigRatio d k)^(d + 1))^(d + 1)`
    `> (1 / (d + 1)) * (sin((k + 1)π/(d + 1)) / sin(π/(d + 1)))^(d + 1)`.

Equivalently, multiplying by `r_k^{n/2} > 0`:
  `(-1)^k * F_T(d, r_k) > (1 / 2) * L_T(d, k)`.

The proof is completely elementary (zero third derivatives, zero integrals):
- Exact multisection decomposition from `EhrhartCentered.hStar_T_multisection`,
- Exact closed-form leading pair `m = 0, n - 1` yielding `+(2 / n) L_0`,
- Exact ratio `|T_m| / L_0 = (1 + 4 A_k B_m)^{-n/2}`,
- Case A1 (`k ≥ (4/5) √n`): quadratic-exponent geometric sum `< 0.32 < 0.5`,
- Case A2 (`1 ≤ k < (4/5) √n`): single first-derivative MVT bound on `k θ - φ(θ)` showing
  `Re(T_m) ≥ 0` whenever `√(k(k+1)) (2m + 1) ≤ (47/100) n^{2/3}`, plus a 3-line geometric
  series bound on the remaining tail `< 0.29 < 0.5`.
-/

namespace StellatedTower.Ehrhart

open Real Complex
open scoped BigOperators

/-! ## 1. Elementary Real Analytic Inequalities -/

/-- `(√x)^m = √(x^m)` for `x ≥ 0`. -/
lemma sqrt_pow_eq {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    (Real.sqrt x) ^ m = Real.sqrt (x ^ m) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ih, ← Real.sqrt_mul (pow_nonneg hx k)]

/-- `sin x ≥ x - x^3 / 6` for all `x ≥ 0`. -/
lemma sin_ge_sub_cube_div_six {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  have hcos : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := by
    intro t ht
    let g : ℝ → ℝ := fun u => Real.cos u - (1 - u ^ 2 / 2)
    have hgd : ∀ u : ℝ, HasDerivAt g (u - Real.sin u) u := fun u => by
      have h1d := Real.hasDerivAt_cos u
      have h2d : HasDerivAt (fun v : ℝ => 1 - v ^ 2 / 2) (-u) u := by
        have := ((hasDerivAt_pow 2 u).div_const 2).const_sub 1
        convert this using 1; ring
      have hs := h1d.fun_sub h2d
      convert hs using 1; ring
    have hmono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ => (hgd u).continuousAt.continuousWithinAt)
        (fun u _ => (hgd u).differentiableAt.differentiableWithinAt) ?_
      intro u hu
      rw [(hgd u).deriv]
      linarith [Real.sin_le (le_of_lt (show (0 : ℝ) < u from by simpa using hu))]
    have hle := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    dsimp [g] at hle
    rw [Real.cos_zero] at hle
    linarith
  let f : ℝ → ℝ := fun u => Real.sin u - (u - u ^ 3 / 6)
  have hfd : ∀ u : ℝ, HasDerivAt f (Real.cos u - (1 - u ^ 2 / 2)) u := fun u => by
    have h1d := Real.hasDerivAt_sin u
    have h2d : HasDerivAt (fun v : ℝ => v - v ^ 3 / 6) (1 - u ^ 2 / 2) u := by
      have := (hasDerivAt_id' u).fun_sub ((hasDerivAt_pow 3 u).div_const 6)
      convert this using 1; ring
    exact h1d.fun_sub h2d
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ => (hfd u).continuousAt.continuousWithinAt)
      (fun u _ => (hfd u).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    rw [(hfd u).deriv]
    have hu0 : 0 ≤ u := le_of_lt (by simpa using hu)
    linarith [hcos u hu0]
  have hle := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  dsimp [f] at hle
  rw [Real.sin_zero] at hle
  linarith

/-- Elementary `0.693 < Real.log 2`. -/
lemma log_two_gt_693 : (693 : ℝ) / 1000 < Real.log 2 :=
  lt_trans (by norm_num) Real.log_two_gt_d9

/-- Elementary `Real.log 2 < 694 / 1000`. -/
lemma log_two_lt_694 : Real.log 2 < (694 : ℝ) / 1000 :=
  lt_trans Real.log_two_lt_d9 (by norm_num)

/-- Concavity of `log(1 + u)` on `[0, 1]`: `(log 2) * u ≤ log(1 + u)` for `0 ≤ u ≤ 1`. -/
lemma log_two_mul_le_log_one_add {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.log 2 * u ≤ Real.log (1 + u) := by
  let g : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log 2 * t
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_gt_693
  have hlog2_lt1 : Real.log 2 < 1 := lt_trans log_two_lt_694 (by norm_num)
  have hgd : ∀ t : ℝ, 0 ≤ t → HasDerivAt g ((1 + t)⁻¹ - Real.log 2) t := fun t ht => by
    have h1 : HasDerivAt (fun v : ℝ => 1 + v) 1 t := by
      simpa using (hasDerivAt_id' t).const_add 1
    have hlog : HasDerivAt (fun v : ℝ => Real.log (1 + v)) (1 / (1 + t)) t :=
      h1.log (by linarith)
    have hlin : HasDerivAt (fun v : ℝ => Real.log 2 * v) (Real.log 2) t := by
      simpa using (hasDerivAt_id' t).const_mul (Real.log 2)
    have hs := hlog.fun_sub hlin
    convert hs using 1; rw [one_div]
  let c : ℝ := (Real.log 2)⁻¹ - 1
  have hc0 : 0 ≤ c := by
    dsimp [c]; have : 1 < (Real.log 2)⁻¹ := (one_lt_inv₀ hlog2_pos).mpr hlog2_lt1; linarith
  have hc1 : c ≤ 1 := by
    dsimp [c]
    have hhalf : (1 : ℝ) / 2 < Real.log 2 := lt_trans (by norm_num) log_two_gt_693
    have : (Real.log 2)⁻¹ < 2 := by
      rw [inv_lt_comm₀ hlog2_pos zero_lt_two]; linarith
    linarith
  by_cases huc : u ≤ c
  · have hmono : MonotoneOn g (Set.Icc 0 c) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 c)
        (fun t ht => (hgd t ht.1).continuousAt.continuousWithinAt)
        (fun t ht => (hgd t (interior_subset ht).1).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have htI := interior_subset ht
      rw [(hgd t htI.1).deriv, sub_nonneg]
      have h1t : 1 + t ≤ (Real.log 2)⁻¹ := by dsimp [c] at htI; linarith [htI.2]
      have hpos : 0 < 1 + t := by linarith [htI.1]
      rw [le_inv_comm₀ hlog2_pos hpos]; exact h1t
    have hle := hmono (Set.left_mem_Icc.mpr hc0) ⟨hu0, huc⟩ hu0
    dsimp [g] at hle; simp at hle; linarith
  · have hcu : c ≤ u := le_of_not_ge huc
    have hanti : AntitoneOn g (Set.Icc c 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc c 1)
        (fun t ht => (hgd t (le_trans hc0 ht.1)).continuousAt.continuousWithinAt)
        (fun t ht => (hgd t (le_trans hc0 (interior_subset ht).1)).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have htI := interior_subset ht
      rw [(hgd t (le_trans hc0 htI.1)).deriv, sub_nonpos]
      have h1t : (Real.log 2)⁻¹ ≤ 1 + t := by dsimp [c] at htI; linarith [htI.1]
      have hpos : 0 < 1 + t := by linarith [hc0, htI.1]
      rw [inv_le_comm₀ hpos hlog2_pos]; exact h1t
    have hle := hanti ⟨hcu, hu1⟩ (Set.right_mem_Icc.mpr hc1) hu1
    dsimp [g] at hle
    have h11 : (1 : ℝ) + 1 = 2 := by norm_num
    rw [h11, mul_one, sub_self] at hle
    linarith

/-- Elementary bound `(1 + x)⁻¹ ^ (n/2) ≤ exp(-(n/2) * (log 2) * x)` for `0 ≤ x ≤ 1`. -/
lemma inv_one_add_rpow_le_exp {n : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ((1 + x) ^ n)⁻¹ ≤ Real.exp (-((n : ℝ) * Real.log 2 * x)) := by
  have h1x : 0 < 1 + x := by linarith
  have hlog : Real.log 2 * x ≤ Real.log (1 + x) := log_two_mul_le_log_one_add hx0 hx1
  have hexp : Real.exp ((n : ℝ) * Real.log 2 * x) ≤ (1 + x) ^ n := by
    rw [← Real.exp_log (pow_pos h1x n), Real.log_pow]
    apply Real.exp_le_exp.mpr
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  rw [Real.exp_neg]
  exact (inv_le_inv₀ (pow_pos h1x n) (Real.exp_pos _)).mpr hexp

/-- Elementary `exp(-x) ≤ (1 + x / 4)⁻¹ ^ 4` for `x ≥ 0`. -/
lemma exp_neg_le_inv_quartic {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ ((1 + x / 4) ^ 4)⁻¹ := by
  have h1 : 1 + x / 4 ≤ Real.exp (x / 4) := by linarith [Real.add_one_le_exp (x / 4)]
  have h4 : (1 + x / 4) ^ 4 ≤ Real.exp x := by
    calc (1 + x / 4) ^ 4 ≤ (Real.exp (x / 4)) ^ 4 := pow_le_pow_left₀ (by linarith) h1 4
      _ = Real.exp ((4 : ℕ) * (x / 4)) := by rw [Real.exp_natCast_mul]
      _ = Real.exp x := by congr 1; push_cast; ring
  rw [Real.exp_neg]
  exact (inv_le_inv₀ (Real.exp_pos x) (by positivity)).mpr h4

/-- `1 / (1 - exp(-x)) ≤ 1 + 1 / x` for all `x > 0`. -/
lemma inv_one_sub_exp_neg_le {x : ℝ} (hx : 0 < x) :
    (1 - Real.exp (-x))⁻¹ ≤ 1 + x⁻¹ := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hpos_den : 0 < 1 - Real.exp (-x) := by
    have : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
    linarith
  rw [inv_le_iff_one_le_mul₀ hpos_den]
  have hexp_neg : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos x) (by linarith)).mpr h1
  have hmul : (1 - (1 + x)⁻¹) * (1 + x⁻¹) = 1 := by
    have hx1 : 1 + x ≠ 0 := by linarith
    field_simp [hx.ne', hx1]; ring
  calc (1 : ℝ) = (1 - (1 + x)⁻¹) * (1 + x⁻¹) := hmul.symm
    _ ≤ (1 - Real.exp (-x)) * (1 + x⁻¹) := by gcongr
    _ = (1 + x⁻¹) * (1 - Real.exp (-x)) := mul_comm _ _

/-! ## 2. Exact Trigonometric Ratios, Leading Pair, and Magnitude Ratios -/

lemma trigRatio_bounds {d k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ d / 2) :
    0 < trigRatio d k ∧ trigRatio d k ≤ 1 := by
  unfold trigRatio
  let n : ℕ := d + 1
  have hn : (0 : ℝ) < (n : ℝ) := by positivity
  have h1pos : 0 < Real.sin ((k : ℝ) * Real.pi / (n : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
      rw [div_lt_iff₀ hn]
      have : (k : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : k < n)
      nlinarith [Real.pi_pos])
  have h2pos : 0 < Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
      rw [div_lt_iff₀ hn]
      have : ((k + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : k + 1 < n)
      nlinarith [Real.pi_pos])
  refine ⟨div_pos h1pos h2pos, (div_le_one h2pos).mpr ?_⟩
  have hk_pi2 : (k : ℝ) * Real.pi / (n : ℝ) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hn zero_lt_two]
    have : (2 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * k ≤ n)
    nlinarith [Real.pi_pos]
  by_cases hle : ((k + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) ≤ Real.pi / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos, show 0 ≤ (k : ℝ) * Real.pi / (n : ℝ) by positivity])
      hle (by
        apply div_le_div_of_nonneg_right _ hn.le
        have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith [Real.pi_pos])
  · have hsymm : Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) =
        Real.sin (Real.pi - ((k + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) := (Real.sin_pi_sub _).symm
    rw [hsymm]
    have hgt : Real.pi / 2 < ((k + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) := lt_of_not_ge hle
    have hle_rhs : (k : ℝ) * Real.pi / (n : ℝ) ≤ Real.pi - ((k + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) := by
      have h2k1 : (2 * k + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * k + 1 ≤ n)
      rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hn]
      push_cast; nlinarith [Real.pi_pos]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos, show 0 ≤ (k : ℝ) * Real.pi / (n : ℝ) by positivity])
      (by linarith) hle_rhs

lemma trigRatio_lt_one_of_two_mul_lt {d k : ℕ} (hk1 : 1 ≤ k) (hklt : 2 * k < d) :
    trigRatio d k < 1 := by
  unfold trigRatio
  let n : ℕ := d + 1
  have hn : (0 : ℝ) < (n : ℝ) := by positivity
  have h2pos : 0 < Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
      rw [div_lt_iff₀ hn]
      have : ((k + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : k + 1 < n)
      nlinarith [Real.pi_pos])
  rw [div_lt_one h2pos]
  by_cases hle : ((k + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) ≤ Real.pi / 2
  · exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos, show 0 ≤ (k : ℝ) * Real.pi / (n : ℝ) by positivity])
      hle (by
        apply div_lt_div_of_pos_right _ hn
        have : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith [Real.pi_pos])
  · have hsymm : Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) =
        Real.sin (Real.pi - ((k + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) := (Real.sin_pi_sub _).symm
    rw [hsymm]
    have hgt : Real.pi / 2 < ((k + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) := lt_of_not_ge hle
    have hlt_rhs : (k : ℝ) * Real.pi / (n : ℝ) < Real.pi - ((k + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) := by
      have h2k1 : (2 * k + 1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 * k + 1 < n)
      rw [lt_sub_iff_add_lt, ← add_div, div_lt_iff₀ hn]
      push_cast; nlinarith [Real.pi_pos]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos, show 0 ≤ (k : ℝ) * Real.pi / (n : ℝ) by positivity])
      (by linarith) hlt_rhs

lemma trigRatio_strictMono {d : ℕ} {a b : ℕ} (hab : a < b) (hb : b ≤ d / 2) :
    trigRatio d a < trigRatio d b := by
  unfold trigRatio
  let n : ℕ := d + 1
  have hn : (0 : ℝ) < (n : ℝ) := by positivity
  have hha : 0 < Real.sin (((a + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
      rw [div_lt_iff₀ hn]
      have : ((a + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : a + 1 < n)
      nlinarith [Real.pi_pos])
  have hhb : 0 < Real.sin (((b + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
      rw [div_lt_iff₀ hn]
      have : ((b + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : b + 1 < n)
      nlinarith [Real.pi_pos])
  rw [div_lt_div_iff₀ hha hhb]
  -- sin(a h) sin((b+1) h) < sin(b h) sin((a+1) h)
  -- Since sin(b h) sin((a+1) h) - sin(a h) sin((b+1) h) = sin((b - a) h) sin(h) > 0!
  let h : ℝ := Real.pi / (n : ℝ)
  have hdiff : Real.sin ((b : ℝ) * h) * Real.sin (((a + 1 : ℕ) : ℝ) * h) -
      Real.sin ((a : ℝ) * h) * Real.sin (((b + 1 : ℕ) : ℝ) * h) =
      Real.sin (((b - a : ℕ) : ℝ) * h) * Real.sin h := by
    have h1 := Real.cos_sub ((b : ℝ) * h) (((a + 1 : ℕ) : ℝ) * h)
    have h2 := Real.cos_add ((b : ℝ) * h) (((a + 1 : ℕ) : ℝ) * h)
    have h3 := Real.cos_sub ((a : ℝ) * h) (((b + 1 : ℕ) : ℝ) * h)
    have h4 := Real.cos_add ((a : ℝ) * h) (((b + 1 : ℕ) : ℝ) * h)
    have h5 := Real.cos_sub (((b - a : ℕ) : ℝ) * h) h
    have h6 := Real.cos_add (((b - a : ℕ) : ℝ) * h) h
    have heq1 : (b : ℝ) * h - ((a + 1 : ℕ) : ℝ) * h = ((b - a : ℕ) : ℝ) * h - h := by
      rw [Nat.cast_sub hab.le]; push_cast; ring
    have heq2 : (a : ℝ) * h - ((b + 1 : ℕ) : ℝ) * h = -(((b - a : ℕ) : ℝ) * h + h) := by
      rw [Nat.cast_sub hab.le]; push_cast; ring
    have heq3 : (b : ℝ) * h + ((a + 1 : ℕ) : ℝ) * h = (a : ℝ) * h + ((b + 1 : ℕ) : ℝ) * h := by
      push_cast; ring
    rw [heq1] at h1
    rw [heq2, Real.cos_neg] at h3
    rw [heq3] at h2
    linarith
  have hpos1 : 0 < Real.sin (((b - a : ℕ) : ℝ) * h) :=
    Real.sin_pos_of_pos_of_lt_pi (by
      have : (0 : ℝ) < ((b - a : ℕ) : ℝ) := by exact_mod_cast (show 0 < b - a by omega)
      dsimp [h]; positivity)
      (by
        dsimp [h]; rw [mul_div_assoc', div_lt_iff₀ hn]
        have : ((b - a : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : b - a < n)
        nlinarith [Real.pi_pos])
  have hpos2 : 0 < Real.sin h :=
    Real.sin_pos_of_pos_of_lt_pi (by dsimp [h]; positivity) (by
      dsimp [h]; rw [div_lt_iff₀ hn]
      have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      nlinarith [Real.pi_pos])
  have hprod : 0 < Real.sin (((b - a : ℕ) : ℝ) * h) * Real.sin h := mul_pos hpos1 hpos2
  have hrewrite1 : ∀ x : ℝ, x * Real.pi / ((d + 1 : ℕ) : ℝ) = x * h := fun x => by dsimp [h, n]; ring
  have hrewrite2 : ∀ x : ℝ, x * Real.pi / (n : ℝ) = x * h := fun x => by dsimp [h]; ring
  simp_rw [hrewrite1, hrewrite2]
  linarith

/-- Exact phase-amplitude decomposition of `(1 - r e^{i θ})^{-n}` for `r ∈ (0, 1]` and `θ ∈ (0, π]`. -/
private lemma complex_inv_pow_re {n : ℕ} {r θ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi) :
    let D : ℝ := 1 - 2 * r * Real.cos θ + r ^ 2
    let φ : ℝ := Real.arctan (r * Real.sin θ / (1 - r * Real.cos θ))
    0 < D ∧
    ((1 - (r : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ ^ n).re =
      (D ^ n)⁻¹.sqrt * Real.cos ((n : ℝ) * φ) := by
  intro D φ
  have hcos_lt1 : Real.cos θ < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθpi hθ0
    simpa [Real.cos_zero] using h
  have hre_pos : 0 < 1 - r * Real.cos θ := by nlinarith
  have hD_eq : D = (1 - r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 := by
    dsimp [D]
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hD_pos : 0 < D := by rw [hD_eq]; positivity
  refine ⟨hD_pos, ?_⟩
  let u : ℝ := r * Real.sin θ / (1 - r * Real.cos θ)
  have h1u2 : 1 + u ^ 2 = D / (1 - r * Real.cos θ) ^ 2 := by
    dsimp [u]; rw [hD_eq]; field_simp [hre_pos.ne']
  have hsqrt_1u2 : Real.sqrt (1 + u ^ 2) = Real.sqrt D / (1 - r * Real.cos θ) := by
    rw [h1u2, Real.sqrt_div hD_pos.le, Real.sqrt_sq hre_pos.le]
  have hcos_phi : Real.cos φ = (1 - r * Real.cos θ) / Real.sqrt D := by
    dsimp [φ]; rw [Real.cos_arctan, hsqrt_1u2, one_div_div]
  have hsin_phi : Real.sin φ = r * Real.sin θ / Real.sqrt D := by
    have h := Real.sin_arctan u
    change Real.sin φ = u / Real.sqrt (1 + u ^ 2) at h
    rw [h, hsqrt_1u2]
    dsimp [u]; field_simp [hre_pos.ne', (Real.sqrt_pos.mpr hD_pos).ne']
  have hbase : 1 - (r : ℂ) * Complex.exp ((θ : ℂ) * I) =
      (Real.sqrt D : ℂ) * Complex.exp (-(φ : ℂ) * I) := by
    apply Complex.ext
    · rw [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, show -(φ : ℂ) * I = ((-φ : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg, hcos_phi]
      field_simp [(Real.sqrt_pos.mpr hD_pos).ne']
    · rw [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.exp_ofReal_mul_I_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, show -(φ : ℂ) * I = ((-φ : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_ofReal_mul_I_im, Real.sin_neg, hsin_phi]
      field_simp [(Real.sqrt_pos.mpr hD_pos).ne']; ring
  rw [hbase, mul_inv, mul_pow, ← Complex.exp_neg, neg_mul, neg_neg, ← Complex.exp_natCast_mul]
  have hexp_arg : (n : ℂ) * ((φ : ℂ) * I) = (((n : ℝ) * φ : ℝ) : ℂ) * I := by push_cast; ring
  have hsqrt_inv : ((Real.sqrt D : ℂ)⁻¹) ^ n = ((Real.sqrt ((D ^ n)⁻¹) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow]
    congr 1
    rw [← Real.sqrt_inv, sqrt_pow_eq (inv_nonneg.mpr hD_pos.le), inv_pow]
  rw [hexp_arg, hsqrt_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.exp_ofReal_mul_I_re]

/-- Exact value at `θ₀ = π / n`:
`1 - r_k e^{i π/n} = (sin(π/n) / sin((k+1)π/n)) * e^{-i k π/n}` and `φ(π/n) = k π/n`. -/
private lemma leading_term_exact {d k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ d / 2) :
    let n : ℕ := d + 1
    let h : ℝ := Real.pi / (n : ℝ)
    let r : ℝ := trigRatio d k
    1 - (r : ℂ) * Complex.exp ((h : ℂ) * I) =
      ((Real.sin h / Real.sin (((k + 1 : ℕ) : ℝ) * h) : ℝ) : ℂ) *
        Complex.exp (-(((k : ℝ) * h : ℝ) : ℂ) * I) ∧
    Real.arctan (r * Real.sin h / (1 - r * Real.cos h)) = (k : ℝ) * h ∧
    1 - 2 * r * Real.cos h + r ^ 2 = (Real.sin h / Real.sin (((k + 1 : ℕ) : ℝ) * h)) ^ 2 := by
  intro n h r
  have hn : (0 : ℝ) < (n : ℝ) := by positivity
  have hsin_k1 : 0 < Real.sin (((k + 1 : ℕ) : ℝ) * h) :=
    Real.sin_pos_of_pos_of_lt_pi (by dsimp [h]; positivity) (by
      dsimp [h]; rw [mul_div_assoc', div_lt_iff₀ hn]
      have : ((k + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : k + 1 < n)
      nlinarith [Real.pi_pos])
  have hsin_h : 0 < Real.sin h :=
    Real.sin_pos_of_pos_of_lt_pi (by dsimp [h]; positivity) (by
      dsimp [h]; rw [div_lt_iff₀ hn]
      have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      nlinarith [Real.pi_pos])
  have hr_eq : r = Real.sin ((k : ℝ) * h) / Real.sin (((k + 1 : ℕ) : ℝ) * h) := by
    dsimp [r, trigRatio, h, n]; rw [mul_div_assoc, mul_div_assoc]
  have hadd : Real.sin (((k + 1 : ℕ) : ℝ) * h) =
      Real.sin ((k : ℝ) * h) * Real.cos h + Real.cos ((k : ℝ) * h) * Real.sin h := by
    rw [show ((k + 1 : ℕ) : ℝ) * h = (k : ℝ) * h + h by push_cast; ring, Real.sin_add]
  have hre_id : 1 - r * Real.cos h =
      Real.cos ((k : ℝ) * h) * Real.sin h / Real.sin (((k + 1 : ℕ) : ℝ) * h) := by
    rw [hr_eq, eq_div_iff hsin_k1.ne', sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hsin_k1.ne',
      one_mul, hadd]
    ring
  have him_id : r * Real.sin h =
      Real.sin ((k : ℝ) * h) * Real.sin h / Real.sin (((k + 1 : ℕ) : ℝ) * h) := by
    rw [hr_eq]; ring
  have hkh_lt : (k : ℝ) * h < Real.pi / 2 := by
    dsimp [h]; rw [mul_div_assoc', div_lt_div_iff₀ hn zero_lt_two]
    have : (2 : ℝ) * (k : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 * k < n)
    nlinarith [Real.pi_pos]
  have hcos_kh_pos : 0 < Real.cos ((k : ℝ) * h) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, show 0 < (k : ℝ) * h by dsimp [h]; positivity], hkh_lt⟩
  refine ⟨?_, ?_, ?_⟩
  · apply Complex.ext
    · rw [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, show -(((k : ℝ) * h : ℝ) : ℂ) * I = ((-((k : ℝ) * h) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg, hre_id]
      ring
    · rw [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.exp_ofReal_mul_I_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, show -(((k : ℝ) * h : ℝ) : ℂ) * I = ((-((k : ℝ) * h) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_ofReal_mul_I_im, Real.sin_neg, him_id]
      ring
  · have htan : r * Real.sin h / (1 - r * Real.cos h) = Real.tan ((k : ℝ) * h) := by
      rw [hre_id, him_id, Real.tan_eq_sin_div_cos, div_div_div_cancel_right₀ hsin_k1.ne',
        mul_div_mul_right _ _ hsin_h.ne']
    rw [htan]
    exact Real.arctan_tan (by linarith [Real.pi_pos, show 0 < (k : ℝ) * h by dsimp [h]; positivity]) hkh_lt
  · have hsc := Real.sin_sq_add_cos_sq h
    have hsc2 := Real.sin_sq_add_cos_sq ((k : ℝ) * h)
    calc 1 - 2 * r * Real.cos h + r ^ 2
        = (1 - r * Real.cos h) ^ 2 + (r * Real.sin h) ^ 2 := by nlinarith
      _ = (Real.cos ((k : ℝ) * h) * Real.sin h / Real.sin (((k + 1 : ℕ) : ℝ) * h)) ^ 2 +
          (Real.sin ((k : ℝ) * h) * Real.sin h / Real.sin (((k + 1 : ℕ) : ℝ) * h)) ^ 2 := by
            rw [hre_id, him_id]
      _ = (Real.sin h / Real.sin (((k + 1 : ℕ) : ℝ) * h)) ^ 2 *
          (Real.sin ((k : ℝ) * h) ^ 2 + Real.cos ((k : ℝ) * h) ^ 2) := by ring
      _ = (Real.sin h / Real.sin (((k + 1 : ℕ) : ℝ) * h)) ^ 2 := by rw [hsc2, mul_one]

/-- Exact ratio `D(θ_m) / D(θ_0) = 1 + 4 A_k B_m` for all `m`. -/
private lemma D_ratio_eq {d k m : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ d / 2) :
    let n : ℕ := d + 1
    let h : ℝ := Real.pi / (n : ℝ)
    let r : ℝ := trigRatio d k
    let θ : ℝ := ((2 * m + 1 : ℕ) : ℝ) * h
    let A_k : ℝ := Real.sin ((k : ℝ) * h) * Real.sin (((k + 1 : ℕ) : ℝ) * h) / (Real.sin h) ^ 2
    let B_m : ℝ := Real.sin ((m : ℝ) * h) * Real.sin (((m + 1 : ℕ) : ℝ) * h)
    (1 - 2 * r * Real.cos θ + r ^ 2) / (1 - 2 * r * Real.cos h + r ^ 2) = 1 + 4 * A_k * B_m := by
  intro n h r θ A_k B_m
  have hn : (0 : ℝ) < (n : ℝ) := by positivity
  have hsin_h : 0 < Real.sin h :=
    Real.sin_pos_of_pos_of_lt_pi (by dsimp [h]; positivity) (by
      dsimp [h]; rw [div_lt_iff₀ hn]
      have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      nlinarith [Real.pi_pos])
  have hsin_k1 : 0 < Real.sin (((k + 1 : ℕ) : ℝ) * h) :=
    Real.sin_pos_of_pos_of_lt_pi (by dsimp [h]; positivity) (by
      dsimp [h]; rw [mul_div_assoc', div_lt_iff₀ hn]
      have : ((k + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : k + 1 < n)
      nlinarith [Real.pi_pos])
  have hD0 : 1 - 2 * r * Real.cos h + r ^ 2 = (Real.sin h / Real.sin (((k + 1 : ℕ) : ℝ) * h)) ^ 2 :=
    (leading_term_exact hk1 hk2).2.2
  have hD0_pos : 0 < 1 - 2 * r * Real.cos h + r ^ 2 := by rw [hD0]; positivity
  -- cos h - cos((2m+1)h) = 2 sin(m h) sin((m+1) h) = 2 B_m
  have hcos_diff : Real.cos h - Real.cos θ = 2 * B_m := by
    have h1 := Real.cos_sub (((m + 1 : ℕ) : ℝ) * h) ((m : ℝ) * h)
    have h2 := Real.cos_add (((m + 1 : ℕ) : ℝ) * h) ((m : ℝ) * h)
    have ha : ((m + 1 : ℕ) : ℝ) * h - (m : ℝ) * h = h := by push_cast; ring
    have hb : ((m + 1 : ℕ) : ℝ) * h + (m : ℝ) * h = θ := by dsimp [θ]; push_cast; ring
    rw [ha] at h1; rw [hb] at h2
    dsimp [B_m]; linarith
  have hD_diff : (1 - 2 * r * Real.cos θ + r ^ 2) - (1 - 2 * r * Real.cos h + r ^ 2) =
      4 * r * B_m := by linear_combination 2 * r * hcos_diff
  have hr_eq : r = Real.sin ((k : ℝ) * h) / Real.sin (((k + 1 : ℕ) : ℝ) * h) := by
    dsimp [r, trigRatio, h, n]; rw [mul_div_assoc, mul_div_assoc]
  rw [show 1 - 2 * r * Real.cos θ + r ^ 2 = (1 - 2 * r * Real.cos h + r ^ 2) + 4 * r * B_m by linarith]
  rw [add_div, div_self hD0_pos.ne', hD0, hr_eq]
  congr 1
  dsimp [A_k]
  rw [div_pow, div_div_eq_mul_div]
  have h1 : 4 * (Real.sin ((k : ℝ) * h) / Real.sin (((k + 1 : ℕ) : ℝ) * h)) * B_m *
      Real.sin (((k + 1 : ℕ) : ℝ) * h) ^ 2 / Real.sin h ^ 2 =
      4 * (Real.sin ((k : ℝ) * h) * Real.sin (((k + 1 : ℕ) : ℝ) * h) / Real.sin h ^ 2) * B_m := by
    have hmul : Real.sin ((k : ℝ) * h) / Real.sin (((k + 1 : ℕ) : ℝ) * h) *
        Real.sin (((k + 1 : ℕ) : ℝ) * h) ^ 2 =
        Real.sin ((k : ℝ) * h) * Real.sin (((k + 1 : ℕ) : ℝ) * h) := by
      rw [sq, ← mul_assoc, div_mul_cancel₀ _ hsin_k1.ne']
    calc 4 * (Real.sin ((k : ℝ) * h) / Real.sin (((k + 1 : ℕ) : ℝ) * h)) * B_m *
          Real.sin (((k + 1 : ℕ) : ℝ) * h) ^ 2 / Real.sin h ^ 2
        = 4 * ((Real.sin ((k : ℝ) * h) / Real.sin (((k + 1 : ℕ) : ℝ) * h)) *
          Real.sin (((k + 1 : ℕ) : ℝ) * h) ^ 2) * B_m / Real.sin h ^ 2 := by ring
      _ = 4 * (Real.sin ((k : ℝ) * h) * Real.sin (((k + 1 : ℕ) : ℝ) * h)) * B_m / Real.sin h ^ 2 := by
          rw [hmul]
      _ = 4 * (Real.sin ((k : ℝ) * h) * Real.sin (((k + 1 : ℕ) : ℝ) * h) / Real.sin h ^ 2) * B_m := by ring
  exact h1

/-! ## 3. Single-Derivative Phase Deviation Bound for Case A2 -/

/-- Algebraic upper bound `n * F(θ_m) ≤ π / 2` used by `phase_cos_nonneg_of_small`. -/
private lemma phase_F_bound {d k m : ℕ} (hk1 : 1 ≤ k) (hm1 : 1 ≤ m) {A_k : ℝ}
    (hAk_nn : 0 ≤ A_k)
    (hAk_ub : A_k ≤ (1003 : ℝ) / 1000 * ((k : ℝ) * ((k + 1 : ℕ) : ℝ)))
    (hsmall : Real.sqrt ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) * ((2 * m + 1 : ℕ) : ℝ) ≤
      (47 : ℝ) / 100 * (((d + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3))) :
    let n : ℕ := d + 1
    let h : ℝ := Real.pi / (n : ℝ)
    let θ_m : ℝ := ((2 * m + 1 : ℕ) : ℝ) * h
    (n : ℝ) * ((((2 * k + 1 : ℕ) : ℝ) ^ 3 * h ^ 2 / 12) * (θ_m - h) +
      (((2 * k + 1 : ℕ) : ℝ) / 6) * A_k * θ_m ^ 3) ≤ Real.pi / 2 := by
  intro n h θ_m
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hh_pos : 0 < h := by dsimp [h]; positivity
  let S : ℝ := Real.sqrt ((k : ℝ) * ((k + 1 : ℕ) : ℝ))
  have hS_sq : S ^ 2 = (k : ℝ) * ((k + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have h2k1_sq : ((2 * k + 1 : ℕ) : ℝ) ^ 2 ≤ (9 / 2 : ℝ) * S ^ 2 := by
    rw [hS_sq]; push_cast
    have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    nlinarith only [hk1r]
  have h2k1_le : ((2 * k + 1 : ℕ) : ℝ) ≤ (3 / Real.sqrt 2) * S := by
    have hsq : ((2 * k + 1 : ℕ) : ℝ) ^ 2 ≤ ((3 / Real.sqrt 2) * S) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  have h2m1_ge3 : (3 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 3 ≤ 2 * m + 1)
  have hS3_le : (S * ((2 * m + 1 : ℕ) : ℝ)) ^ 3 ≤ ((47 : ℝ) / 100) ^ 3 * (n : ℝ) ^ 2 := by
    have h3 : (S * ((2 * m + 1 : ℕ) : ℝ)) ^ 3 ≤ ((47 : ℝ) / 100 * ((n : ℝ) ^ ((2 : ℝ) / 3))) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hsmall 3
    rw [mul_pow ((47 : ℝ) / 100), ← Real.rpow_natCast (((n : ℝ) ^ ((2 : ℝ) / 3))) 3,
      ← Real.rpow_mul hn_pos.le] at h3
    have hexp : ((2 : ℝ) / 3) * (3 : ℕ) = (2 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast] at h3
    exact h3
  have hterm1 : (n : ℝ) * ((((2 * k + 1 : ℕ) : ℝ) ^ 3 * h ^ 2 / 12) * (θ_m - h)) ≤
      (1 / (8 * Real.sqrt 2)) * (Real.pi ^ 3 / (n : ℝ) ^ 2) * (S * ((2 * m + 1 : ℕ) : ℝ)) ^ 3 := by
    have hθsub : θ_m - h ≤ ((2 * m + 1 : ℕ) : ℝ) * h := by
      dsimp [θ_m]; linarith only [hh_pos]
    have h2k1_cube : ((2 * k + 1 : ℕ) : ℝ) ^ 3 ≤ (27 / (2 * Real.sqrt 2)) * S ^ 3 := by
      have h3 := pow_le_pow_left₀ (by positivity) h2k1_le 3
      rw [mul_pow, div_pow] at h3
      have hs2 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
        rw [pow_succ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [hs2] at h3
      linarith
    have h2m1_cub : ((2 * m + 1 : ℕ) : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) ^ 3 / 9 := by
      nlinarith only [h2m1_ge3, sq_nonneg (((2 * m + 1 : ℕ) : ℝ) - 3)]
    have hnh3 : (n : ℝ) * h ^ 3 = Real.pi ^ 3 / (n : ℝ) ^ 2 := by
      dsimp [h]; field_simp [hn_pos.ne']
    calc (n : ℝ) * ((((2 * k + 1 : ℕ) : ℝ) ^ 3 * h ^ 2 / 12) * (θ_m - h))
        ≤ (n : ℝ) * ((((2 * k + 1 : ℕ) : ℝ) ^ 3 * h ^ 2 / 12) * (((2 * m + 1 : ℕ) : ℝ) * h)) := by gcongr
      _ = (((2 * k + 1 : ℕ) : ℝ) ^ 3 * ((2 * m + 1 : ℕ) : ℝ) / 12) * ((n : ℝ) * h ^ 3) := by ring
      _ ≤ (((27 / (2 * Real.sqrt 2)) * S ^ 3) * (((2 * m + 1 : ℕ) : ℝ) ^ 3 / 9) / 12) *
          (Real.pi ^ 3 / (n : ℝ) ^ 2) := by rw [hnh3]; gcongr
      _ = (1 / (8 * Real.sqrt 2)) * (Real.pi ^ 3 / (n : ℝ) ^ 2) * (S * ((2 * m + 1 : ℕ) : ℝ)) ^ 3 := by
          rw [mul_pow]; ring
  have hterm2 : (n : ℝ) * ((((2 * k + 1 : ℕ) : ℝ) / 6) * A_k * θ_m ^ 3) ≤
      ((1003 : ℝ) / 1000 / (2 * Real.sqrt 2)) * (Real.pi ^ 3 / (n : ℝ) ^ 2) *
        (S * ((2 * m + 1 : ℕ) : ℝ)) ^ 3 := by
    have hnh3 : (n : ℝ) * θ_m ^ 3 = (Real.pi ^ 3 / (n : ℝ) ^ 2) * ((2 * m + 1 : ℕ) : ℝ) ^ 3 := by
      dsimp [θ_m, h]; rw [mul_pow, div_pow]; field_simp [hn_pos.ne']
    have hAk_ub' : A_k ≤ (1003 : ℝ) / 1000 * S ^ 2 := by rw [hS_sq]; exact hAk_ub
    calc (n : ℝ) * ((((2 * k + 1 : ℕ) : ℝ) / 6) * A_k * θ_m ^ 3)
        = ((((2 * k + 1 : ℕ) : ℝ) / 6) * A_k) * ((n : ℝ) * θ_m ^ 3) := by ring
      _ ≤ ((((3 / Real.sqrt 2) * S) / 6) * ((1003 : ℝ) / 1000 * S ^ 2)) *
          ((Real.pi ^ 3 / (n : ℝ) ^ 2) * ((2 * m + 1 : ℕ) : ℝ) ^ 3) := by
          rw [hnh3]; gcongr
      _ = ((1003 : ℝ) / 1000 / (2 * Real.sqrt 2)) * (Real.pi ^ 3 / (n : ℝ) ^ 2) *
          (S * ((2 * m + 1 : ℕ) : ℝ)) ^ 3 := by rw [mul_pow]; ring
  have hsqrt2_gt : (1414 : ℝ) / 1000 < Real.sqrt 2 := by
    have hsq : ((1414 : ℝ) / 1000) ^ 2 < 2 := by norm_num
    exact (Real.lt_sqrt (by norm_num)).mpr hsq
  have hpi_lt : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
  have hcomb : (1 / (8 * Real.sqrt 2) + (1003 : ℝ) / 1000 / (2 * Real.sqrt 2)) *
      Real.pi ^ 3 * ((47 : ℝ) / 100) ^ 3 ≤ Real.pi / 2 := by
    have h1 : 1 / (8 * Real.sqrt 2) + (1003 : ℝ) / 1000 / (2 * Real.sqrt 2) ≤
        (1 / (8 * (1414 / 1000)) + (1003 / 1000) / (2 * (1414 / 1000))) := by gcongr
    have hpi2 : Real.pi ^ 2 ≤ (315 / 100) ^ 2 := pow_le_pow_left₀ Real.pi_pos.le hpi_lt.le 2
    have hnum : (1 / (8 * (1414 / 1000 : ℝ)) + (1003 / 1000) / (2 * (1414 / 1000))) *
        (315 / 100) ^ 2 * ((47 : ℝ) / 100) ^ 3 ≤ 1 / 2 := by norm_num
    calc (1 / (8 * Real.sqrt 2) + (1003 : ℝ) / 1000 / (2 * Real.sqrt 2)) *
          Real.pi ^ 3 * ((47 : ℝ) / 100) ^ 3
        = ((1 / (8 * Real.sqrt 2) + (1003 : ℝ) / 1000 / (2 * Real.sqrt 2)) *
            Real.pi ^ 2 * ((47 : ℝ) / 100) ^ 3) * Real.pi := by ring
      _ ≤ ((1 / (8 * (1414 / 1000 : ℝ)) + (1003 / 1000) / (2 * (1414 / 1000))) *
            (315 / 100) ^ 2 * ((47 : ℝ) / 100) ^ 3) * Real.pi := by gcongr
      _ ≤ (1 / 2) * Real.pi := by gcongr
      _ = Real.pi / 2 := by ring
  calc (n : ℝ) * ((((2 * k + 1 : ℕ) : ℝ) ^ 3 * h ^ 2 / 12) * (θ_m - h) +
        (((2 * k + 1 : ℕ) : ℝ) / 6) * A_k * θ_m ^ 3)
      = (n : ℝ) * ((((2 * k + 1 : ℕ) : ℝ) ^ 3 * h ^ 2 / 12) * (θ_m - h)) +
        (n : ℝ) * ((((2 * k + 1 : ℕ) : ℝ) / 6) * A_k * θ_m ^ 3) := by ring
    _ ≤ (1 / (8 * Real.sqrt 2) + (1003 : ℝ) / 1000 / (2 * Real.sqrt 2)) *
        (Real.pi ^ 3 / (n : ℝ) ^ 2) * (S * ((2 * m + 1 : ℕ) : ℝ)) ^ 3 := by linarith only [hterm1, hterm2]
    _ ≤ (1 / (8 * Real.sqrt 2) + (1003 : ℝ) / 1000 / (2 * Real.sqrt 2)) *
        (Real.pi ^ 3 / (n : ℝ) ^ 2) * (((47 : ℝ) / 100) ^ 3 * (n : ℝ) ^ 2) := by gcongr
    _ = (1 / (8 * Real.sqrt 2) + (1003 : ℝ) / 1000 / (2 * Real.sqrt 2)) *
        Real.pi ^ 3 * ((47 : ℝ) / 100) ^ 3 := by field_simp [hn_pos.ne']
    _ ≤ Real.pi / 2 := hcomb

/-- For `n ≥ 64`, `1 ≤ k ≤ d / 2`, and `1 ≤ m ≤ (n - 1) / 2`, if
`√(k(k + 1)) * (2m + 1) ≤ (47 / 100) * n^(2/3)`, then `cos(n * φ(θ_m) - k * π) ≥ 0`. -/
private lemma phase_cos_nonneg_of_small {d k m : ℕ} (hd : 63 ≤ d)
    (hk1 : 1 ≤ k) (hk2 : k ≤ d / 2) (hm1 : 1 ≤ m) (hm2 : m ≤ d / 2)
    (hsmall : Real.sqrt ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) * ((2 * m + 1 : ℕ) : ℝ) ≤
      (47 : ℝ) / 100 * (((d + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3))) :
    let n : ℕ := d + 1
    let h : ℝ := Real.pi / (n : ℝ)
    let r : ℝ := trigRatio d k
    let θ_m : ℝ := ((2 * m + 1 : ℕ) : ℝ) * h
    let φ_m : ℝ := Real.arctan (r * Real.sin θ_m / (1 - r * Real.cos θ_m))
    0 ≤ Real.cos ((n : ℝ) * φ_m - (k : ℝ) * Real.pi) := by
  intro n h r θ_m φ_m
  have hn_ge : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 64 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hh_le : h ≤ 315 / (100 * 64) := by
    dsimp [h]
    have hpi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
    calc Real.pi / (n : ℝ) ≤ (315 / 100) / 64 := div_le_div₀ (by norm_num) hpi.le (by norm_num) hn_ge
      _ = 315 / (100 * 64) := by ring
  have hθm_le_pi : θ_m ≤ Real.pi := by
    dsimp [θ_m, h]; rw [mul_div_assoc', div_le_iff₀ hn_pos]
    have : ((2 * m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * m + 1 ≤ n)
    nlinarith [Real.pi_pos]
  have hh_le_θm : h ≤ θ_m := by
    dsimp [θ_m]; have : (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * m + 1)
    nlinarith
  have ⟨hr_pos, hr_le1⟩ := trigRatio_bounds hk1 hk2
  -- Define ψ(θ) = k * θ - φ(θ) on [h, θ_m]; ψ(h) = 0 and 0 ≤ ψ'(θ) ≤ U
  let D : ℝ → ℝ := fun θ => 1 - 2 * r * Real.cos θ + r ^ 2
  let φ : ℝ → ℝ := fun θ => Real.arctan (r * Real.sin θ / (1 - r * Real.cos θ))
  let ψ : ℝ → ℝ := fun θ => (k : ℝ) * θ - φ θ
  have hD_pos : ∀ θ ∈ Set.Icc h θ_m, 0 < D θ := by
    intro θ hθ
    have hcos_lt : Real.cos θ < 1 := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (le_trans hθ.2 hθm_le_pi) (lt_of_lt_of_le hh_pos hθ.1)
      simpa [Real.cos_zero] using this
    have hre : 0 < 1 - r * Real.cos θ := by nlinarith
    have hsc := Real.sin_sq_add_cos_sq θ
    dsimp [D]; nlinarith [sq_nonneg (1 - r * Real.cos θ), sq_nonneg (r * Real.sin θ)]
  have hD_ge_D0 : ∀ θ ∈ Set.Icc h θ_m, D h ≤ D θ := by
    intro θ hθ
    have hcos : Real.cos θ ≤ Real.cos h :=
      Real.cos_le_cos_of_nonneg_of_le_pi hh_pos.le (le_trans hθ.2 hθm_le_pi) hθ.1
    dsimp [D]; nlinarith
  have hψ_deriv : ∀ θ ∈ Set.Icc h θ_m,
      HasDerivAt ψ ((k : ℝ) - ((1 - r ^ 2) / D θ - 1) / 2) θ := by
    intro θ hθ
    have hcos_lt : Real.cos θ < 1 := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (le_trans hθ.2 hθm_le_pi) (lt_of_lt_of_le hh_pos hθ.1)
      simpa [Real.cos_zero] using this
    have hre : 0 < 1 - r * Real.cos θ := by nlinarith
    have hnum : HasDerivAt (fun x => r * Real.sin x) (r * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).const_mul r
    have hden : HasDerivAt (fun x => 1 - r * Real.cos x) (r * Real.sin θ) θ := by
      have := ((Real.hasDerivAt_cos θ).const_mul r).const_sub 1
      convert this using 1; ring
    have hq := hnum.fun_div hden hre.ne'
    have hφ := hq.arctan
    have hφ_val : 1 / (1 + (r * Real.sin θ / (1 - r * Real.cos θ)) ^ 2) *
        ((r * Real.cos θ * (1 - r * Real.cos θ) - r * Real.sin θ * (r * Real.sin θ)) /
          (1 - r * Real.cos θ) ^ 2) = ((1 - r ^ 2) / D θ - 1) / 2 := by
      have hsc := Real.sin_sq_add_cos_sq θ
      have hD_eq : D θ = (1 - r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 := by
        dsimp [D]; nlinarith only [hsc]
      have hD_ne : D θ ≠ 0 := (hD_pos θ hθ).ne'
      have h1 : 1 + (r * Real.sin θ / (1 - r * Real.cos θ)) ^ 2 = D θ / (1 - r * Real.cos θ) ^ 2 := by
        rw [hD_eq, div_pow, one_add_div (pow_ne_zero 2 hre.ne')]
      rw [h1, one_div_div, div_mul_div_cancel₀' (pow_ne_zero 2 hre.ne')]
      rw [eq_div_iff two_ne_zero, div_sub_one hD_ne, div_mul_eq_mul_div]
      congr 1; dsimp [D]; nlinarith only [hsc]
    rw [hφ_val] at hφ
    have hlin : HasDerivAt (fun x : ℝ => (k : ℝ) * x) (k : ℝ) θ := by
      simpa using (hasDerivAt_id' θ).const_mul (k : ℝ)
    exact hlin.fun_sub hφ
  -- Exact value of (1 - r^2) / D(h) = sin((2k+1)h) / sin(h)
  have h1r2_div_D0 : (1 - r ^ 2) / D h = Real.sin (((2 * k + 1 : ℕ) : ℝ) * h) / Real.sin h := by
    have hD0 : 1 - 2 * r * Real.cos h + r ^ 2 = (Real.sin h / Real.sin (((k + 1 : ℕ) : ℝ) * h)) ^ 2 :=
      (leading_term_exact hk1 hk2).2.2
    have hsin_h : 0 < Real.sin h :=
      Real.sin_pos_of_pos_of_lt_pi hh_pos (by linarith [Real.pi_gt_three])
    have hsin_k1 : 0 < Real.sin (((k + 1 : ℕ) : ℝ) * h) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
        dsimp [h]; rw [mul_div_assoc', div_lt_iff₀ hn_pos]
        have : ((k + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : k + 1 < n)
        nlinarith [Real.pi_pos])
    have hr_eq : r = Real.sin ((k : ℝ) * h) / Real.sin (((k + 1 : ℕ) : ℝ) * h) := by
      dsimp [r, trigRatio, h, n]; rw [mul_div_assoc, mul_div_assoc]
    have hsq_diff : Real.sin (((k + 1 : ℕ) : ℝ) * h) ^ 2 - Real.sin ((k : ℝ) * h) ^ 2 =
        Real.sin h * Real.sin (((2 * k + 1 : ℕ) : ℝ) * h) := by
      have ha : ((k + 1 : ℕ) : ℝ) * h - (k : ℝ) * h = h := by push_cast; ring
      have hb : ((k + 1 : ℕ) : ℝ) * h + (k : ℝ) * h = ((2 * k + 1 : ℕ) : ℝ) * h := by push_cast; ring
      have hsc1 := Real.sin_sq_add_cos_sq (((k + 1 : ℕ) : ℝ) * h)
      have hsc2 := Real.sin_sq_add_cos_sq ((k : ℝ) * h)
      have hsin_h2 := Real.sin_sub (((k + 1 : ℕ) : ℝ) * h) ((k : ℝ) * h)
      have hsin_s2 := Real.sin_add (((k + 1 : ℕ) : ℝ) * h) ((k : ℝ) * h)
      rw [ha] at hsin_h2; rw [hb] at hsin_s2
      rw [hsin_h2, hsin_s2]
      calc Real.sin (((k + 1 : ℕ) : ℝ) * h) ^ 2 - Real.sin ((k : ℝ) * h) ^ 2
          = Real.sin (((k + 1 : ℕ) : ℝ) * h) ^ 2 * (Real.sin ((k : ℝ) * h) ^ 2 + Real.cos ((k : ℝ) * h) ^ 2) -
            Real.sin ((k : ℝ) * h) ^ 2 * (Real.sin (((k + 1 : ℕ) : ℝ) * h) ^ 2 + Real.cos (((k + 1 : ℕ) : ℝ) * h) ^ 2) := by
              rw [hsc1, hsc2]; ring
        _ = (Real.sin (((k + 1 : ℕ) : ℝ) * h) * Real.cos ((k : ℝ) * h) -
              Real.cos (((k + 1 : ℕ) : ℝ) * h) * Real.sin ((k : ℝ) * h)) *
            (Real.sin (((k + 1 : ℕ) : ℝ) * h) * Real.cos ((k : ℝ) * h) +
              Real.cos (((k + 1 : ℕ) : ℝ) * h) * Real.sin ((k : ℝ) * h)) := by ring
    dsimp [D]
    rw [hD0, hr_eq, div_pow, div_pow, one_sub_div (pow_ne_zero 2 hsin_k1.ne'),
      div_div_eq_mul_div, div_mul_cancel₀ _ (pow_ne_zero 2 hsin_k1.ne'),
      hsq_diff, sq, mul_div_mul_left _ _ hsin_h.ne']
  -- Upper bound on sin((2k+1)h) / sin(h) ≤ 2k + 1 (by induction on m: |sin(m h)| ≤ m * sin h)
  have hsin_mul_le : ∀ j : ℕ, Real.sin ((j : ℝ) * h) ≤ (j : ℝ) * Real.sin h := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show ((j + 1 : ℕ) : ℝ) * h = (j : ℝ) * h + h by push_cast; ring, Real.sin_add]
      have hsin_h_nn : 0 ≤ Real.sin h :=
        (Real.sin_pos_of_pos_of_lt_pi hh_pos (by linarith [Real.pi_gt_three])).le
      have hcos_h : Real.cos h ≤ 1 := Real.cos_le_one h
      have hcos_j : Real.cos ((j : ℝ) * h) ≤ 1 := Real.cos_le_one _
      have h1 : Real.sin ((j : ℝ) * h) * Real.cos h ≤ (j : ℝ) * Real.sin h := by
        by_cases hs : 0 ≤ Real.sin ((j : ℝ) * h)
        · calc Real.sin ((j : ℝ) * h) * Real.cos h ≤ Real.sin ((j : ℝ) * h) * 1 := by gcongr
            _ = Real.sin ((j : ℝ) * h) := mul_one _
            _ ≤ (j : ℝ) * Real.sin h := ih
        · have hcos_pos : 0 ≤ Real.cos h :=
            Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
          nlinarith
      push_cast; nlinarith
  have hsin_h_pos : 0 < Real.sin h :=
    Real.sin_pos_of_pos_of_lt_pi hh_pos (by linarith [Real.pi_gt_three])
  have hrat_le : (1 - r ^ 2) / D h ≤ ((2 * k + 1 : ℕ) : ℝ) := by
    rw [h1r2_div_D0, div_le_iff₀ hsin_h_pos]
    exact hsin_mul_le (2 * k + 1)
  -- Nonnegativity of ψ'(θ) on [h, θ_m]
  have hψ'_nonneg : ∀ θ ∈ Set.Icc h θ_m, 0 ≤ (k : ℝ) - ((1 - r ^ 2) / D θ - 1) / 2 := by
    intro θ hθ
    have h1r2_nn : 0 ≤ 1 - r ^ 2 := by nlinarith
    have hle : (1 - r ^ 2) / D θ ≤ (1 - r ^ 2) / D h :=
      div_le_div_of_nonneg_left h1r2_nn (hD_pos h (Set.left_mem_Icc.mpr hh_le_θm)) (hD_ge_D0 θ hθ)
    have h2k1 : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
    linarith
  -- Upper bound on ψ'(θ) on [h, θ_m]:
  -- ψ'(θ) = (k - φ'(h)) + (φ'(h) - φ'(θ))
  --   k - φ'(h) ≤ (2k + 1)^3 * h^2 / 12
  --   φ'(h) - φ'(θ) ≤ ((2k + 1) / 2) * A_k * θ^2
  let A_k : ℝ := Real.sin ((k : ℝ) * h) * Real.sin (((k + 1 : ℕ) : ℝ) * h) / (Real.sin h) ^ 2
  have hsin_k_nn : 0 ≤ Real.sin ((k : ℝ) * h) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (Nat.cast_nonneg k) hh_pos.le) (by
      dsimp [h]; rw [mul_div_assoc', div_le_iff₀ hn_pos]
      have hkle : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k ≤ n)
      nlinarith only [hkle, Real.pi_pos])
  have hsin_k1_nn : 0 ≤ Real.sin (((k + 1 : ℕ) : ℝ) * h) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (Nat.cast_nonneg (k + 1)) hh_pos.le) (by
      dsimp [h]; rw [mul_div_assoc', div_le_iff₀ hn_pos]
      have hk1le : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ n)
      nlinarith only [hk1le, Real.pi_pos])
  have hAk_nn : 0 ≤ A_k := div_nonneg (mul_nonneg hsin_k_nn hsin_k1_nn) (sq_nonneg _)
  have hsin_h_lb : (999 : ℝ) / 1000 * h ≤ Real.sin h := by
    have h3 := sin_ge_sub_cube_div_six hh_pos.le
    have hh2 : h ^ 2 ≤ (315 / (100 * 64)) ^ 2 := sq_le_sq' (by linarith) hh_le
    nlinarith only [h3, hh2, hh_pos]
  have hAk_ub : A_k ≤ (1003 : ℝ) / 1000 * ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
    dsimp [A_k]
    have h1 : Real.sin ((k : ℝ) * h) ≤ (k : ℝ) * h := Real.sin_le (mul_nonneg (Nat.cast_nonneg k) hh_pos.le)
    have h2 : Real.sin (((k + 1 : ℕ) : ℝ) * h) ≤ ((k + 1 : ℕ) : ℝ) * h :=
      Real.sin_le (mul_nonneg (Nat.cast_nonneg (k + 1)) hh_pos.le)
    have hnum_le : Real.sin ((k : ℝ) * h) * Real.sin (((k + 1 : ℕ) : ℝ) * h) ≤
        ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) * h ^ 2 := by
      calc Real.sin ((k : ℝ) * h) * Real.sin (((k + 1 : ℕ) : ℝ) * h)
          ≤ ((k : ℝ) * h) * (((k + 1 : ℕ) : ℝ) * h) :=
            mul_le_mul h1 h2 hsin_k1_nn (mul_nonneg (Nat.cast_nonneg k) hh_pos.le)
        _ = ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) * h ^ 2 := by ring
    have hden_ge : ((999 : ℝ) / 1000 * h) ^ 2 ≤ (Real.sin h) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by norm_num) hh_pos.le) hsin_h_lb 2
    rw [div_le_iff₀ (pow_pos hsin_h_pos 2)]
    have hfac : (1 : ℝ) ≤ (1003 : ℝ) / 1000 * ((999 : ℝ) / 1000) ^ 2 := by norm_num
    calc Real.sin ((k : ℝ) * h) * Real.sin (((k + 1 : ℕ) : ℝ) * h)
        ≤ ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) * h ^ 2 := hnum_le
      _ ≤ (1003 : ℝ) / 1000 * ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) * ((999 : ℝ) / 1000 * h) ^ 2 := by
          have hkk : (0 : ℝ) ≤ ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) * h ^ 2 := by positivity
          nlinarith only [hfac, hkk, mul_pow ((999 : ℝ) / 1000) h 2]
      _ ≤ (1003 : ℝ) / 1000 * ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) * (Real.sin h) ^ 2 := by gcongr
  -- Bound ψ'(θ) ≤ U(θ) := (2k+1)^3 * h^2 / 12 + ((2k+1)/2) * A_k * θ^2,
  -- whose antiderivative is F(θ) := (2k+1)^3 * h^2 / 12 * (θ - h) + ((2k+1)/6) * A_k * θ^3!
  let F : ℝ → ℝ := fun θ =>
    (((2 * k + 1 : ℕ) : ℝ) ^ 3 * h ^ 2 / 12) * (θ - h) +
    (((2 * k + 1 : ℕ) : ℝ) / 6) * A_k * θ ^ 3
  have hF_deriv : ∀ θ : ℝ, HasDerivAt F
      ((((2 * k + 1 : ℕ) : ℝ) ^ 3 * h ^ 2 / 12) +
        (((2 * k + 1 : ℕ) : ℝ) / 2) * A_k * θ ^ 2) θ := fun θ => by
    have h1 : HasDerivAt (fun x => (((2 * k + 1 : ℕ) : ℝ) ^ 3 * h ^ 2 / 12) * (x - h))
        (((2 * k + 1 : ℕ) : ℝ) ^ 3 * h ^ 2 / 12) θ := by
      simpa using ((hasDerivAt_id' θ).sub_const h).const_mul _
    have h2 : HasDerivAt (fun x => (((2 * k + 1 : ℕ) : ℝ) / 6) * A_k * x ^ 3)
        ((((2 * k + 1 : ℕ) : ℝ) / 2) * A_k * θ ^ 2) θ := by
      have := (hasDerivAt_pow 3 θ).const_mul ((((2 * k + 1 : ℕ) : ℝ) / 6) * A_k)
      convert this using 1; ring
    exact h1.fun_add h2
  have hψ_le_F : ψ θ_m ≤ F θ_m := by
    have hmono : MonotoneOn (fun θ => F θ - ψ θ) (Set.Icc h θ_m) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc h θ_m)
        (fun θ hθ => ((hF_deriv θ).fun_sub (hψ_deriv θ hθ)).continuousAt.continuousWithinAt)
        (fun θ hθ => ((hF_deriv θ).fun_sub (hψ_deriv θ (interior_subset hθ))).differentiableAt.differentiableWithinAt) ?_
      intro θ hθ
      have hθI : θ ∈ Set.Icc h θ_m := interior_subset hθ
      rw [((hF_deriv θ).fun_sub (hψ_deriv θ hθI)).deriv]
      -- Show (k - φ'(h)) + (φ'(h) - φ'(θ)) ≤ (2k+1)^3 h^2 / 12 + ((2k+1)/2) A_k θ^2
      have hpart1 : (k : ℝ) - ((1 - r ^ 2) / D h - 1) / 2 ≤
          ((2 * k + 1 : ℕ) : ℝ) ^ 3 * h ^ 2 / 12 := by
        rw [h1r2_div_D0]
        have hsin_lb := sin_ge_sub_cube_div_six (show 0 ≤ ((2 * k + 1 : ℕ) : ℝ) * h by positivity)
        have hsin_ub : Real.sin h ≤ h := Real.sin_le hh_pos.le
        have hdiv_ge : ((2 * k + 1 : ℕ) : ℝ) - ((2 * k + 1 : ℕ) : ℝ) ^ 3 * h ^ 2 / 6 ≤
            Real.sin (((2 * k + 1 : ℕ) : ℝ) * h) / Real.sin h := by
          have hnum : (((2 * k + 1 : ℕ) : ℝ) - ((2 * k + 1 : ℕ) : ℝ) ^ 3 * h ^ 2 / 6) * h =
              ((2 * k + 1 : ℕ) : ℝ) * h - (((2 * k + 1 : ℕ) : ℝ) * h) ^ 3 / 6 := by ring
          have hsin_ge_pos : 0 ≤ Real.sin (((2 * k + 1 : ℕ) : ℝ) * h) := by
            refine (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_)
            dsimp [h]; rw [mul_div_assoc', div_le_iff₀ hn_pos]
            have : ((2 * k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * k + 1 ≤ n)
            nlinarith [Real.pi_pos]
          calc ((2 * k + 1 : ℕ) : ℝ) - ((2 * k + 1 : ℕ) : ℝ) ^ 3 * h ^ 2 / 6
              = (((2 * k + 1 : ℕ) : ℝ) * h - (((2 * k + 1 : ℕ) : ℝ) * h) ^ 3 / 6) / h := by
                rw [← hnum]; field_simp [hh_pos.ne']
            _ ≤ Real.sin (((2 * k + 1 : ℕ) : ℝ) * h) / h :=
                div_le_div_of_nonneg_right hsin_lb hh_pos.le
            _ ≤ Real.sin (((2 * k + 1 : ℕ) : ℝ) * h) / Real.sin h :=
                div_le_div_of_nonneg_left hsin_ge_pos hsin_h_pos hsin_ub
        have h2k1 : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
        linarith
      have hpart2 : ((1 - r ^ 2) / D h - (1 - r ^ 2) / D θ) / 2 ≤
          (((2 * k + 1 : ℕ) : ℝ) / 2) * A_k * θ ^ 2 := by
        have hD0_pos := hD_pos h (Set.left_mem_Icc.mpr hh_le_θm)
        have hDθ_pos := hD_pos θ hθI
        have hdiff_id : (1 - r ^ 2) / D h - (1 - r ^ 2) / D θ =
            ((1 - r ^ 2) / D h) * ((D θ - D h) / D θ) := by
          field_simp [hD0_pos.ne', hDθ_pos.ne']
        rw [hdiff_id]
        have hD_diff_le : (D θ - D h) / D θ ≤ A_k * θ ^ 2 := by
          have hD_diff : D θ - D h = 4 * r * (Real.sin (θ / 2) ^ 2 - Real.sin (h / 2) ^ 2) := by
            have h1 := Real.cos_two_mul' (θ / 2)
            have h2 := Real.cos_two_mul' (h / 2)
            have hs1 := Real.sin_sq_add_cos_sq (θ / 2)
            have hs2 := Real.sin_sq_add_cos_sq (h / 2)
            rw [show 2 * (θ / 2) = θ by ring] at h1
            rw [show 2 * (h / 2) = h by ring] at h2
            dsimp [D]; linear_combination -2 * r * (h1 + hs1) + 2 * r * (h2 + hs2)
          have hD0_eq : 1 - 2 * r * Real.cos h + r ^ 2 =
              (Real.sin h / Real.sin (((k + 1 : ℕ) : ℝ) * h)) ^ 2 := (leading_term_exact hk1 hk2).2.2
          have hr_eq : r = Real.sin ((k : ℝ) * h) / Real.sin (((k + 1 : ℕ) : ℝ) * h) := by
            dsimp [r, trigRatio, h, n]; rw [mul_div_assoc, mul_div_assoc]
          have hsin_k1 : 0 < Real.sin (((k + 1 : ℕ) : ℝ) * h) :=
            Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
              dsimp [h]; rw [mul_div_assoc', div_lt_iff₀ hn_pos]
              have hk1lt : ((k + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : k + 1 < n)
              nlinarith only [hk1lt, Real.pi_pos])
          have h4r_div : 4 * r / D h = 4 * A_k := by
            dsimp [D, A_k]; rw [hD0_eq, hr_eq, div_pow, div_div_eq_mul_div]
            have hmul : Real.sin ((k : ℝ) * h) / Real.sin (((k + 1 : ℕ) : ℝ) * h) *
                Real.sin (((k + 1 : ℕ) : ℝ) * h) ^ 2 =
                Real.sin ((k : ℝ) * h) * Real.sin (((k + 1 : ℕ) : ℝ) * h) := by
              rw [sq, ← mul_assoc, div_mul_cancel₀ _ hsin_k1.ne']
            calc 4 * (Real.sin ((k : ℝ) * h) / Real.sin (((k + 1 : ℕ) : ℝ) * h)) *
                  Real.sin (((k + 1 : ℕ) : ℝ) * h) ^ 2 / Real.sin h ^ 2
                = 4 * ((Real.sin ((k : ℝ) * h) / Real.sin (((k + 1 : ℕ) : ℝ) * h)) *
                  Real.sin (((k + 1 : ℕ) : ℝ) * h) ^ 2) / Real.sin h ^ 2 := by ring
              _ = 4 * (Real.sin ((k : ℝ) * h) * Real.sin (((k + 1 : ℕ) : ℝ) * h)) / Real.sin h ^ 2 := by
                  rw [hmul]
              _ = 4 * (Real.sin ((k : ℝ) * h) * Real.sin (((k + 1 : ℕ) : ℝ) * h) / Real.sin h ^ 2) := by ring
          have hsin_le_sq : Real.sin (θ / 2) ^ 2 - Real.sin (h / 2) ^ 2 ≤ θ ^ 2 / 4 := by
            have hθ0 : 0 ≤ θ / 2 := by linarith [hθI.1]
            have hs : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le hθ0
            have hs_nn : 0 ≤ Real.sin (θ / 2) :=
              Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [hθI.2, hθm_le_pi])
            nlinarith only [hs, hs_nn, sq_nonneg (Real.sin (h / 2))]
          have hDD_nn : 0 ≤ D θ - D h := by linarith [hD_ge_D0 θ hθI]
          calc (D θ - D h) / D θ ≤ (D θ - D h) / D h :=
                div_le_div_of_nonneg_left hDD_nn hD0_pos (hD_ge_D0 θ hθI)
            _ = (4 * r / D h) * (Real.sin (θ / 2) ^ 2 - Real.sin (h / 2) ^ 2) := by
                rw [hD_diff]; ring
            _ = 4 * A_k * (Real.sin (θ / 2) ^ 2 - Real.sin (h / 2) ^ 2) := by rw [h4r_div]
            _ ≤ 4 * A_k * (θ ^ 2 / 4) := by gcongr
            _ = A_k * θ ^ 2 := by ring
        have h1r2_nn : 0 ≤ (1 - r ^ 2) / D h := div_nonneg (by nlinarith only [hr_pos, hr_le1]) hD0_pos.le
        have hDD_nn : 0 ≤ (D θ - D h) / D θ := div_nonneg (by linarith only [hD_ge_D0 θ hθI]) hDθ_pos.le
        have hprod := mul_le_mul hrat_le hD_diff_le hDD_nn (by positivity)
        linarith only [hprod]
      linarith only [hpart1, hpart2]
    have hle := hmono (Set.left_mem_Icc.mpr hh_le_θm) (Set.right_mem_Icc.mpr hh_le_θm) hh_le_θm
    have hψh : ψ h = 0 := by
      dsimp [ψ, φ]; rw [(leading_term_exact hk1 hk2).2.1, sub_self]
    have hFh_nn : 0 ≤ F h := by
      dsimp [F]
      rw [sub_self, mul_zero, zero_add]; exact mul_nonneg (mul_nonneg (by positivity) hAk_nn) (pow_nonneg hh_pos.le 3)
    linarith only [hle, hψh, hFh_nn]
  have hψ_nonneg : 0 ≤ ψ θ_m := by
    have hmono : MonotoneOn ψ (Set.Icc h θ_m) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc h θ_m)
        (fun θ hθ => (hψ_deriv θ hθ).continuousAt.continuousWithinAt)
        (fun θ hθ => (hψ_deriv θ (interior_subset hθ)).differentiableAt.differentiableWithinAt)
        (fun θ hθ => by rw [(hψ_deriv θ (interior_subset hθ)).deriv]; exact hψ'_nonneg θ (interior_subset hθ))
    have hle := hmono (Set.left_mem_Icc.mpr hh_le_θm) (Set.right_mem_Icc.mpr hh_le_θm) hh_le_θm
    have hψh : ψ h = 0 := by
      dsimp [ψ, φ]; rw [(leading_term_exact hk1 hk2).2.1, sub_self]
    linarith only [hle, hψh]
  -- Now prove n * F(θ_m) ≤ π / 2 from phase_F_bound!
  have hnF_le : (n : ℝ) * F θ_m ≤ Real.pi / 2 :=
    phase_F_bound hk1 hm1 hAk_nn hAk_ub hsmall
  -- Conclude cos(n φ_m - k π) = cos(2 k m π - n ψ(θ_m)) = cos(n ψ(θ_m)) ≥ 0!
  have harg_eq : (n : ℝ) * φ_m - (k : ℝ) * Real.pi =
      ((k * m : ℕ) : ℝ) * (2 * Real.pi) - (n : ℝ) * ψ θ_m := by
    dsimp [ψ, φ, φ_m, θ_m, h]
    push_cast; field_simp [hn_pos.ne']; ring
  rw [harg_eq, sub_eq_add_neg, add_comm, Real.cos_add_nat_mul_two_pi, Real.cos_neg]
  refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
  · have h1 : 0 ≤ (n : ℝ) * ψ θ_m := mul_nonneg hn_pos.le hψ_nonneg
    linarith [Real.pi_pos]
  · calc (n : ℝ) * ψ θ_m ≤ (n : ℝ) * F θ_m := by gcongr
      _ ≤ Real.pi / 2 := hnF_le

/-! ## 4. Main Constructive-Interference Lower Bound (Lemma A, ALL `n ≥ 64`) -/

/-- Uniform small-tail bound `((n - 1) / 2) * 2^{-(n/2)} < 1 / 100` for all `n ≥ 64`. -/
private lemma half_n_mul_two_pow_neg_lt {n : ℕ} (hn : 64 ≤ n) :
    ((n : ℝ) / 2) * ((2 : ℝ) ^ n)⁻¹.sqrt < (1 : ℝ) / 100 := by
  -- Prove 100 * n < 2^(n/2) by induction for n ≥ 64, equivalently (50 * n)^2 < 2^n!
  have hpow : ∀ m : ℕ, 64 ≤ m → (50 * m) ^ 2 < 2 ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk : 64 ≤ k
      · have h1 := ih hk
        have hstep : (50 * (k + 1)) ^ 2 ≤ 2 * (50 * k) ^ 2 := by nlinarith
        calc (50 * (k + 1)) ^ 2 ≤ 2 * (50 * k) ^ 2 := hstep
          _ < 2 * 2 ^ k := by omega
          _ = 2 ^ (k + 1) := by ring
      · have hk63 : k = 63 := by omega
        subst hk63; norm_num
  have hnat : ((50 * n : ℕ) : ℝ) ^ 2 < ((2 : ℝ) ^ n) := by
    exact_mod_cast hpow n hn
  have hsq : (50 * (n : ℝ)) < Real.sqrt ((2 : ℝ) ^ n) := by
    rw [Real.lt_sqrt (by positivity)]
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hnat
  rw [Real.sqrt_inv]
  rw [show (n : ℝ) / 2 * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ = (n : ℝ) / (2 * Real.sqrt ((2 : ℝ) ^ n)) by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring]
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- Hoisted multisection term (top-level to keep `Real.pi` opaque to `whnf`). -/
private noncomputable def multTerm (d k m : ℕ) : ℂ :=
  (-1 : ℂ) ^ k *
    (1 - (trigRatio d k : ℂ) *
      Complex.exp (I * (((2 * m + 1 : ℕ) : ℂ) * (Real.pi : ℂ) / ((d + 1 : ℕ) : ℂ))))⁻¹ ^ (d + 1)

private lemma multTerm_conj {d k m : ℕ} (hm : m < d + 1) :
    (multTerm d k (d - m)).re = (multTerm d k m).re := by
  unfold multTerm
  have hexp_conj : Complex.exp (I * (((2 * (d - m) + 1 : ℕ) : ℂ) * (Real.pi : ℂ) / ((d + 1 : ℕ) : ℂ))) =
      starRingEnd ℂ (Complex.exp (I * (((2 * m + 1 : ℕ) : ℂ) * (Real.pi : ℂ) / ((d + 1 : ℕ) : ℂ)))) := by
    rw [← Complex.exp_conj]
    have harg : starRingEnd ℂ (I * (((2 * m + 1 : ℕ) : ℂ) * (Real.pi : ℂ) / ((d + 1 : ℕ) : ℂ))) =
        I * (((2 * (d - m) + 1 : ℕ) : ℂ) * (Real.pi : ℂ) / ((d + 1 : ℕ) : ℂ)) - 2 * (Real.pi : ℂ) * I := by
      simp only [map_mul, Complex.conj_I, map_div₀, Complex.conj_natCast, Complex.conj_ofReal]
      have hsub : ((2 * (d - m) + 1 : ℕ) : ℂ) = 2 * ((d + 1 : ℕ) : ℂ) - ((2 * m + 1 : ℕ) : ℂ) := by
        have : 2 * (d - m) + 1 + (2 * m + 1) = 2 * (d + 1) := by omega
        have hC : ((2 * (d - m) + 1 + (2 * m + 1) : ℕ) : ℂ) = ((2 * (d + 1) : ℕ) : ℂ) := by
          exact_mod_cast this
        push_cast at hC ⊢; linear_combination hC
      rw [hsub]
      have hn_ne : ((d + 1 : ℕ) : ℂ) ≠ 0 := by positivity
      field_simp [hn_ne]; ring
    rw [harg, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  have hconj_all : (-1 : ℂ) ^ k * (1 - (trigRatio d k : ℂ) *
      Complex.exp (I * (((2 * (d - m) + 1 : ℕ) : ℂ) * (Real.pi : ℂ) / ((d + 1 : ℕ) : ℂ))))⁻¹ ^ (d + 1) =
      starRingEnd ℂ ((-1 : ℂ) ^ k * (1 - (trigRatio d k : ℂ) *
        Complex.exp (I * (((2 * m + 1 : ℕ) : ℂ) * (Real.pi : ℂ) / ((d + 1 : ℕ) : ℂ))))⁻¹ ^ (d + 1)) := by
    rw [hexp_conj]
    simp only [map_mul, map_pow, map_inv₀, map_sub, map_one, map_neg, Complex.conj_ofReal]
  rw [hconj_all, Complex.conj_re]

private lemma multTerm_zero_re {d k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ d / 2) :
    (multTerm d k 0).re =
      (Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ)) /
        Real.sin (Real.pi / ((d + 1 : ℕ) : ℝ))) ^ (d + 1) := by
  unfold multTerm
  have hlead := (leading_term_exact hk1 hk2).1
  have harg : I * (((2 * 0 + 1 : ℕ) : ℂ) * (Real.pi : ℂ) / ((d + 1 : ℕ) : ℂ)) =
      ((Real.pi / ((d + 1 : ℕ) : ℝ) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [harg, hlead, mul_inv, mul_pow, ← Complex.exp_neg, neg_mul, neg_neg, ← Complex.exp_natCast_mul]
  have hexp_n : ((d + 1 : ℕ) : ℂ) * ((((k : ℝ) * (Real.pi / ((d + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * I) =
      ((k : ℕ) : ℂ) * ((Real.pi : ℂ) * I) := by
    push_cast; field_simp [show ((d : ℂ) + 1) ≠ 0 by exact_mod_cast (Nat.succ_ne_zero d)]
  rw [hexp_n, Complex.exp_natCast_mul, Complex.exp_pi_mul_I]
  have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hre_arg : ((k + 1 : ℕ) : ℝ) * (Real.pi / ((d + 1 : ℕ) : ℝ)) =
      ((k + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ) := by ring
  rw [hre_arg, ← Complex.ofReal_inv, ← Complex.ofReal_pow, inv_div]
  have hreorder : (-1 : ℂ) ^ k *
      ((((Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ)) /
          Real.sin (Real.pi / ((d + 1 : ℕ) : ℝ))) ^ (d + 1) : ℝ) : ℂ) * (-1 : ℂ) ^ k) =
      (((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) *
        (((Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ)) /
          Real.sin (Real.pi / ((d + 1 : ℕ) : ℝ))) ^ (d + 1) : ℝ) : ℂ)) := by ring
  rw [hreorder, hsign, one_mul, Complex.ofReal_re]

/-- Pointwise amplitude & phase-sign bound for `multTerm d k m` (`1 ≤ m ≤ d / 2`). -/
private lemma multTerm_neg_part_bound {d k m : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ d / 2)
    (hm1 : 1 ≤ m) (hm2 : m ≤ d / 2) :
    let n : ℕ := d + 1
    let h : ℝ := Real.pi / (n : ℝ)
    let r : ℝ := trigRatio d k
    let L₀ : ℝ := (Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) /
      Real.sin (Real.pi / (n : ℝ))) ^ n
    let A_k : ℝ := Real.sin ((k : ℝ) * h) * Real.sin (((k + 1 : ℕ) : ℝ) * h) / (Real.sin h) ^ 2
    let B_m : ℝ := Real.sin ((m : ℝ) * h) * Real.sin (((m + 1 : ℕ) : ℝ) * h)
    max 0 (-(multTerm d k m).re) / L₀ ≤ ((1 + 4 * A_k * B_m) ^ n)⁻¹.sqrt ∧
    (0 ≤ Real.cos ((n : ℝ) * Real.arctan (r * Real.sin (((2 * m + 1 : ℕ) : ℝ) * h) /
      (1 - r * Real.cos (((2 * m + 1 : ℕ) : ℝ) * h))) - (k : ℝ) * Real.pi) →
      max 0 (-(multTerm d k m).re) / L₀ = 0) := by
  intro n h r L₀ A_k B_m
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have ⟨hr_pos, hr_le1⟩ := trigRatio_bounds hk1 hk2
  have hsin_h : 0 < Real.sin h :=
    Real.sin_pos_of_pos_of_lt_pi hh_pos (by
      dsimp [h]; rw [div_lt_iff₀ hn_pos]
      have h1lt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      nlinarith only [h1lt, Real.pi_pos])
  have hsin_k1 : 0 < Real.sin (((k + 1 : ℕ) : ℝ) * h) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
      dsimp [h]; rw [mul_div_assoc', div_lt_iff₀ hn_pos]
      have hk1lt : ((k + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : k + 1 < n)
      nlinarith only [hk1lt, Real.pi_pos])
  have hL0_pos : 0 < L₀ := by
    dsimp [L₀]
    have h1 : Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) = Real.sin (((k + 1 : ℕ) : ℝ) * h) := by
      dsimp [h]; congr 1; ring
    rw [h1]; exact pow_pos (div_pos hsin_k1 hsin_h) n
  let θ_m : ℝ := ((2 * m + 1 : ℕ) : ℝ) * h
  have hθ0 : 0 < θ_m := by dsimp [θ_m]; positivity
  have hθpi : θ_m ≤ Real.pi := by
    dsimp [θ_m, h]; rw [mul_div_assoc', div_le_iff₀ hn_pos]
    have hmle : ((2 * m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * m + 1 ≤ n)
    nlinarith only [hmle, Real.pi_pos]
  have ⟨hDm_pos, hre_m⟩ := complex_inv_pow_re (n := n) hr_pos hr_le1 hθ0 hθpi
  have harg_m : I * (((2 * m + 1 : ℕ) : ℂ) * (Real.pi : ℂ) / ((d + 1 : ℕ) : ℂ)) = (θ_m : ℂ) * I := by
    dsimp [θ_m, h, n]; push_cast; ring
  have hTm_re : (multTerm d k m).re =
      (((1 - 2 * r * Real.cos θ_m + r ^ 2) ^ n)⁻¹).sqrt *
        Real.cos ((n : ℝ) * Real.arctan (r * Real.sin θ_m / (1 - r * Real.cos θ_m)) - (k : ℝ) * Real.pi) := by
    unfold multTerm
    rw [harg_m, show (-1 : ℂ) ^ k = (((-1 : ℝ) ^ k : ℝ) : ℂ) by push_cast; rfl,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre_m]
    have hcos_sub : Real.cos ((n : ℝ) * Real.arctan (r * Real.sin θ_m / (1 - r * Real.cos θ_m)) - (k : ℝ) * Real.pi) =
        (-1 : ℝ) ^ k * Real.cos ((n : ℝ) * Real.arctan (r * Real.sin θ_m / (1 - r * Real.cos θ_m))) := by
      rw [Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]; ring
    rw [hcos_sub]; ring
  have hD0_eq : 1 - 2 * r * Real.cos h + r ^ 2 = (Real.sin h / Real.sin (((k + 1 : ℕ) : ℝ) * h)) ^ 2 :=
    (leading_term_exact hk1 hk2).2.2
  have hDrat : (1 - 2 * r * Real.cos θ_m + r ^ 2) / (1 - 2 * r * Real.cos h + r ^ 2) = 1 + 4 * A_k * B_m :=
    D_ratio_eq (m := m) hk1 hk2
  have hsqrt_rat : (((1 - 2 * r * Real.cos θ_m + r ^ 2) ^ n)⁻¹).sqrt / L₀ =
      ((1 + 4 * A_k * B_m) ^ n)⁻¹.sqrt := by
    have hL0_eq : L₀ = (Real.sin (((k + 1 : ℕ) : ℝ) * h) / Real.sin h) ^ n := by
      dsimp [L₀, h]; rw [mul_div_assoc]
    have hL0_D0 : L₀ = (((1 - 2 * r * Real.cos h + r ^ 2) ^ n)⁻¹).sqrt := by
      rw [hD0_eq, ← pow_mul, mul_comm 2 n, pow_mul, Real.sqrt_inv,
        Real.sqrt_sq (pow_nonneg (div_nonneg hsin_h.le hsin_k1.le) n), ← inv_pow, inv_div, hL0_eq]
    rw [hL0_D0, ← Real.sqrt_div (inv_nonneg.mpr (pow_nonneg hDm_pos.le n))]
    congr 1
    have hdiv_id : ((1 - 2 * r * Real.cos θ_m + r ^ 2) ^ n)⁻¹ / ((1 - 2 * r * Real.cos h + r ^ 2) ^ n)⁻¹ =
        ((1 - 2 * r * Real.cos θ_m + r ^ 2) / (1 - 2 * r * Real.cos h + r ^ 2))⁻¹ ^ n := by
      rw [div_inv_eq_mul, mul_comm, ← div_eq_mul_inv, ← div_pow, ← inv_div]
    rw [hdiv_id, hDrat, inv_pow]
  refine ⟨?_, ?_⟩
  · rw [hTm_re]
    have hcos_ge : -1 ≤ Real.cos ((n : ℝ) * Real.arctan (r * Real.sin θ_m / (1 - r * Real.cos θ_m)) - (k : ℝ) * Real.pi) :=
      Real.neg_one_le_cos _
    have hle_mag : max 0 (-((((1 - 2 * r * Real.cos θ_m + r ^ 2) ^ n)⁻¹).sqrt *
        Real.cos ((n : ℝ) * Real.arctan (r * Real.sin θ_m / (1 - r * Real.cos θ_m)) - (k : ℝ) * Real.pi))) ≤
        (((1 - 2 * r * Real.cos θ_m + r ^ 2) ^ n)⁻¹).sqrt := by
      apply max_le (Real.sqrt_nonneg _)
      nlinarith only [hcos_ge, Real.sqrt_nonneg (((1 - 2 * r * Real.cos θ_m + r ^ 2) ^ n)⁻¹)]
    calc max 0 (-(_ * _)) / L₀
        ≤ (((1 - 2 * r * Real.cos θ_m + r ^ 2) ^ n)⁻¹).sqrt / L₀ :=
          div_le_div_of_nonneg_right hle_mag hL0_pos.le
      _ = ((1 + 4 * A_k * B_m) ^ n)⁻¹.sqrt := hsqrt_rat
  · intro hcos_nn
    rw [hTm_re]
    have hprod_nn : 0 ≤ (((1 - 2 * r * Real.cos θ_m + r ^ 2) ^ n)⁻¹).sqrt *
        Real.cos ((n : ℝ) * Real.arctan (r * Real.sin θ_m / (1 - r * Real.cos θ_m)) - (k : ℝ) * Real.pi) :=
      mul_nonneg (Real.sqrt_nonneg _) hcos_nn
    rw [max_eq_left (by linarith), zero_div]

/-- Pure real geometric-sum bound for the middle tail in Case A2 (extracted to keep heartbeats small). -/
private lemma lemmaA_case2_geom_sum {n : ℕ} {u S : ℝ} (hu_ge4 : 4 ≤ u) (hS_ge : Real.sqrt 2 ≤ S)
    (E_mid : Finset ℕ)
    (hE_sub : ∀ m ∈ E_mid, m < n)
    (hE_gt : ∀ m ∈ E_mid, (47 : ℝ) / 100 * u ^ 2 < S * ((2 * m + 1 : ℕ) : ℝ)) :
    ∑ m ∈ E_mid, Real.exp (-((249 : ℝ) / 100 * u * (S * ((2 * m + 1 : ℕ) : ℝ) / u ^ 2) ^ 2)) <
      (30 : ℝ) / 100 := by
  have hu_pos : 0 < u := by linarith
  have hS_pos : 0 < S := lt_of_lt_of_le (Real.sqrt_pos.mpr zero_lt_two) hS_ge
  by_cases hEemp : E_mid = ∅
  · rw [hEemp, Finset.sum_empty]; norm_num
  have hEne : E_mid.Nonempty := Finset.ne_empty_iff_nonempty.mp hEemp
  let m₀ : ℕ := E_mid.min' hEne
  have hm₀_mem : m₀ ∈ E_mid := Finset.min'_mem E_mid hEne
  have hm₀_gt : (47 : ℝ) / 100 < S * ((2 * m₀ + 1 : ℕ) : ℝ) / u ^ 2 := by
    rw [lt_div_iff₀ (pow_pos hu_pos 2)]
    exact hE_gt m₀ hm₀_mem
  let dt : ℝ := 2 * S / u ^ 2
  have hdt_pos : 0 < dt := by dsimp [dt]; positivity
  let step : ℝ := (249 : ℝ) / 100 * u * (2 * (47 / 100) * dt)
  have hstep_lb : (13 : ℝ) / 2 / u ≤ step := by
    have hsqrt2 : (1414 : ℝ) / 1000 < Real.sqrt 2 :=
      (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    dsimp [step, dt]
    have hrew : (249 : ℝ) / 100 * u * (2 * (47 / 100) * (2 * S / u ^ 2)) =
        ((249 : ℝ) / 100 * 4 * (47 / 100) * S) / u := by
      field_simp [hu_pos.ne']; ring
    rw [hrew]
    apply div_le_div_of_nonneg_right _ hu_pos.le
    calc (13 : ℝ) / 2 ≤ (249 : ℝ) / 100 * 4 * (47 / 100) * (1414 / 1000) := by norm_num
      _ ≤ (249 : ℝ) / 100 * 4 * (47 / 100) * S := by gcongr; linarith
  have hstep_pos : 0 < step := lt_of_lt_of_le (by positivity) hstep_lb
  have hterm_geom : ∀ m ∈ E_mid,
      Real.exp (-((249 : ℝ) / 100 * u * (S * ((2 * m + 1 : ℕ) : ℝ) / u ^ 2) ^ 2)) ≤
      Real.exp (-((11 : ℝ) / 20 * u)) * (Real.exp (-step)) ^ (m - m₀) := by
    intro m hm
    have hm_ge : m₀ ≤ m := Finset.min'_le E_mid m hm
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have htm_eq : S * ((2 * m + 1 : ℕ) : ℝ) / u ^ 2 =
        S * ((2 * m₀ + 1 : ℕ) : ℝ) / u ^ 2 + ((m - m₀ : ℕ) : ℝ) * dt := by
      dsimp [dt]; rw [Nat.cast_sub hm_ge]; push_cast; ring
    have htm_ge : (47 : ℝ) / 100 + ((m - m₀ : ℕ) : ℝ) * dt ≤ S * ((2 * m + 1 : ℕ) : ℝ) / u ^ 2 := by
      rw [htm_eq]; linarith
    have hsq_ge : ((47 : ℝ) / 100) ^ 2 + 2 * ((47 : ℝ) / 100) * (((m - m₀ : ℕ) : ℝ) * dt) ≤
        (S * ((2 * m + 1 : ℕ) : ℝ) / u ^ 2) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) htm_ge 2
      nlinarith only [hsq, sq_nonneg (((m - m₀ : ℕ) : ℝ) * dt)]
    have h55 : (11 : ℝ) / 20 ≤ (249 : ℝ) / 100 * ((47 : ℝ) / 100) ^ 2 := by norm_num
    have hmul := mul_le_mul_of_nonneg_left hsq_ge (show 0 ≤ (249 : ℝ) / 100 * u by positivity)
    dsimp [step]; nlinarith only [h55, hmul, hu_pos]
  have hsum_le_geom : ∑ m ∈ E_mid,
      Real.exp (-((249 : ℝ) / 100 * u * (S * ((2 * m + 1 : ℕ) : ℝ) / u ^ 2) ^ 2)) ≤
      Real.exp (-((11 : ℝ) / 20 * u)) * (1 - Real.exp (-step))⁻¹ := by
    calc ∑ m ∈ E_mid, Real.exp (-((249 : ℝ) / 100 * u * (S * ((2 * m + 1 : ℕ) : ℝ) / u ^ 2) ^ 2))
        ≤ ∑ m ∈ E_mid, Real.exp (-((11 : ℝ) / 20 * u)) * (Real.exp (-step)) ^ (m - m₀) :=
          Finset.sum_le_sum hterm_geom
      _ = ∑ j ∈ E_mid.image (fun m => m - m₀),
            Real.exp (-((11 : ℝ) / 20 * u)) * (Real.exp (-step)) ^ j := by
          rw [Finset.sum_image]
          intro a ha b hb hab
          dsimp only at hab
          have ha0 : m₀ ≤ a := Finset.min'_le E_mid a ha
          have hb0 : m₀ ≤ b := Finset.min'_le E_mid b hb
          omega
      _ ≤ ∑ j ∈ Finset.range n, Real.exp (-((11 : ℝ) / 20 * u)) * (Real.exp (-step)) ^ j := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro j hj
          rcases Finset.mem_image.mp hj with ⟨m, hm, rfl⟩
          have hmlt := hE_sub m hm
          exact Finset.mem_range.mpr (by omega)
      _ = Real.exp (-((11 : ℝ) / 20 * u)) * ∑ j ∈ Finset.range n, (Real.exp (-step)) ^ j := by
          rw [← Finset.mul_sum]
      _ ≤ Real.exp (-((11 : ℝ) / 20 * u)) * (1 - Real.exp (-step))⁻¹ := by
          gcongr
          have hlt1 : Real.exp (-step) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hstep_pos)
          have hpos : 0 < 1 - Real.exp (-step) := by linarith
          rw [geom_sum_eq hlt1.ne n,
            show ((Real.exp (-step)) ^ n - 1) / (Real.exp (-step) - 1) =
              (1 - (Real.exp (-step)) ^ n) / (1 - Real.exp (-step)) by
                have hne1 : 1 - Real.exp (-step) ≠ 0 := hpos.ne'
                have hne2 : Real.exp (-step) - 1 ≠ 0 := by linarith
                field_simp [hne1, hne2]; ring, div_eq_mul_inv]
          have hnum : 1 - (Real.exp (-step)) ^ n ≤ 1 := by linarith only [pow_nonneg (Real.exp_pos (-step)).le n]
          simpa using mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hpos.le)
  have hinv_le : (1 - Real.exp (-step))⁻¹ ≤ 1 + (2 / 13 : ℝ) * u := by
    calc (1 - Real.exp (-step))⁻¹ ≤ 1 + step⁻¹ := inv_one_sub_exp_neg_le hstep_pos
      _ ≤ 1 + ((13 : ℝ) / 2 / u)⁻¹ := by gcongr
      _ = 1 + (2 / 13 : ℝ) * u := by rw [inv_div]; ring
  let v : ℝ := u - 4
  have hv0 : 0 ≤ v := by dsimp [v]; linarith
  have hlin_exp : 1 + (2 / 13 : ℝ) * u ≤ (21 / 13 : ℝ) * Real.exp ((11 : ℝ) / 20 * v) := by
    have h1 : 1 + (2 / 13 : ℝ) * u = (21 / 13 : ℝ) * (1 + (2 / 21 : ℝ) * v) := by
      dsimp [v]; ring
    have h2 : 1 + (2 / 21 : ℝ) * v ≤ Real.exp ((2 / 21 : ℝ) * v) := by
      linarith [Real.add_one_le_exp ((2 / 21 : ℝ) * v)]
    have h3 : Real.exp ((2 / 21 : ℝ) * v) ≤ Real.exp ((11 : ℝ) / 20 * v) :=
      Real.exp_le_exp.mpr (by nlinarith only [hv0])
    rw [h1]; nlinarith only [h2, h3]
  have hcancel : Real.exp (-((11 : ℝ) / 20 * u)) * Real.exp ((11 : ℝ) / 20 * v) =
      Real.exp (-((22 : ℝ) / 10)) := by
    rw [← Real.exp_add]; congr 1; dsimp [v]; ring
  have he22 : Real.exp (-((22 : ℝ) / 10)) ≤ ((1 + ((22 : ℝ) / 10) / 4) ^ 4)⁻¹ :=
    exp_neg_le_inv_quartic (by norm_num)
  calc ∑ m ∈ E_mid, Real.exp (-((249 : ℝ) / 100 * u * (S * ((2 * m + 1 : ℕ) : ℝ) / u ^ 2) ^ 2))
      ≤ Real.exp (-((11 : ℝ) / 20 * u)) * (1 - Real.exp (-step))⁻¹ := hsum_le_geom
    _ ≤ Real.exp (-((11 : ℝ) / 20 * u)) * (1 + (2 / 13 : ℝ) * u) := by gcongr
    _ ≤ Real.exp (-((11 : ℝ) / 20 * u)) * ((21 / 13 : ℝ) * Real.exp ((11 : ℝ) / 20 * v)) := by gcongr
    _ = (21 / 13 : ℝ) * (Real.exp (-((11 : ℝ) / 20 * u)) * Real.exp ((11 : ℝ) / 20 * v)) := by ring
    _ = (21 / 13 : ℝ) * Real.exp (-((22 : ℝ) / 10)) := by rw [hcancel]
    _ ≤ (21 / 13 : ℝ) * ((1 + ((22 : ℝ) / 10) / 4) ^ 4)⁻¹ := by gcongr
    _ < (30 : ℝ) / 100 := by norm_num

/-- **Lemma A (Constructive-Interference Lower Bound, ALL `d ≥ 63`):**
For ALL `d ≥ 63` (`n = d + 1 ≥ 64`) and ALL `1 ≤ k ≤ d / 2`:
`(-1)^k * (hStar_T d).eval (trigPoint d k) / (1 + (trigRatio d k)^(d + 1))^(d + 1)`
  `> (1 / (d + 1)) * (sin((k + 1)π/(d + 1)) / sin(π/(d + 1)))^(d + 1)`. -/
theorem lemmaA_lower_bound {d k : ℕ} (hd : 63 ≤ d) (hk1 : 1 ≤ k) (hk2 : k ≤ d / 2) :
    let n : ℕ := d + 1
    let r : ℝ := trigRatio d k
    let L₀ : ℝ := (Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) /
      Real.sin (Real.pi / (n : ℝ))) ^ n
    (1 / (n : ℝ)) * L₀ <
      (-1 : ℝ) ^ k * ((hStar_T d).eval (trigPoint d k) / (1 + r ^ n) ^ n) := by
  intro n r L₀
  have hn_ge : 64 ≤ n := by dsimp [n]; omega
  have hn_geR : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let h : ℝ := Real.pi / (n : ℝ)
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have ⟨hr_pos, hr_le1⟩ := trigRatio_bounds hk1 hk2
  have hsin_h : 0 < Real.sin h :=
    Real.sin_pos_of_pos_of_lt_pi hh_pos (by
      dsimp [h]; rw [div_lt_iff₀ hn_pos]
      have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      nlinarith [Real.pi_pos])
  have hsin_k1 : 0 < Real.sin (((k + 1 : ℕ) : ℝ) * h) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
      dsimp [h]; rw [mul_div_assoc', div_lt_iff₀ hn_pos]
      have : ((k + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : k + 1 < n)
      nlinarith [Real.pi_pos])
  have hL0_pos : 0 < L₀ := by
    dsimp [L₀]
    have h1 : Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) = Real.sin (((k + 1 : ℕ) : ℝ) * h) := by
      dsimp [h]; congr 1; ring
    rw [h1]; positivity
  -- Take real part of multisection identity multiplied by (-1)^k
  let T : ℕ → ℂ := multTerm d k
  have hmult : (-1 : ℝ) ^ k * ((hStar_T d).eval (trigPoint d k) / (1 + r ^ n) ^ n) =
      (1 / (n : ℝ)) * ∑ m ∈ Finset.range n, (T m).re := by
    have hm := hStar_T_multisection d hr_pos.le hr_le1
    have hmul := congrArg (fun z : ℂ => ((-1 : ℂ) ^ k * z).re) hm
    have hlhs : ((-1 : ℂ) ^ k * ((((hStar_T d).eval (-(r ^ n)) / (1 + r ^ n) ^ n : ℝ) : ℂ))).re =
        (-1 : ℝ) ^ k * ((hStar_T d).eval (trigPoint d k) / (1 + r ^ n) ^ n) := by
      rw [show (-1 : ℂ) ^ k = (((-1 : ℝ) ^ k : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_mul,
        Complex.ofReal_re]
      rfl
    have hrhs : ((-1 : ℂ) ^ k * (((n : ℂ)⁻¹) * ∑ m ∈ Finset.range n,
        (1 - (r : ℂ) * Complex.exp (I * (((2 * m + 1 : ℕ) : ℂ) * (Real.pi : ℂ) / (n : ℂ))))⁻¹ ^ n)).re =
        (1 / (n : ℝ)) * ∑ m ∈ Finset.range n, (T m).re := by
      rw [← mul_assoc, mul_comm ((-1 : ℂ) ^ k) ((n : ℂ)⁻¹), mul_assoc, Finset.mul_sum,
        show ((n : ℂ)⁻¹) = (((1 / (n : ℝ) : ℝ) : ℂ)) by push_cast; rw [one_div],
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
      rfl
    rw [hlhs, hrhs] at hmul
    exact hmul
  -- Evaluate T 0 and T (n - 1): both have real part L₀!
  have hT_conj : ∀ m < n, (T (n - 1 - m)).re = (T m).re := fun m hm => multTerm_conj hm
  have hT0 : (T 0).re = L₀ := multTerm_zero_re hk1 hk2
  -- Split ∑_{m < n} (T m).re = 2 L₀ + ∑_{m ∈ Ico 1 (n - 1)} (T m).re
  -- and bound negative part by 2 * ∑_{m=1}^{d/2} max(0, -(T m).re)!
  have hsum_ge : 2 * L₀ - 2 * ∑ m ∈ Finset.Icc 1 (d / 2), max 0 (-(T m).re) ≤
      ∑ m ∈ Finset.range n, (T m).re := by
    have hsplit : ∑ m ∈ Finset.range n, (T m).re =
        (T 0).re + (T (n - 1)).re + ∑ m ∈ Finset.Ico 1 (n - 1), (T m).re := by
      have hn2 : n = (n - 2) + 1 + 1 := by omega
      have hIco : ∑ m ∈ Finset.Ico 1 (n - 1), (T m).re = ∑ j ∈ Finset.range (n - 2), (T (j + 1)).re := by
        refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
        · intro m hm; simp only [Finset.mem_Ico, Finset.mem_range] at hm ⊢; omega
        · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
        · intro j hj; simp only [Finset.mem_range] at hj
          exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro m hm; simp only [Finset.mem_Ico] at hm
          rw [show m - 1 + 1 = m by omega]
      rw [hIco]
      conv_lhs => rw [hn2, Finset.sum_range_succ, Finset.sum_range_succ']
      have h1 : (T ((n - 2) + 1)).re = (T (n - 1)).re := by congr 2; omega
      rw [h1]; ring
    have hTn1 : (T (n - 1)).re = L₀ := by
      have := hT_conj 0 (by omega)
      simpa using this.trans hT0
    rw [hsplit, hT0, hTn1]
    have hneg_le : -(∑ m ∈ Finset.Ico 1 (n - 1), (T m).re) ≤
        ∑ m ∈ Finset.Ico 1 (n - 1), max 0 (-(T m).re) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum (fun m _ => le_max_right 0 (-(T m).re))
    have hsymm_le : ∑ m ∈ Finset.Ico 1 (n - 1), max 0 (-(T m).re) ≤
        2 * ∑ m ∈ Finset.Icc 1 (d / 2), max 0 (-(T m).re) := by
      let S1 : Finset ℕ := Finset.Icc 1 (d / 2)
      let S2 : Finset ℕ := (Finset.Ico 1 (n - 1)).filter (fun m => d / 2 < m)
      have hunion : Finset.Ico 1 (n - 1) = S1 ∪ S2 := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc, Finset.mem_filter, S1, S2]
        constructor
        · intro hm; by_cases hle : m ≤ d / 2
          · exact Or.inl ⟨hm.1, hle⟩
          · exact Or.inr ⟨hm, by omega⟩
        · rintro (⟨h1, h2⟩ | ⟨hm, _⟩)
          · exact ⟨h1, by omega⟩
          · exact hm
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        simp only [Finset.mem_Icc, Finset.mem_filter, S1, S2] at hm1 hm2; omega
      rw [hunion, Finset.sum_union hdisj]
      have hS2_le : ∑ m ∈ S2, max 0 (-(T m).re) ≤ ∑ m ∈ S1, max 0 (-(T m).re) := by
        have hmaps : ∀ m ∈ S2, n - 1 - m ∈ S1 := by
          intro m hm; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc, S1, S2] at hm ⊢
          omega
        have hinj : Set.InjOn (fun m => n - 1 - m) (S2 : Set ℕ) := by
          intro a ha b hb hab; dsimp only at hab
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, S2] at ha hb; omega
        have heq_img : ∑ m ∈ S2, max 0 (-(T m).re) = ∑ m ∈ S2.image (fun j => n - 1 - j), max 0 (-(T m).re) := by
          rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
          refine Finset.sum_congr rfl (fun m hm => ?_)
          have hmlt : m < n := by simp only [Finset.mem_filter, Finset.mem_Ico, S2] at hm; omega
          rw [hT_conj m hmlt]
        rw [heq_img]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          (fun _ _ _ => le_max_left 0 _)
      linarith
    linarith
  -- Goal reduces to proving: ∑_{m=1}^{d/2} max(0, -(T m).re) / L₀ < 1 / 2!
  suffices htail_lt : ∑ m ∈ Finset.Icc 1 (d / 2), max 0 (-(T m).re) / L₀ < 1 / 2 by
    rw [hmult]
    have hmul_tail : ∑ m ∈ Finset.Icc 1 (d / 2), max 0 (-(T m).re) < (1 / 2) * L₀ := by
      have h1 := mul_lt_mul_of_pos_right htail_lt hL0_pos
      rw [Finset.sum_mul] at h1
      have heq : ∑ m ∈ Finset.Icc 1 (d / 2), (max 0 (-(T m).re) / L₀) * L₀ =
          ∑ m ∈ Finset.Icc 1 (d / 2), max 0 (-(T m).re) :=
        Finset.sum_congr rfl (fun _ _ => div_mul_cancel₀ _ hL0_pos.ne')
      rw [heq] at h1; exact h1
    have hgt : L₀ < ∑ m ∈ Finset.range n, (T m).re := by linarith
    exact mul_lt_mul_of_pos_left hgt (by positivity)
  -- Express each term max(0, -(T m).re) / L₀ in terms of A_k, B_m, and cos(n φ_m - k π)
  let A_k : ℝ := Real.sin ((k : ℝ) * h) * Real.sin (((k + 1 : ℕ) : ℝ) * h) / (Real.sin h) ^ 2
  let B : ℕ → ℝ := fun m => Real.sin ((m : ℝ) * h) * Real.sin (((m + 1 : ℕ) : ℝ) * h)
  have hterm_bound : ∀ m ∈ Finset.Icc 1 (d / 2),
      max 0 (-(T m).re) / L₀ ≤ ((1 + 4 * A_k * B m) ^ n)⁻¹.sqrt ∧
      (0 ≤ Real.cos ((n : ℝ) * Real.arctan (r * Real.sin (((2 * m + 1 : ℕ) : ℝ) * h) /
        (1 - r * Real.cos (((2 * m + 1 : ℕ) : ℝ) * h))) - (k : ℝ) * Real.pi) →
        max 0 (-(T m).re) / L₀ = 0) := fun m hm =>
    multTerm_neg_part_bound hk1 hk2 (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
  have hBm_nn : ∀ m ∈ Finset.Icc 1 (d / 2), 0 ≤ B m := by
    intro m hm; have ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    dsimp [B]
    have h1 : 0 ≤ Real.sin ((m : ℝ) * h) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by
      dsimp [h]; rw [mul_div_assoc', div_le_iff₀ hn_pos]
      have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : m ≤ n)
      nlinarith [Real.pi_pos])
    have h2 : 0 ≤ Real.sin (((m + 1 : ℕ) : ℝ) * h) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by
      dsimp [h]; rw [mul_div_assoc', div_le_iff₀ hn_pos]
      have : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ n)
      nlinarith [Real.pi_pos])
    exact mul_nonneg h1 h2
  have hAk_nn : 0 ≤ A_k := by
    dsimp [A_k]
    have h1 : 0 ≤ Real.sin ((k : ℝ) * h) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by
      dsimp [h]; rw [mul_div_assoc', div_le_iff₀ hn_pos]
      have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k ≤ n)
      nlinarith [Real.pi_pos])
    exact div_nonneg (mul_nonneg h1 hsin_k1.le) (sq_nonneg _)
  -- Helper: ((1 + x)^n)⁻¹.sqrt ≤ exp(-((n/2)*log 2 * x)) if x ≤ 1, else (2^n)⁻¹.sqrt
  have hratio_split : ∀ x : ℝ, 0 ≤ x →
      ((1 + x) ^ n)⁻¹.sqrt ≤ Real.exp (-((n : ℝ) / 2 * Real.log 2 * x)) + ((2 : ℝ) ^ n)⁻¹.sqrt := by
    intro x hx
    by_cases h1 : x ≤ 1
    · have hle := inv_one_add_rpow_le_exp (n := n) hx h1
      have hsq : ((1 + x) ^ n)⁻¹.sqrt ≤ Real.exp (-((n : ℝ) / 2 * Real.log 2 * x)) := by
        calc ((1 + x) ^ n)⁻¹.sqrt ≤ (Real.exp (-((n : ℝ) * Real.log 2 * x))).sqrt :=
              Real.sqrt_le_sqrt hle
          _ = Real.exp (-((n : ℝ) / 2 * Real.log 2 * x)) := by
              rw [show -((n : ℝ) * Real.log 2 * x) = -((n : ℝ) / 2 * Real.log 2 * x) +
                -((n : ℝ) / 2 * Real.log 2 * x) by ring, Real.exp_add, ← sq,
                Real.sqrt_sq (Real.exp_pos _).le]
      linarith [Real.sqrt_nonneg (((2 : ℝ) ^ n)⁻¹)]
    · have h2 : (2 : ℝ) ≤ 1 + x := by linarith
      have hle : ((1 + x) ^ n)⁻¹ ≤ ((2 : ℝ) ^ n)⁻¹ :=
        (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_left₀ zero_le_two h2 n)
      have hsq := Real.sqrt_le_sqrt hle
      linarith [Real.exp_pos (-((n : ℝ) / 2 * Real.log 2 * x))]
  have hsum_2pow : ∑ _m ∈ Finset.Icc 1 (d / 2), ((2 : ℝ) ^ n)⁻¹.sqrt < (1 : ℝ) / 100 := by
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : ((d / 2 + 1 - 1 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      have : 2 * (d / 2 + 1 - 1) ≤ n := by omega
      have hR : (2 : ℝ) * ((d / 2 + 1 - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    calc ((d / 2 + 1 - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ n)⁻¹.sqrt
        ≤ ((n : ℝ) / 2) * ((2 : ℝ) ^ n)⁻¹.sqrt := by gcongr
      _ < (1 : ℝ) / 100 := half_n_mul_two_pow_neg_lt hn_ge
  -- Lower bound sin(j * h) ≥ 2 * j / n and sin((j+1)*h) ≥ 2 * j / n for 1 ≤ j ≤ d/2
  have hsin_linear_lb : ∀ j : ℕ, 1 ≤ j → j ≤ d / 2 →
      2 * (j : ℝ) / (n : ℝ) ≤ Real.sin ((j : ℝ) * h) ∧
      2 * (j : ℝ) / (n : ℝ) ≤ Real.sin (((j + 1 : ℕ) : ℝ) * h) := by
    intro j hj1 hj2
    have hj_pi2 : (j : ℝ) * h ≤ Real.pi / 2 := by
      dsimp [h]; rw [mul_div_assoc', div_le_div_iff₀ hn_pos zero_lt_two]
      have : (2 : ℝ) * (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * j ≤ n)
      nlinarith [Real.pi_pos]
    have h1 : 2 * (j : ℝ) / (n : ℝ) ≤ Real.sin ((j : ℝ) * h) := by
      have hml := Real.mul_le_sin (by positivity) hj_pi2
      have heq : 2 / Real.pi * ((j : ℝ) * h) = 2 * (j : ℝ) / (n : ℝ) := by
        dsimp [h]; field_simp [Real.pi_ne_zero, hn_pos.ne']
      linarith
    have h2 : Real.sin ((j : ℝ) * h) ≤ Real.sin (((j + 1 : ℕ) : ℝ) * h) := by
      have hr := (trigRatio_bounds hj1 hj2).2
      unfold trigRatio at hr
      have hpos : 0 < Real.sin (((j + 1 : ℕ) : ℝ) * h) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
          dsimp [h]; rw [mul_div_assoc', div_lt_iff₀ hn_pos]
          have : ((j + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : j + 1 < n)
          nlinarith [Real.pi_pos])
      have hrew1 : (j : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ) = (j : ℝ) * h := by dsimp [h, n]; ring
      have hrew2 : ((j + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) * h := by dsimp [h, n]; ring
      rw [hrew1, hrew2] at hr
      exact (div_le_one hpos).mp hr
    exact ⟨h1, le_trans h1 h2⟩
  -- Split into Case A1 (k ≥ 4/5 * √n) and Case A2 (k < 4/5 * √n)
  by_cases hcase : (4 : ℝ) / 5 * Real.sqrt (n : ℝ) ≤ (k : ℝ)
  · -- ===== CASE A1: k ≥ (4 / 5) * √n =====
    have hAk_lb : 4 * ((4 : ℝ) / 5) ^ 2 * (n : ℝ) / Real.pi ^ 2 ≤ A_k := by
      have ⟨hs1, hs2⟩ := hsin_linear_lb k hk1 hk2
      have hsin_ub : Real.sin h ≤ h := Real.sin_le hh_pos.le
      have hksq : ((4 : ℝ) / 5) ^ 2 * (n : ℝ) ≤ (k : ℝ) ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hcase 2
        rw [mul_pow, Real.sq_sqrt hn_pos.le] at hsq
        exact hsq
      dsimp [A_k]
      have hs1_nn : 0 ≤ Real.sin ((k : ℝ) * h) := le_trans (by positivity) hs1
      calc 4 * ((4 : ℝ) / 5) ^ 2 * (n : ℝ) / Real.pi ^ 2
          = 4 * (((4 : ℝ) / 5) ^ 2 * (n : ℝ)) / Real.pi ^ 2 := by ring
        _ ≤ 4 * (k : ℝ) ^ 2 / Real.pi ^ 2 := by gcongr
        _ = (2 * (k : ℝ) / (n : ℝ)) * (2 * (k : ℝ) / (n : ℝ)) / h ^ 2 := by
            dsimp [h]; field_simp [Real.pi_ne_zero, hn_pos.ne']; ring
        _ ≤ Real.sin ((k : ℝ) * h) * Real.sin (((k + 1 : ℕ) : ℝ) * h) / (Real.sin h) ^ 2 := by
            refine div_le_div₀ (by positivity)
              (mul_le_mul hs1 hs2 (by positivity) hs1_nn)
              (pow_pos hsin_h 2) (pow_le_pow_left₀ hsin_h.le hsin_ub 2)
    have hrate : (7 : ℝ) / 5 ≤ (n : ℝ) / 2 * Real.log 2 *
        (4 * (4 * ((4 : ℝ) / 5) ^ 2 * (n : ℝ) / Real.pi ^ 2) * (4 / (n : ℝ) ^ 2)) := by
      have hsimp : (n : ℝ) / 2 * Real.log 2 *
          (4 * (4 * ((4 : ℝ) / 5) ^ 2 * (n : ℝ) / Real.pi ^ 2) * (4 / (n : ℝ) ^ 2)) =
          (32 * ((4 : ℝ) / 5) ^ 2) * Real.log 2 / Real.pi ^ 2 := by
        field_simp [hn_pos.ne', Real.pi_ne_zero]; ring
      rw [hsimp]
      have hlog := log_two_gt_693
      have hpi : Real.pi < 3142 / 1000 := by linarith [Real.pi_lt_d4]
      have hpi2 : Real.pi ^ 2 ≤ (3142 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ Real.pi_pos.le hpi.le 2
      calc (7 : ℝ) / 5 ≤ (32 * ((4 : ℝ) / 5) ^ 2) * (693 / 1000) / (3142 / 1000) ^ 2 := by norm_num
        _ ≤ (32 * ((4 : ℝ) / 5) ^ 2) * Real.log 2 / Real.pi ^ 2 := by
            refine div_le_div₀ (by positivity) (by gcongr) (sq_pos_of_pos Real.pi_pos) hpi2
    have hterm_exp : ∀ m ∈ Finset.Icc 1 (d / 2),
        max 0 (-(T m).re) / L₀ ≤ Real.exp (-((7 : ℝ) / 5 * (m : ℝ) ^ 2)) + ((2 : ℝ) ^ n)⁻¹.sqrt := by
      intro m hm
      have ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
      have ⟨hb1, hb2⟩ := hsin_linear_lb m hm1 hm2
      have hBm_lb : 4 * (m : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤ B m := by
        dsimp [B]
        have hb1_nn : 0 ≤ Real.sin ((m : ℝ) * h) := le_trans (by positivity) hb1
        calc 4 * (m : ℝ) ^ 2 / (n : ℝ) ^ 2
            = (2 * (m : ℝ) / (n : ℝ)) * (2 * (m : ℝ) / (n : ℝ)) := by ring
          _ ≤ Real.sin ((m : ℝ) * h) * Real.sin (((m + 1 : ℕ) : ℝ) * h) :=
              mul_le_mul hb1 hb2 (by positivity) hb1_nn
      have hAB : (7 : ℝ) / 5 * (m : ℝ) ^ 2 ≤ (n : ℝ) / 2 * Real.log 2 * (4 * A_k * B m) := by
        have hBm_pos_lb : 0 ≤ 4 * (m : ℝ) ^ 2 / (n : ℝ) ^ 2 := by positivity
        have hAk_pos_lb : 0 ≤ 4 * ((4 : ℝ) / 5) ^ 2 * (n : ℝ) / Real.pi ^ 2 := by positivity
        have hlog_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_gt_693
        calc (7 : ℝ) / 5 * (m : ℝ) ^ 2
            ≤ ((n : ℝ) / 2 * Real.log 2 *
                (4 * (4 * ((4 : ℝ) / 5) ^ 2 * (n : ℝ) / Real.pi ^ 2) * (4 / (n : ℝ) ^ 2))) * (m : ℝ) ^ 2 := by
              gcongr
          _ = (n : ℝ) / 2 * Real.log 2 *
                (4 * (4 * ((4 : ℝ) / 5) ^ 2 * (n : ℝ) / Real.pi ^ 2) * (4 * (m : ℝ) ^ 2 / (n : ℝ) ^ 2)) := by
              ring
          _ ≤ (n : ℝ) / 2 * Real.log 2 * (4 * A_k * B m) := by
              gcongr
      calc max 0 (-(T m).re) / L₀
          ≤ ((1 + 4 * A_k * B m) ^ n)⁻¹.sqrt := (hterm_bound m hm).1
        _ ≤ Real.exp (-((n : ℝ) / 2 * Real.log 2 * (4 * A_k * B m))) + ((2 : ℝ) ^ n)⁻¹.sqrt :=
            hratio_split _ (mul_nonneg (mul_nonneg (by norm_num) hAk_nn) (hBm_nn m hm))
        _ ≤ Real.exp (-((7 : ℝ) / 5 * (m : ℝ) ^ 2)) + ((2 : ℝ) ^ n)⁻¹.sqrt := by gcongr
    have hsum_exp : ∑ m ∈ Finset.Icc 1 (d / 2), Real.exp (-((7 : ℝ) / 5 * (m : ℝ) ^ 2)) < (4 : ℝ) / 10 := by
      -- Split m = 1 vs m ≥ 2; for all real m ≥ 2, m^2 ≥ 4 + 4*(m - 2) (since (m-2)^2 ≥ 0)
      have hgeom : ∑ m ∈ Finset.Icc 1 (d / 2), Real.exp (-((7 : ℝ) / 5 * (m : ℝ) ^ 2)) ≤
          Real.exp (-((7 : ℝ) / 5)) +
            Real.exp (-((28 : ℝ) / 5)) * (1 - Real.exp (-((28 : ℝ) / 5)))⁻¹ := by
        have hsub : Finset.Icc 1 (d / 2) = insert 1 (Finset.Icc 2 (d / 2)) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsub, Finset.sum_insert (by simp)]
        simp only [Nat.cast_one, one_pow, mul_one]
        refine add_le_add le_rfl ?_
        have hshift : ∑ m ∈ Finset.Icc 2 (d / 2), Real.exp (-((7 : ℝ) / 5 * (m : ℝ) ^ 2)) ≤
            ∑ j ∈ Finset.range (d / 2), Real.exp (-((28 : ℝ) / 5)) * (Real.exp (-((28 : ℝ) / 5))) ^ j := by
          calc ∑ m ∈ Finset.Icc 2 (d / 2), Real.exp (-((7 : ℝ) / 5 * (m : ℝ) ^ 2))
              ≤ ∑ m ∈ Finset.Icc 2 (d / 2), Real.exp (-((28 : ℝ) / 5)) * (Real.exp (-((28 : ℝ) / 5))) ^ (m - 2) := by
                refine Finset.sum_le_sum (fun m hm => ?_)
                have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
                rw [← Real.exp_natCast_mul, ← Real.exp_add]
                apply Real.exp_le_exp.mpr
                have hm2r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
                rw [Nat.cast_sub hm2]; push_cast
                nlinarith only [sq_nonneg ((m : ℝ) - 2)]
            _ = ∑ j ∈ Finset.range (d / 2 - 1), Real.exp (-((28 : ℝ) / 5)) * (Real.exp (-((28 : ℝ) / 5))) ^ j := by
                refine Finset.sum_bij (fun m _ => m - 2) ?_ ?_ ?_ ?_
                · intro m hm; simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
                · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
                · intro j hj; simp only [Finset.mem_range] at hj
                  exact ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro _ _; rfl
            _ ≤ ∑ j ∈ Finset.range (d / 2), Real.exp (-((28 : ℝ) / 5)) * (Real.exp (-((28 : ℝ) / 5))) ^ j :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
                  (fun _ _ _ => by positivity)
        refine le_trans hshift ?_
        rw [← Finset.mul_sum]
        gcongr
        have hlt1 : Real.exp (-((28 : ℝ) / 5)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
        have hgs := geom_sum_eq hlt1.ne (d / 2)
        have hpos : 0 < 1 - Real.exp (-((28 : ℝ) / 5)) := by linarith
        have hnum : 1 - (Real.exp (-((28 : ℝ) / 5))) ^ (d / 2) ≤ 1 := by
          linarith only [pow_nonneg (Real.exp_pos (-((28 : ℝ) / 5))).le (d / 2)]
        rw [hgs, show ((Real.exp (-((28 : ℝ) / 5))) ^ (d / 2) - 1) / (Real.exp (-((28 : ℝ) / 5)) - 1) =
            (1 - (Real.exp (-((28 : ℝ) / 5))) ^ (d / 2)) / (1 - Real.exp (-((28 : ℝ) / 5))) by
              have hne : 1 - Real.exp (-((28 : ℝ) / 5)) ≠ 0 := hpos.ne'
              have hne2 : Real.exp (-((28 : ℝ) / 5)) - 1 ≠ 0 := by linarith
              field_simp [hne, hne2]; ring]
        rw [div_eq_mul_inv]
        simpa using mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hpos.le)
      have he1 : Real.exp (-((7 : ℝ) / 5)) ≤ ((1 + ((7 : ℝ) / 5) / 4) ^ 4)⁻¹ :=
        exp_neg_le_inv_quartic (by norm_num)
      have he2 : Real.exp (-((28 : ℝ) / 5)) ≤ ((1 + ((28 : ℝ) / 5) / 4) ^ 4)⁻¹ :=
        exp_neg_le_inv_quartic (by norm_num)
      have he3 : (1 - Real.exp (-((28 : ℝ) / 5)))⁻¹ ≤ 1 + ((28 : ℝ) / 5)⁻¹ :=
        inv_one_sub_exp_neg_le (by norm_num)
      have hnum : ((1 + ((7 : ℝ) / 5) / 4) ^ 4)⁻¹ +
          ((1 + ((28 : ℝ) / 5) / 4) ^ 4)⁻¹ * (1 + ((28 : ℝ) / 5)⁻¹) < (4 : ℝ) / 10 := by norm_num
      have hprod : Real.exp (-((28 : ℝ) / 5)) * (1 - Real.exp (-((28 : ℝ) / 5)))⁻¹ ≤
          ((1 + ((28 : ℝ) / 5) / 4) ^ 4)⁻¹ * (1 + ((28 : ℝ) / 5)⁻¹) :=
        mul_le_mul he2 he3 (inv_nonneg.mpr (by linarith [Real.exp_lt_one_iff.mpr (by norm_num : -((28 : ℝ) / 5) < 0)])) (by positivity)
      linarith
    calc ∑ m ∈ Finset.Icc 1 (d / 2), max 0 (-(T m).re) / L₀
        ≤ ∑ m ∈ Finset.Icc 1 (d / 2), (Real.exp (-((7 : ℝ) / 5 * (m : ℝ) ^ 2)) + ((2 : ℝ) ^ n)⁻¹.sqrt) :=
          Finset.sum_le_sum hterm_exp
      _ = (∑ m ∈ Finset.Icc 1 (d / 2), Real.exp (-((7 : ℝ) / 5 * (m : ℝ) ^ 2))) +
          (∑ _m ∈ Finset.Icc 1 (d / 2), ((2 : ℝ) ^ n)⁻¹.sqrt) := Finset.sum_add_distrib
      _ < (4 : ℝ) / 10 + (1 : ℝ) / 100 := add_lt_add hsum_exp hsum_2pow
      _ < 1 / 2 := by norm_num
  · -- ===== CASE A2: 1 ≤ k < (4 / 5) * √n =====
    have hk_lt : (k : ℝ) < (4 : ℝ) / 5 * Real.sqrt (n : ℝ) := lt_of_not_ge hcase
    let u : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
    have hu_ge4 : (4 : ℝ) ≤ u := by
      dsimp [u]
      have h4 : (4 : ℝ) = (64 : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [show (64 : ℝ) = (4 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num
      rw [h4]
      exact Real.rpow_le_rpow (by norm_num) hn_geR (by norm_num)
    have hu_pos : 0 < u := by linarith
    have hu3 : u ^ 3 = (n : ℝ) := by
      dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    have hu2 : u ^ 2 = (n : ℝ) ^ ((2 : ℝ) / 3) := by
      dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    -- Lower bound on A_k ≥ (94 / 100) * k * (k + 1)
    have hδ : ((k + 1 : ℕ) : ℝ) * h ≤ (37 : ℝ) / 100 := by
      have hsqrt_ge : (8 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [show (8 : ℝ) = Real.sqrt 64 by norm_num]; exact Real.sqrt_le_sqrt hn_geR
      have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (37 / 40 : ℝ) * Real.sqrt (n : ℝ) := by
        push_cast; linarith
      have hpi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
      dsimp [h]
      calc ((k + 1 : ℕ) : ℝ) * (Real.pi / (n : ℝ))
          ≤ ((37 / 40 : ℝ) * Real.sqrt (n : ℝ)) * ((315 / 100) / (n : ℝ)) := by gcongr
        _ = (37 / 40 * (315 / 100)) / Real.sqrt (n : ℝ) := by
            have hsne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
            field_simp [hsne]; exact Real.sq_sqrt hn_pos.le
        _ ≤ (37 / 40 * (315 / 100)) / 8 := by gcongr
        _ ≤ (37 : ℝ) / 100 := by norm_num
    have hAk_lb : (94 : ℝ) / 100 * ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) ≤ A_k := by
      have h1 : (97 : ℝ) / 100 * ((k : ℝ) * h) ≤ Real.sin ((k : ℝ) * h) := by
        have hkh_nn : 0 ≤ (k : ℝ) * h := by positivity
        have hs := sin_ge_sub_cube_div_six hkh_nn
        have hle : (k : ℝ) * h ≤ (37 : ℝ) / 100 := by
          have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
          exact le_trans (mul_le_mul_of_nonneg_right hk_le hh_pos.le) hδ
        have hsq : ((k : ℝ) * h) ^ 2 ≤ ((37 : ℝ) / 100) ^ 2 := pow_le_pow_left₀ hkh_nn hle 2
        have hcub : ((k : ℝ) * h) ^ 3 / 6 ≤ (3 : ℝ) / 100 * ((k : ℝ) * h) := by
          calc ((k : ℝ) * h) ^ 3 / 6 = ((k : ℝ) * h) ^ 2 / 6 * ((k : ℝ) * h) := by ring
            _ ≤ ((37 : ℝ) / 100) ^ 2 / 6 * ((k : ℝ) * h) := by gcongr
            _ ≤ (3 : ℝ) / 100 * ((k : ℝ) * h) := by
                exact mul_le_mul_of_nonneg_right (by norm_num) hkh_nn
        linarith only [hs, hcub]
      have h2 : (97 : ℝ) / 100 * (((k + 1 : ℕ) : ℝ) * h) ≤ Real.sin (((k + 1 : ℕ) : ℝ) * h) := by
        have hk1h_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) * h := by positivity
        have hs := sin_ge_sub_cube_div_six hk1h_nn
        have hsq : (((k + 1 : ℕ) : ℝ) * h) ^ 2 ≤ ((37 : ℝ) / 100) ^ 2 := pow_le_pow_left₀ hk1h_nn hδ 2
        have hcub : (((k + 1 : ℕ) : ℝ) * h) ^ 3 / 6 ≤ (3 : ℝ) / 100 * (((k + 1 : ℕ) : ℝ) * h) := by
          calc (((k + 1 : ℕ) : ℝ) * h) ^ 3 / 6 = (((k + 1 : ℕ) : ℝ) * h) ^ 2 / 6 * (((k + 1 : ℕ) : ℝ) * h) := by ring
            _ ≤ ((37 : ℝ) / 100) ^ 2 / 6 * (((k + 1 : ℕ) : ℝ) * h) := by gcongr
            _ ≤ (3 : ℝ) / 100 * (((k + 1 : ℕ) : ℝ) * h) := by
                exact mul_le_mul_of_nonneg_right (by norm_num) hk1h_nn
        linarith only [hs, hcub]
      have hsin_ub : Real.sin h ≤ h := Real.sin_le hh_pos.le
      have h1_nn : 0 ≤ Real.sin ((k : ℝ) * h) := le_trans (by positivity) h1
      dsimp [A_k]
      calc (94 : ℝ) / 100 * ((k : ℝ) * ((k + 1 : ℕ) : ℝ))
          ≤ ((97 : ℝ) / 100) ^ 2 * ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
            exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = ((97 : ℝ) / 100 * ((k : ℝ) * h)) * ((97 : ℝ) / 100 * (((k + 1 : ℕ) : ℝ) * h)) / h ^ 2 := by
            field_simp [hh_pos.ne']
        _ ≤ Real.sin ((k : ℝ) * h) * Real.sin (((k + 1 : ℕ) : ℝ) * h) / (Real.sin h) ^ 2 :=
            div_le_div₀ (by positivity) (mul_le_mul h1 h2 (by positivity) h1_nn)
              (pow_pos hsin_h 2) (pow_le_pow_left₀ hsin_h.le hsin_ub 2)
    -- Split m ∈ Icc 1 (d/2) into:
    --   (i) small phase: S*(2m+1) ≤ (47/100) u^2  ==> term = 0!
    --   (ii) large m > n/6: 4 A_k B_m ≥ 1  ==> term ≤ (2^n)⁻¹.sqrt!
    --   (iii) middle: S*(2m+1) > (47/100) u^2 and m ≤ n/6  ==> geometric decay!
    let S : ℝ := Real.sqrt ((k : ℝ) * ((k + 1 : ℕ) : ℝ))
    have hS_sq : S ^ 2 = (k : ℝ) * ((k + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
    have hS_ge : Real.sqrt 2 ≤ S := by
      apply Real.sqrt_le_sqrt
      have : (2 : ℝ) ≤ (k : ℝ) * ((k + 1 : ℕ) : ℝ) := by
        have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        push_cast; nlinarith only [hk1r]
      exact this
    have hS_pos : 0 < S := lt_of_lt_of_le (Real.sqrt_pos.mpr zero_lt_two) hS_ge
    let E_mid : Finset ℕ := (Finset.Icc 1 (d / 2)).filter
      (fun m => (47 : ℝ) / 100 * u ^ 2 < S * ((2 * m + 1 : ℕ) : ℝ) ∧ m ≤ n / 6)
    have hterm_all : ∀ m ∈ Finset.Icc 1 (d / 2),
        max 0 (-(T m).re) / L₀ ≤
        (if m ∈ E_mid then Real.exp (-((249 : ℝ) / 100 * u * (S * ((2 * m + 1 : ℕ) : ℝ) / u ^ 2) ^ 2)) else 0) +
          ((2 : ℝ) ^ n)⁻¹.sqrt := by
      intro m hm
      have ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
      by_cases hsm : S * ((2 * m + 1 : ℕ) : ℝ) ≤ (47 : ℝ) / 100 * u ^ 2
      · have h0 := (hterm_bound m hm).2 (phase_cos_nonneg_of_small hd hk1 hk2 hm1 hm2 (by rw [← hu2]; exact hsm))
        rw [h0]; positivity
      · have hbig : (47 : ℝ) / 100 * u ^ 2 < S * ((2 * m + 1 : ℕ) : ℝ) := lt_of_not_ge hsm
        by_cases hm6 : m ≤ n / 6
        · have hmem : m ∈ E_mid := Finset.mem_filter.mpr ⟨hm, hbig, hm6⟩
          simp only [hmem, ite_true]
          -- Bound B_m for m ≤ n/6: (m + 1) * h ≤ 58 / 100
          have hm1h : ((m + 1 : ℕ) : ℝ) * h ≤ (58 : ℝ) / 100 := by
            have hpi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
            have hm6R : (m : ℝ) ≤ (n : ℝ) / 6 := by
              have : 6 * m ≤ n := by omega
              have hR : (6 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
              linarith
            dsimp [h]
            calc ((m + 1 : ℕ) : ℝ) * (Real.pi / (n : ℝ))
                ≤ ((n : ℝ) / 6 + 1) * ((315 / 100) / (n : ℝ)) := by push_cast; gcongr
              _ = (315 / 600) + (315 / 100) / (n : ℝ) := by field_simp [hn_pos.ne']; ring
              _ ≤ (315 / 600) + (315 / 100) / 64 := by gcongr
              _ ≤ (58 : ℝ) / 100 := by norm_num
          have hBm_lb : (88 : ℝ) / 100 * (2 / 9 : ℝ) * ((2 * m + 1 : ℕ) : ℝ) ^ 2 * h ^ 2 ≤ B m := by
            have hs1 : (94 : ℝ) / 100 * ((m : ℝ) * h) ≤ Real.sin ((m : ℝ) * h) := by
              have hmh_nn : 0 ≤ (m : ℝ) * h := by positivity
              have hs := sin_ge_sub_cube_div_six hmh_nn
              have hle : (m : ℝ) * h ≤ (58 : ℝ) / 100 := by
                have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
                exact le_trans (mul_le_mul_of_nonneg_right hm_le hh_pos.le) hm1h
              have hsq : ((m : ℝ) * h) ^ 2 ≤ ((58 : ℝ) / 100) ^ 2 := pow_le_pow_left₀ hmh_nn hle 2
              have hcub : ((m : ℝ) * h) ^ 3 / 6 ≤ (6 : ℝ) / 100 * ((m : ℝ) * h) := by
                calc ((m : ℝ) * h) ^ 3 / 6 = ((m : ℝ) * h) ^ 2 / 6 * ((m : ℝ) * h) := by ring
                  _ ≤ ((58 : ℝ) / 100) ^ 2 / 6 * ((m : ℝ) * h) := by gcongr
                  _ ≤ (6 : ℝ) / 100 * ((m : ℝ) * h) := mul_le_mul_of_nonneg_right (by norm_num) hmh_nn
              linarith only [hs, hcub]
            have hs2 : (94 : ℝ) / 100 * (((m + 1 : ℕ) : ℝ) * h) ≤ Real.sin (((m + 1 : ℕ) : ℝ) * h) := by
              have hm1h_nn : 0 ≤ ((m + 1 : ℕ) : ℝ) * h := by positivity
              have hs := sin_ge_sub_cube_div_six hm1h_nn
              have hsq : (((m + 1 : ℕ) : ℝ) * h) ^ 2 ≤ ((58 : ℝ) / 100) ^ 2 := pow_le_pow_left₀ hm1h_nn hm1h 2
              have hcub : (((m + 1 : ℕ) : ℝ) * h) ^ 3 / 6 ≤ (6 : ℝ) / 100 * (((m + 1 : ℕ) : ℝ) * h) := by
                calc (((m + 1 : ℕ) : ℝ) * h) ^ 3 / 6 = (((m + 1 : ℕ) : ℝ) * h) ^ 2 / 6 * (((m + 1 : ℕ) : ℝ) * h) := by ring
                  _ ≤ ((58 : ℝ) / 100) ^ 2 / 6 * (((m + 1 : ℕ) : ℝ) * h) := by gcongr
                  _ ≤ (6 : ℝ) / 100 * (((m + 1 : ℕ) : ℝ) * h) := mul_le_mul_of_nonneg_right (by norm_num) hm1h_nn
              linarith only [hs, hcub]
            have hmm : (2 / 9 : ℝ) * ((2 * m + 1 : ℕ) : ℝ) ^ 2 ≤ (m : ℝ) * ((m + 1 : ℕ) : ℝ) := by
              have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
              push_cast; nlinarith only [hm1r]
            have hs1_nn : 0 ≤ Real.sin ((m : ℝ) * h) := le_trans (by positivity) hs1
            dsimp [B]
            calc (88 : ℝ) / 100 * (2 / 9 : ℝ) * ((2 * m + 1 : ℕ) : ℝ) ^ 2 * h ^ 2
                ≤ ((94 : ℝ) / 100) ^ 2 * ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) * h ^ 2 := by
                  have h88 : (88 : ℝ) / 100 ≤ ((94 : ℝ) / 100) ^ 2 := by norm_num
                  have hmh : (0 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) ^ 2 * h ^ 2 := by positivity
                  calc (88 : ℝ) / 100 * (2 / 9 : ℝ) * ((2 * m + 1 : ℕ) : ℝ) ^ 2 * h ^ 2
                      ≤ ((94 : ℝ) / 100) ^ 2 * ((2 / 9 : ℝ) * ((2 * m + 1 : ℕ) : ℝ) ^ 2) * h ^ 2 := by
                        nlinarith only [h88, hmh]
                    _ ≤ ((94 : ℝ) / 100) ^ 2 * ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) * h ^ 2 := by gcongr
              _ = ((94 : ℝ) / 100 * ((m : ℝ) * h)) * ((94 : ℝ) / 100 * (((m + 1 : ℕ) : ℝ) * h)) := by ring
              _ ≤ Real.sin ((m : ℝ) * h) * Real.sin (((m + 1 : ℕ) : ℝ) * h) :=
                  mul_le_mul hs1 hs2 (by positivity) hs1_nn
          have hexp_ge : (249 : ℝ) / 100 * u * (S * ((2 * m + 1 : ℕ) : ℝ) / u ^ 2) ^ 2 ≤
              (n : ℝ) / 2 * Real.log 2 * (4 * A_k * B m) := by
            have hconst : (249 : ℝ) / 100 ≤
                (1 / 2) * Real.log 2 * (4 * (94 / 100) * (88 / 100) * (2 / 9) * Real.pi ^ 2) := by
              have hlog := log_two_gt_693
              have hpi : 314 / 100 < Real.pi := by linarith [Real.pi_gt_d2]
              have hpi2 : (314 / 100 : ℝ) ^ 2 ≤ Real.pi ^ 2 := pow_le_pow_left₀ (by norm_num) hpi.le 2
              calc (249 : ℝ) / 100
                  ≤ (1 / 2) * (693 / 1000) * (4 * (94 / 100) * (88 / 100) * (2 / 9) * (314 / 100) ^ 2) := by norm_num
                _ ≤ (1 / 2) * Real.log 2 * (4 * (94 / 100) * (88 / 100) * (2 / 9) * Real.pi ^ 2) := by gcongr
            have hrew : u * (S * ((2 * m + 1 : ℕ) : ℝ) / u ^ 2) ^ 2 =
                (n : ℝ) * (S ^ 2 * ((2 * m + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ) ^ 2) := by
              rw [div_pow, mul_pow]
              have hu_ne : u ≠ 0 := hu_pos.ne'
              have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
              rw [← hu3]; field_simp [hu_ne]
            calc (249 : ℝ) / 100 * u * (S * ((2 * m + 1 : ℕ) : ℝ) / u ^ 2) ^ 2
                = (249 : ℝ) / 100 * (u * (S * ((2 * m + 1 : ℕ) : ℝ) / u ^ 2) ^ 2) := by ring
              _ ≤ ((1 / 2) * Real.log 2 * (4 * (94 / 100) * (88 / 100) * (2 / 9) * Real.pi ^ 2)) *
                  ((n : ℝ) * (S ^ 2 * ((2 * m + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ) ^ 2)) := by
                  rw [hrew]; gcongr
              _ = (n : ℝ) / 2 * Real.log 2 *
                  (4 * ((94 : ℝ) / 100 * ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) *
                    ((88 : ℝ) / 100 * (2 / 9 : ℝ) * ((2 * m + 1 : ℕ) : ℝ) ^ 2 * h ^ 2)) := by
                  rw [hS_sq]; dsimp [h]; rw [div_pow]; ring
              _ ≤ (n : ℝ) / 2 * Real.log 2 * (4 * A_k * B m) := by
                  have hlog_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_gt_693
                  gcongr
          calc max 0 (-(T m).re) / L₀
              ≤ ((1 + 4 * A_k * B m) ^ n)⁻¹.sqrt := (hterm_bound m hm).1
            _ ≤ Real.exp (-((n : ℝ) / 2 * Real.log 2 * (4 * A_k * B m))) + ((2 : ℝ) ^ n)⁻¹.sqrt :=
                hratio_split _ (mul_nonneg (mul_nonneg (by norm_num) hAk_nn) (hBm_nn m hm))
            _ ≤ Real.exp (-((249 : ℝ) / 100 * u * (S * ((2 * m + 1 : ℕ) : ℝ) / u ^ 2) ^ 2)) +
                ((2 : ℝ) ^ n)⁻¹.sqrt := by gcongr
        · -- m > n / 6: 4 * A_k * B m ≥ 1 directly!
          have hnot : m ∉ E_mid := by simp [E_mid, hm6]
          rw [if_neg hnot, zero_add]
          have hmh_gt : Real.pi / 6 ≤ (m : ℝ) * h := by
            have h6m : (n : ℝ) ≤ 6 * (m : ℝ) := by exact_mod_cast (by omega : n ≤ 6 * m)
            dsimp [h]; rw [mul_div_assoc', div_le_div_iff₀ (by norm_num) hn_pos]
            nlinarith only [h6m, Real.pi_pos]
          have hmh_le : (m : ℝ) * h ≤ Real.pi / 2 := by
            have h2m : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * m ≤ n)
            dsimp [h]; rw [mul_div_assoc', div_le_div_iff₀ hn_pos zero_lt_two]
            nlinarith only [h2m, Real.pi_pos]
          have hs1 : (1 : ℝ) / 2 ≤ Real.sin ((m : ℝ) * h) := by
            rw [← Real.sin_pi_div_six]
            exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [Real.pi_pos]) hmh_le hmh_gt
          have hs2 : (1 : ℝ) / 2 ≤ Real.sin (((m + 1 : ℕ) : ℝ) * h) := by
            by_cases hle2 : ((m + 1 : ℕ) : ℝ) * h ≤ Real.pi / 2
            · rw [← Real.sin_pi_div_six]
              have hge : Real.pi / 6 ≤ ((m + 1 : ℕ) : ℝ) * h := by
                push_cast; linarith only [hmh_gt, hh_pos]
              exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [Real.pi_pos]) hle2 hge
            · rw [← Real.sin_pi_sub, ← Real.sin_pi_div_six]
              have hgt2 : Real.pi / 2 < ((m + 1 : ℕ) : ℝ) * h := lt_of_not_ge hle2
              have hle56 : ((m + 1 : ℕ) : ℝ) * h ≤ 5 * Real.pi / 6 := by
                have h6 : 6 * (m + 1 : ℕ) ≤ 5 * n := by omega
                have h6R : 6 * ((m + 1 : ℕ) : ℝ) ≤ 5 * (n : ℝ) := by exact_mod_cast h6
                dsimp [h]; rw [mul_div_assoc', div_le_div_iff₀ hn_pos (by norm_num)]
                nlinarith only [h6R, Real.pi_pos]
              exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [Real.pi_pos])
                (by linarith only [hgt2]) (by linarith only [hle56])
          have hBm_ge : (1 : ℝ) / 4 ≤ B m := by
            dsimp [B]; calc (1 : ℝ) / 4 = (1 / 2) * (1 / 2) := by norm_num
              _ ≤ Real.sin ((m : ℝ) * h) * Real.sin (((m + 1 : ℕ) : ℝ) * h) :=
                  mul_le_mul hs1 hs2 (by norm_num) (le_trans (by norm_num) hs1)
          have hAk_ge1 : (1 : ℝ) ≤ A_k := by
            have hk2R : (2 : ℝ) ≤ (k : ℝ) * ((k + 1 : ℕ) : ℝ) := by
              have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
              push_cast; nlinarith only [hk1r]
            linarith only [hAk_lb, hk2R]
          have h4AB_ge : (1 : ℝ) ≤ 4 * A_k * B m := by nlinarith only [hAk_ge1, hBm_ge]
          have hle := Real.sqrt_le_sqrt ((inv_le_inv₀ (by positivity) (by positivity)).mpr
            (pow_le_pow_left₀ zero_le_two (by linarith only [h4AB_ge] : (2 : ℝ) ≤ 1 + 4 * A_k * B m) n))
          exact le_trans (hterm_bound m hm).1 hle
    -- Bound the geometric middle sum ∑_{m ∈ E_mid} exp(-2.49 * u * t_m^2) < 0.30 via lemmaA_case2_geom_sum!
    have hsum_mid : ∑ m ∈ Finset.Icc 1 (d / 2),
        (if m ∈ E_mid then Real.exp (-((249 : ℝ) / 100 * u * (S * ((2 * m + 1 : ℕ) : ℝ) / u ^ 2) ^ 2)) else 0) <
        (30 : ℝ) / 100 := by
      rw [← Finset.sum_filter]
      have hfilt_eq : (Finset.Icc 1 (d / 2)).filter (fun m => m ∈ E_mid) = E_mid := by
        ext m; simp only [Finset.mem_filter, and_iff_right_iff_imp]
        intro hm; exact (Finset.mem_filter.mp hm).1
      rw [hfilt_eq]
      exact lemmaA_case2_geom_sum (n := n) hu_ge4 hS_ge E_mid
        (fun m hm => by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2; omega)
        (fun m hm => (Finset.mem_filter.mp hm).2.1)
    calc ∑ m ∈ Finset.Icc 1 (d / 2), max 0 (-(T m).re) / L₀
        ≤ ∑ m ∈ Finset.Icc 1 (d / 2),
            ((if m ∈ E_mid then Real.exp (-((249 : ℝ) / 100 * u * (S * ((2 * m + 1 : ℕ) : ℝ) / u ^ 2) ^ 2)) else 0) +
              ((2 : ℝ) ^ n)⁻¹.sqrt) := Finset.sum_le_sum hterm_all
      _ = (∑ m ∈ Finset.Icc 1 (d / 2),
            if m ∈ E_mid then Real.exp (-((249 : ℝ) / 100 * u * (S * ((2 * m + 1 : ℕ) : ℝ) / u ^ 2) ^ 2)) else 0) +
          (∑ _m ∈ Finset.Icc 1 (d / 2), ((2 : ℝ) ^ n)⁻¹.sqrt) := Finset.sum_add_distrib
      _ < (30 : ℝ) / 100 + (1 : ℝ) / 100 := add_lt_add hsum_mid hsum_2pow
      _ < 1 / 2 := by norm_num

end StellatedTower.Ehrhart
