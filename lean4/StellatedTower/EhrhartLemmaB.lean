import StellatedTower.EhrhartDefs
import StellatedTower.EhrhartGeometry
import StellatedTower.EhrhartPoisson
import StellatedTower.EhrhartCentered
import StellatedTower.EhrhartLemmaA
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# StellatedTower.EhrhartLemmaB — Exponentially Small `Q_d` Bound & Full Asymptotic Theorem (`d ≥ 63`)

This module proves:
1. **Unified Poisson bound for ALL `j : ℕ`** (`j = 0` included!):
   `|altHalfSum j α| ≤ 2 * j! * (1 + R / 4) / R^(j + 1)`.
2. **Trigonometric lower bound `g_n(k) ≥ 97 / 100` and `R_k ≤ (7 / 10) * n`** for ALL `n ≥ 64`
   and ALL `1 ≤ k ≤ d / 2` (via tangent-line convexity of `cot` on `(0, π / 2]`).
3. **Elementary `elemSymSq` bound** (zero complex contours — pure monotonicity of `log(1 + R^2 u^2)`):
   `elemSymSq d m ≤ (n / (2x))^(2m) * exp(n * C(x))` for ALL `x > 0`.
4. **3-piece convex exponent bound** (`x₁ = 1/2` on `[0, 1/4]`, `x₂ = 2` on `[1/4, 3/4]`,
   `x₃ = 16` on `[3/4, 1]`): `f(x, μ) ≤ -11 / 50 = -0.22` for ALL `μ ∈ [0, 1]`.
5. **Lemma B (`lemmaB_upper_bound`, ALL `d ≥ 63`, ALL `1 ≤ k ≤ d / 2`, including `r_k = 1` by continuity):**
   `|r_k^{n/2} * (hStar_Q d).eval z_k / (1 + r_k^n)^n| < (1 / 2) * L_T(d, k)`.
6. **Main Asymptotic Theorem (`main_asymptotic_all_d_ge_63`):**
   Combines Lemma A + Lemma B + `real_rooted_and_gamma_pos_of_palindromic_IVT` to prove
   distinct strictly negative real roots and strict `γ`-positivity for ALL `d ≥ 63`:
   - the entire semi-infinite pencil `hStar_pencil d lam` for ALL `lam ≥ 1`,
   - the stellated simplex `hStar_Sigma d`,
   - the reduced ray polynomial `hStar_RayReduced d`.
-/

namespace StellatedTower.Ehrhart

open Real Filter Topology
open scoped BigOperators Nat

/-! ## 1. Elementary Bounds (`cubic_le_exp`, `arctan` Bounds, Unified `altHalfSum`, Stirling) -/

/-- `1 + x + x^2 / 2 + x^3 / 6 ≤ exp x` for all `x ≥ 0`. -/
private lemma cubic_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have hquad : ∀ t : ℝ, 0 ≤ t → 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
    intro t ht
    let g : ℝ → ℝ := fun u => Real.exp u - (1 + u + u ^ 2 / 2)
    have hgd : ∀ u : ℝ, HasDerivAt g (Real.exp u - (1 + u)) u := fun u => by
      have h1 := Real.hasDerivAt_exp u
      have h2 : HasDerivAt (fun v : ℝ => 1 + v + v ^ 2 / 2) (1 + u) u := by
        have := ((hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)).fun_add ((hasDerivAt_pow 2 u).div_const 2)
        convert this using 1; ring
      exact h1.fun_sub h2
    have hmono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ => (hgd u).continuousAt.continuousWithinAt)
        (fun u _ => (hgd u).differentiableAt.differentiableWithinAt) ?_
      intro u _
      rw [(hgd u).deriv]; linarith [Real.add_one_le_exp u]
    have h := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    dsimp [g] at h; rw [Real.exp_zero] at h; linarith
  let f : ℝ → ℝ := fun u => Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6)
  have hfd : ∀ u : ℝ, HasDerivAt f (Real.exp u - (1 + u + u ^ 2 / 2)) u := fun u => by
    have h1 := Real.hasDerivAt_exp u
    have h2 : HasDerivAt (fun v : ℝ => 1 + v + v ^ 2 / 2 + v ^ 3 / 6) (1 + u + u ^ 2 / 2) u := by
      have := (((hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)).fun_add
        ((hasDerivAt_pow 2 u).div_const 2)).fun_add ((hasDerivAt_pow 3 u).div_const 6)
      convert this using 1; ring
    exact h1.fun_sub h2
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ => (hfd u).continuousAt.continuousWithinAt)
      (fun u _ => (hfd u).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    rw [(hfd u).deriv]
    have hu0 : 0 ≤ u := le_of_lt (by simpa using hu)
    linarith [hquad u hu0]
  have h := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  dsimp [f] at h; rw [Real.exp_zero] at h; linarith

/-- `1 - x + x^2 / 2 - x^3 / 6 ≤ exp (-x)` for all `x ≥ 0`. -/
private lemma neg_cubic_le_exp_neg {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by
  have hquad : ∀ t : ℝ, 0 ≤ t → 0 ≤ 1 - t + t ^ 2 / 2 - Real.exp (-t) := by
    intro t ht
    let g : ℝ → ℝ := fun u => 1 - u + u ^ 2 / 2 - Real.exp (-u)
    have hgd : ∀ u : ℝ, HasDerivAt g (Real.exp (-u) - (1 - u)) u := fun u => by
      have h1 : HasDerivAt (fun v : ℝ => 1 - v + v ^ 2 / 2) (-1 + u) u := by
        have := ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).fun_add ((hasDerivAt_pow 2 u).div_const 2)
        convert this using 1; ring
      have h2 : HasDerivAt (fun v : ℝ => Real.exp (-v)) (-Real.exp (-u)) u := by
        have := ((hasDerivAt_id' u).fun_neg).exp
        convert this using 1; ring
      have hs := h1.fun_sub h2
      convert hs using 1; ring
    have hmono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ => (hgd u).continuousAt.continuousWithinAt)
        (fun u _ => (hgd u).differentiableAt.differentiableWithinAt) ?_
      intro u _
      rw [(hgd u).deriv]; linarith [Real.add_one_le_exp (-u)]
    have h := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    dsimp [g] at h; rw [neg_zero, Real.exp_zero] at h; linarith
  let f : ℝ → ℝ := fun u => Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6)
  have hfd : ∀ u : ℝ, HasDerivAt f (1 - u + u ^ 2 / 2 - Real.exp (-u)) u := fun u => by
    have h1 : HasDerivAt (fun v : ℝ => Real.exp (-v)) (-Real.exp (-u)) u := by
      have := ((hasDerivAt_id' u).fun_neg).exp
      convert this using 1; ring
    have h2 : HasDerivAt (fun v : ℝ => 1 - v + v ^ 2 / 2 - v ^ 3 / 6) (-1 + u - u ^ 2 / 2) u := by
      have := (((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).fun_add
        ((hasDerivAt_pow 2 u).div_const 2)).fun_sub ((hasDerivAt_pow 3 u).div_const 6)
      convert this using 1; ring
    have hs := h1.fun_sub h2
    convert hs using 1; ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ => (hfd u).continuousAt.continuousWithinAt)
      (fun u _ => (hfd u).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    rw [(hfd u).deriv]
    exact hquad u (le_of_lt (by simpa using hu))
  have h := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  dsimp [f] at h; rw [neg_zero, Real.exp_zero] at h; linarith

/-- Elementary Taylor sandwich for `arctan t` (`t ≥ 0`):
`t - t^3 / 3 ≤ arctan t ≤ t - t^3 / 3 + t^5 / 5`. -/
private lemma arctan_bounds {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 3 ≤ Real.arctan t ∧ Real.arctan t ≤ t - t ^ 3 / 3 + t ^ 5 / 5 := by
  constructor
  · let g : ℝ → ℝ := fun u => Real.arctan u - (u - u ^ 3 / 3)
    have hgd : ∀ u : ℝ, HasDerivAt g ((1 + u ^ 2)⁻¹ - (1 - u ^ 2)) u := fun u => by
      have h1 : HasDerivAt Real.arctan (1 + u ^ 2)⁻¹ u := by
        simpa [one_div] using Real.hasDerivAt_arctan u
      have h2 : HasDerivAt (fun v : ℝ => v - v ^ 3 / 3) (1 - u ^ 2) u := by
        have := (hasDerivAt_id' u).fun_sub ((hasDerivAt_pow 3 u).div_const 3)
        convert this using 1; ring
      exact h1.fun_sub h2
    have hmono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ => (hgd u).continuousAt.continuousWithinAt)
        (fun u _ => (hgd u).differentiableAt.differentiableWithinAt) ?_
      intro u _
      rw [(hgd u).deriv]
      have hpos : 0 < 1 + u ^ 2 := by positivity
      rw [sub_nonneg, ← one_div, le_div_iff₀ hpos]
      nlinarith only [sq_nonneg (u ^ 2)]
    have h := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    dsimp [g] at h; rw [Real.arctan_zero] at h; linarith
  · let g : ℝ → ℝ := fun u => (u - u ^ 3 / 3 + u ^ 5 / 5) - Real.arctan u
    have hgd : ∀ u : ℝ, HasDerivAt g ((1 - u ^ 2 + u ^ 4) - (1 + u ^ 2)⁻¹) u := fun u => by
      have h1 : HasDerivAt (fun v : ℝ => v - v ^ 3 / 3 + v ^ 5 / 5) (1 - u ^ 2 + u ^ 4) u := by
        have := ((hasDerivAt_id' u).fun_sub ((hasDerivAt_pow 3 u).div_const 3)).fun_add
          ((hasDerivAt_pow 5 u).div_const 5)
        convert this using 1; ring
      have h2 : HasDerivAt Real.arctan (1 + u ^ 2)⁻¹ u := by
        simpa [one_div] using Real.hasDerivAt_arctan u
      exact h1.fun_sub h2
    have hmono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ => (hgd u).continuousAt.continuousWithinAt)
        (fun u _ => (hgd u).differentiableAt.differentiableWithinAt) ?_
      intro u _
      rw [(hgd u).deriv]
      have hpos : 0 < 1 + u ^ 2 := by positivity
      rw [sub_nonneg, inv_le_iff_one_le_mul₀ hpos]
      nlinarith [sq_nonneg (u ^ 3)]
    have h := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    dsimp [g] at h; rw [Real.arctan_zero] at h; linarith

/-- Unified Poisson bound valid for ALL `j : ℕ` (including `j = 0`!). -/
theorem altHalfSum_bound_all (j : ℕ) {α : ℝ} (hα : 0 < α) :
    let R : ℝ := Real.sqrt (Real.pi ^ 2 + α ^ 2)
    |altHalfSum j α| ≤ 2 * (Nat.factorial j : ℝ) * (1 + R / 4) / R ^ (j + 1) := by
  intro R
  cases j with
  | zero =>
    have h0 := altHalfSum_zero_bound hα
    have hRpos : 0 < R := Real.sqrt_pos.mpr (by positivity)
    simp only [Nat.factorial_zero, Nat.cast_one, mul_one, zero_add, pow_one]
    have hrew : 2 * (1 + R / 4) / R = 2 / R + 1 / 2 := by field_simp [hRpos.ne']; ring
    rw [hrew]
    linarith [div_pos zero_lt_two hRpos]
  | succ j' =>
    exact altHalfSum_poisson_bound (Nat.succ_pos j') hα

/-- Stirling upper bound for `(p - 1)!` (`p ≥ 1`): `((p - 1)!)^2 ≤ e^2 * (p / e)^(2p)`. -/
private lemma sq_factorial_pred_le_stirling {p : ℕ} (hp : 1 ≤ p) :
    ((Nat.factorial (p - 1) : ℝ) ^ 2) ≤ (Real.exp 1) ^ 2 * ((p : ℝ) / Real.exp 1) ^ (2 * p) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hst : Stirling.stirlingSeq p ≤ Stirling.stirlingSeq 1 := by
    have h := Stirling.stirlingSeq'_antitone (show 0 ≤ p - 1 by omega)
    simpa [Function.comp_apply, show p - 1 + 1 = p by omega] using h
  rw [Stirling.stirlingSeq_one] at hst
  unfold Stirling.stirlingSeq at hst
  have hden_pos : 0 < Real.sqrt (2 * (p : ℝ)) * ((p : ℝ) / Real.exp 1) ^ p := by positivity
  rw [div_le_iff₀ hden_pos] at hst
  have hfac_p : (Nat.factorial p : ℝ) = (p : ℝ) * (Nat.factorial (p - 1) : ℝ) := by
    have hsub : p = (p - 1) + 1 := by omega
    conv_lhs => rw [hsub, Nat.factorial_succ]
    push_cast
    have hpcast : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by exact_mod_cast (by omega : p - 1 + 1 = p)
    rw [hpcast]
  have hsqrt_mul : (Real.exp 1 / Real.sqrt 2) * (Real.sqrt (2 * (p : ℝ)) * ((p : ℝ) / Real.exp 1) ^ p) =
      Real.exp 1 * Real.sqrt (p : ℝ) * ((p : ℝ) / Real.exp 1) ^ p := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hs2]
  rw [hfac_p, hsqrt_mul] at hst
  have h1 : (Nat.factorial (p - 1) : ℝ) ≤ Real.exp 1 * ((p : ℝ) / Real.exp 1) ^ p := by
    have hsq_le : Real.sqrt (p : ℝ) ≤ (p : ℝ) := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      rw [Real.sqrt_le_left hp_pos.le]; nlinarith
    have hle : (p : ℝ) * (Nat.factorial (p - 1) : ℝ) ≤ (p : ℝ) * (Real.exp 1 * ((p : ℝ) / Real.exp 1) ^ p) := by
      calc (p : ℝ) * (Nat.factorial (p - 1) : ℝ)
          ≤ Real.exp 1 * Real.sqrt (p : ℝ) * ((p : ℝ) / Real.exp 1) ^ p := hst
        _ ≤ Real.exp 1 * (p : ℝ) * ((p : ℝ) / Real.exp 1) ^ p := by gcongr
        _ = (p : ℝ) * (Real.exp 1 * ((p : ℝ) / Real.exp 1) ^ p) := by ring
    exact le_of_mul_le_mul_left hle hp_pos
  have hsq := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, ← pow_mul, mul_comm p 2] at hsq
  exact hsq

/-! ## 2. Trigonometric Bounds `R_k ≤ (7/10) n` and `g_n(k) ≥ 97/100` (`n ≥ 64`) -/

/-- For all `d ≥ 63` and `1 ≤ k ≤ d / 2`, `1 / 2 ≤ trigRatio d k`. -/
private lemma half_le_trigRatio {d k : ℕ} (hd : 63 ≤ d) (hk1 : 1 ≤ k) (hk2 : k ≤ d / 2) :
    (1 : ℝ) / 2 ≤ trigRatio d k := by
  have hmono : trigRatio d 1 ≤ trigRatio d k := by
    rcases eq_or_lt_of_le hk1 with rfl | hlt
    · exact le_rfl
    · exact (trigRatio_strictMono hlt hk2).le
  refine le_trans ?_ hmono
  unfold trigRatio
  let n : ℕ := d + 1
  let h : ℝ := Real.pi / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hh_lt : h < Real.pi / 2 := by
    dsimp [h]; rw [div_lt_div_iff₀ hn_pos zero_lt_two]
    have : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
    nlinarith [Real.pi_pos]
  have hsin_h : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi hh_pos (by linarith [Real.pi_pos])
  have hcos_h : 0 < Real.cos h := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hh_lt⟩
  have hcos_le1 : Real.cos h ≤ 1 := Real.cos_le_one h
  have hrew1 : ((1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ) = h := by dsimp [h, n]; push_cast; ring
  have hrew2 : (((1 + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ)) = 2 * h := by dsimp [h, n]; push_cast; ring
  rw [hrew1, hrew2, Real.sin_two_mul]
  rw [show Real.sin h / (2 * Real.sin h * Real.cos h) = (2 * Real.cos h)⁻¹ by
    field_simp [hsin_h.ne', hcos_h.ne']]
  rw [one_div]
  exact (inv_le_inv₀ zero_lt_two (by positivity)).mpr (by linarith)

/-- Upper bound `R_k = √(π² + (-n log r_k)²) ≤ (7 / 10) * n` for ALL `d ≥ 63, 1 ≤ k ≤ d / 2`. -/
private lemma Rk_le_seven_tenths_n {d k : ℕ} (hd : 63 ≤ d) (hk1 : 1 ≤ k) (hk2 : k ≤ d / 2) :
    let n : ℕ := d + 1
    let α : ℝ := -(n : ℝ) * Real.log (trigRatio d k)
    Real.sqrt (Real.pi ^ 2 + α ^ 2) ≤ (7 : ℝ) / 10 * (n : ℝ) := by
  intro n α
  have hn_ge : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 64 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have ⟨hr_pos, hr_le1⟩ := trigRatio_bounds hk1 hk2
  have hr_ge : (1 : ℝ) / 2 ≤ trigRatio d k := half_le_trigRatio hd hk1 hk2
  have hα_nn : 0 ≤ α := by
    dsimp [α]
    have hlog_le : Real.log (trigRatio d k) ≤ 0 := Real.log_nonpos hr_pos.le hr_le1
    nlinarith
  have hα_le : α ≤ (n : ℝ) * Real.log 2 := by
    dsimp [α]
    have hlog := Real.log_le_log (by norm_num) hr_ge
    rw [one_div, Real.log_inv] at hlog
    nlinarith
  have hlog2 := log_two_lt_694
  have hpi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
  rw [Real.sqrt_le_left (by positivity)]
  have hα2 : α ^ 2 ≤ ((n : ℝ) * (694 / 1000)) ^ 2 :=
    pow_le_pow_left₀ hα_nn (le_trans hα_le (by gcongr)) 2
  have hpi2 : Real.pi ^ 2 ≤ (315 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ Real.pi_pos.le hpi.le 2
  have hconst : (315 / 100 : ℝ) ^ 2 / 64 ^ 2 + (694 / 1000 : ℝ) ^ 2 ≤ ((7 : ℝ) / 10) ^ 2 := by norm_num
  have hpi_n : (315 / 100 : ℝ) ^ 2 ≤ ((315 / 100 : ℝ) ^ 2 / 64 ^ 2) * (n : ℝ) ^ 2 := by
    have hn2 : (64 : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hn_ge 2
    nlinarith
  calc Real.pi ^ 2 + α ^ 2
      ≤ (315 / 100 : ℝ) ^ 2 + ((n : ℝ) * (694 / 1000)) ^ 2 := add_le_add hpi2 hα2
    _ ≤ ((315 / 100 : ℝ) ^ 2 / 64 ^ 2) * (n : ℝ) ^ 2 + (694 / 1000 : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
        rw [mul_pow]; linarith
    _ = ((315 / 100 : ℝ) ^ 2 / 64 ^ 2 + (694 / 1000 : ℝ) ^ 2) * (n : ℝ) ^ 2 := by ring
    _ ≤ ((7 : ℝ) / 10) ^ 2 * (n : ℝ) ^ 2 := by gcongr
    _ = ((7 : ℝ) / 10 * (n : ℝ)) ^ 2 := by rw [mul_pow]

/-- Midpoint tangent-line inequality for `log(sin(c + δ) / sin(c - δ))`:
If `0 < c - δ`, `c + δ ≤ π / 2`, and `0 ≤ δ`, then `2 * δ * (cos c / sin c) ≤ log(sin(c + δ)) - log(sin(c - δ))`. -/
private lemma log_sin_ratio_ge_cot {c δ : ℝ} (hδ : 0 ≤ δ) (hlow : 0 < c - δ) (hhi : c + δ ≤ Real.pi / 2) :
    2 * δ * (Real.cos c / Real.sin c) ≤ Real.log (Real.sin (c + δ)) - Real.log (Real.sin (c - δ)) := by
  -- Define F(t) = log(sin(c + t)) - log(sin(c - t)) - 2 * t * cot c on [0, δ]
  -- F'(t) = cot(c + t) + cot(c - t) - 2 cot c = 2 sin(2c) sin^2(t) / (sin c * sin(c+t) * sin(c-t)) ... wait:
  -- EVEN SIMPLER: check algebraic identity:
  --   cot(c + t) + cot(c - t) - 2 cot c
  --   = (cos(c+t)sin(c-t) + sin(c+t)cos(c-t))/(sin(c+t)sin(c-t)) - 2 cos c / sin c
  --   = sin(2c)/(sin(c+t)sin(c-t)) - 2 cos c / sin c
  --   = 2 cos c * (sin^2 c - sin(c+t)sin(c-t)) / (sin c * sin(c+t) * sin(c-t))
  --   = 2 cos c * sin^2(t) / (sin c * sin(c+t) * sin(c-t)) ≥ 0!!
  -- WHOA!! ZERO SECOND DERIVATIVE NEEDED — PURE 3-LINE TRIG IDENTITY!!
  let F : ℝ → ℝ := fun t => Real.log (Real.sin (c + t)) - Real.log (Real.sin (c - t)) -
      2 * t * (Real.cos c / Real.sin c)
  have hsin_pos : ∀ u : ℝ, 0 < u → u ≤ Real.pi / 2 → 0 < Real.sin u := fun u hu1 hu2 =>
    Real.sin_pos_of_pos_of_lt_pi hu1 (by linarith [Real.pi_pos])
  have hc_pos : 0 < c := by linarith
  have hc_le : c ≤ Real.pi / 2 := by linarith
  have hsin_c : 0 < Real.sin c := hsin_pos c hc_pos hc_le
  have hcos_c : 0 ≤ Real.cos c := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hc_le⟩
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) δ,
      HasDerivAt F (Real.cos (c + t) / Real.sin (c + t) + Real.cos (c - t) / Real.sin (c - t) -
        2 * (Real.cos c / Real.sin c)) t := by
    intro t ht
    have hsp : 0 < Real.sin (c + t) := hsin_pos (c + t) (by linarith [ht.1]) (by linarith [ht.2])
    have hsm : 0 < Real.sin (c - t) := hsin_pos (c - t) (by linarith [ht.2]) (by linarith [ht.1])
    have hd1 : HasDerivAt (fun x => Real.log (Real.sin (c + x))) (Real.cos (c + t) / Real.sin (c + t)) t := by
      have ha : HasDerivAt (fun x => c + x) 1 t := by simpa using (hasDerivAt_id' t).const_add c
      have hs : HasDerivAt (fun x => Real.sin (c + x)) (Real.cos (c + t) * 1) t :=
        (Real.hasDerivAt_sin (c + t)).comp t ha
      simpa using hs.log hsp.ne'
    have hd2 : HasDerivAt (fun x => Real.log (Real.sin (c - x))) (-(Real.cos (c - t) / Real.sin (c - t))) t := by
      have ha : HasDerivAt (fun x => c - x) (-1) t := by simpa using (hasDerivAt_id' t).const_sub c
      have hs : HasDerivAt (fun x => Real.sin (c - x)) (Real.cos (c - t) * (-1)) t :=
        (Real.hasDerivAt_sin (c - t)).comp t ha
      have hl := hs.log hsm.ne'
      convert hl using 1; ring
    have hd3 : HasDerivAt (fun x => 2 * x * (Real.cos c / Real.sin c)) (2 * (Real.cos c / Real.sin c)) t := by
      have := ((hasDerivAt_id' t).const_mul 2).mul_const (Real.cos c / Real.sin c)
      convert this using 1; ring
    have htot := (hd1.fun_sub hd2).fun_sub hd3
    convert htot using 1; ring
  have hmono : MonotoneOn F (Set.Icc 0 δ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 δ)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    · intro t ht
      have htI := interior_subset ht
      rw [(hderiv t htI).deriv]
      have hsp : 0 < Real.sin (c + t) := hsin_pos (c + t) (by linarith [htI.1]) (by linarith [htI.2])
      have hsm : 0 < Real.sin (c - t) := hsin_pos (c - t) (by linarith [htI.2]) (by linarith [htI.1])
      -- Exact identity: cot(c+t) + cot(c-t) - 2 cot c = 2 cos c * sin^2 t / (sin c * sin(c+t) * sin(c-t)) ≥ 0!
      have hid : Real.cos (c + t) / Real.sin (c + t) + Real.cos (c - t) / Real.sin (c - t) -
          2 * (Real.cos c / Real.sin c) =
          2 * Real.cos c * Real.sin t ^ 2 / (Real.sin c * Real.sin (c + t) * Real.sin (c - t)) := by
        field_simp [hsp.ne', hsm.ne', hsin_c.ne']
        have h1 := Real.sin_add c t
        have h2 := Real.sin_sub c t
        have h3 := Real.cos_add c t
        have h4 := Real.cos_sub c t
        have hsc1 := Real.sin_sq_add_cos_sq c
        rw [h1, h2, h3, h4]
        linear_combination 2 * Real.cos c * Real.sin t ^ 2 * hsc1
      rw [hid]; positivity
  have h0 := hmono (Set.left_mem_Icc.mpr hδ) (Set.right_mem_Icc.mpr hδ) hδ
  dsimp [F] at h0
  simp only [add_zero, sub_zero, mul_zero, zero_mul, sub_self] at h0
  linarith

/-- **Key Lower Bound `g_n(k) ≥ 97 / 100` for ALL `d ≥ 63` (`n = d + 1 ≥ 64`) and `1 ≤ k ≤ d / 2`:**
`(97 / 100) * (n / R_k) ≤ √(sin(k π/n) * sin((k + 1) π/n)) / sin(π / n)`. -/
private lemma gn_lower_bound {d k : ℕ} (hd : 63 ≤ d) (hk1 : 1 ≤ k) (hk2 : k ≤ d / 2) :
    let n : ℕ := d + 1
    let h : ℝ := Real.pi / (n : ℝ)
    let R_k : ℝ := Real.sqrt (Real.pi ^ 2 + (-(n : ℝ) * Real.log (trigRatio d k)) ^ 2)
    (97 : ℝ) / 100 * ((n : ℝ) / R_k) ≤
      Real.sqrt (Real.sin ((k : ℝ) * h) * Real.sin (((k + 1 : ℕ) : ℝ) * h)) / Real.sin h := by
  intro n h R_k
  have hn_ge : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 64 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hh_le : h ≤ 315 / (100 * 64) := by
    dsimp [h]
    have hpi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
    calc Real.pi / (n : ℝ) ≤ (315 / 100) / 64 := div_le_div₀ (by norm_num) hpi.le (by norm_num) hn_ge
      _ = 315 / (100 * 64) := by ring
  have hR_pos : 0 < R_k := Real.sqrt_pos.mpr (by positivity)
  have hsin_h : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi hh_pos (by linarith [Real.pi_gt_three])
  have hsin_le_h : Real.sin h ≤ h := Real.sin_le hh_pos.le
  -- Subcase 1: k = 1
  by_cases hk_eq1 : k = 1
  · subst hk_eq1
    have h2h : (((1 + 1 : ℕ) : ℝ) * h) = 2 * h := by push_cast; ring
    have h1h : ((1 : ℕ) : ℝ) * h = h := by simp
    have hcos_h_ge : (99875 : ℝ) / 100000 ≤ Real.cos h := by
      -- cos h = 1 - 2 sin^2(h/2) ≥ 1 - h^2 / 2
      have h1 := Real.cos_two_mul' (h / 2)
      have hsc := Real.sin_sq_add_cos_sq (h / 2)
      rw [show 2 * (h / 2) = h by ring] at h1
      have hs : Real.sin (h / 2) ≤ h / 2 := Real.sin_le (by linarith)
      have hs_nn : 0 ≤ Real.sin (h / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
      have hh2 : h ^ 2 ≤ (315 / (100 * 64) : ℝ) ^ 2 := pow_le_pow_left₀ hh_pos.le hh_le 2
      have hsq : Real.sin (h / 2) ^ 2 ≤ (h / 2) ^ 2 := pow_le_pow_left₀ hs_nn hs 2
      nlinarith only [h1, hsc, hsq, hh2]
    have h2cos_ge : (19975 : ℝ) / 10000 ≤ 2 * Real.cos h := by linarith
    have hcos_pos : 0 < Real.cos h := by linarith
    have hr1 : trigRatio d 1 = (2 * Real.cos h)⁻¹ := by
      unfold trigRatio
      have ha : ((1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ) = h := by dsimp [h, n]; push_cast; ring
      have hb : ((1 + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ) = 2 * h := by dsimp [h, n]; push_cast; ring
      rw [ha, hb, Real.sin_two_mul]
      field_simp [hsin_h.ne', hcos_pos.ne']
    have hα_ge : (n : ℝ) * Real.log (2 * Real.cos h) ≤ -(n : ℝ) * Real.log (trigRatio d 1) := by
      rw [hr1, Real.log_inv]; ring_nf; exact le_rfl
    have hlog_ge : (6915 : ℝ) / 10000 ≤ Real.log (2 * Real.cos h) := by
      have hle : Real.log ((19975 : ℝ) / 10000) ≤ Real.log (2 * Real.cos h) :=
        Real.log_le_log (by norm_num) h2cos_ge
      have hsplit : Real.log ((19975 : ℝ) / 10000) = Real.log 2 - Real.log ((800 : ℝ) / 799) := by
        rw [← Real.log_div (by norm_num) (by norm_num)]
        congr 1; norm_num
      have hsub_le : Real.log ((800 : ℝ) / 799) ≤ (800 : ℝ) / 799 - 1 :=
        Real.log_le_sub_one_of_pos (by norm_num)
      linarith [Real.log_two_gt_d9]
    have hR_ge : (n : ℝ) * ((6915 : ℝ) / 10000) ≤ R_k := by
      have h1 : (n : ℝ) * ((6915 : ℝ) / 10000) ≤ -(n : ℝ) * Real.log (trigRatio d 1) :=
        le_trans (by gcongr) hα_ge
      dsimp [R_k]
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have hsq := pow_le_pow_left₀ (by positivity) h1 2
      nlinarith [sq_nonneg Real.pi]
    have hsqrt_eq : Real.sqrt (Real.sin ((1 : ℕ) * h) * Real.sin (((1 + 1 : ℕ) : ℝ) * h)) / Real.sin h =
        Real.sqrt (2 * Real.cos h) := by
      rw [h1h, h2h, Real.sin_two_mul,
        show Real.sin h * (2 * Real.sin h * Real.cos h) = (Real.sin h) ^ 2 * (2 * Real.cos h) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hsin_h.le]
      field_simp [hsin_h.ne']
    have hsqrt_ge : (1413 : ℝ) / 1000 ≤ Real.sqrt (2 * Real.cos h) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
    rw [hsqrt_eq]
    rw [show (97 : ℝ) / 100 * ((n : ℝ) / R_k) = ((97 : ℝ) / 100 * (n : ℝ)) / R_k by ring,
      div_le_iff₀ hR_pos]
    calc (97 : ℝ) / 100 * (n : ℝ)
        ≤ (1413 : ℝ) / 1000 * ((6915 : ℝ) / 10000) * (n : ℝ) := by
          have : (97 : ℝ) / 100 ≤ (1413 : ℝ) / 1000 * ((6915 : ℝ) / 10000) := by norm_num
          nlinarith
      _ = ((1413 : ℝ) / 1000) * ((n : ℝ) * ((6915 : ℝ) / 10000)) := by ring
      _ ≤ Real.sqrt (2 * Real.cos h) * R_k := mul_le_mul hsqrt_ge hR_ge (by positivity) (by positivity)
  -- Subcase 2: k ≥ 2 and 2k = d (even d, k = d/2, so r_k = 1, R_k = π)
  · by_cases heven : 2 * k = d
    · have hkh : (k : ℝ) * h = Real.pi / 2 - h / 2 := by
        dsimp [h, n]; rw [← heven]; push_cast
        have hn_ne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hn_ne]; ring
      have hk1h : ((k + 1 : ℕ) : ℝ) * h = Real.pi / 2 + h / 2 := by
        dsimp [h, n]; rw [← heven]; push_cast
        have hn_ne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hn_ne]; ring
      have hsin1 : Real.sin ((k : ℝ) * h) = Real.cos (h / 2) := by
        rw [hkh, Real.sin_pi_div_two_sub]
      have hsin2 : Real.sin (((k + 1 : ℕ) : ℝ) * h) = Real.cos (h / 2) := by
        rw [hk1h, add_comm, Real.sin_add_pi_div_two]
      have hcos_pos : 0 < Real.cos (h / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
      have hsin_h2 : 0 < Real.sin (h / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (half_pos hh_pos) (by linarith [Real.pi_gt_three])
      have hR_ge_pi : Real.pi ≤ R_k := by
        dsimp [R_k]; rw [Real.le_sqrt Real.pi_pos.le (by positivity)]
        linarith [sq_nonneg (-(n : ℝ) * Real.log (trigRatio d k))]
      have hratio_ge1 : (n : ℝ) / R_k ≤ Real.sqrt (Real.sin ((k : ℝ) * h) * Real.sin (((k + 1 : ℕ) : ℝ) * h)) / Real.sin h := by
        have hsin_h_eq : Real.sin h = 2 * Real.sin (h / 2) * Real.cos (h / 2) := by
          conv_lhs => rw [show h = 2 * (h / 2) by ring]
          exact Real.sin_two_mul (h / 2)
        rw [hsin1, hsin2, ← sq, Real.sqrt_sq hcos_pos.le, hsin_h_eq]
        have hcancel : Real.cos (h / 2) / (2 * Real.sin (h / 2) * Real.cos (h / 2)) =
            (2 * Real.sin (h / 2))⁻¹ := by field_simp [hcos_pos.ne', hsin_h2.ne']
        rw [hcancel]
        have hsin_le : Real.sin (h / 2) ≤ h / 2 := Real.sin_le (by linarith)
        have hinv : (h)⁻¹ ≤ (2 * Real.sin (h / 2))⁻¹ :=
          (inv_le_inv₀ hh_pos (by positivity)).mpr (by linarith)
        have hn_pi : (n : ℝ) / Real.pi = h⁻¹ := by dsimp [h]; rw [inv_div]
        calc (n : ℝ) / R_k ≤ (n : ℝ) / Real.pi := div_le_div_of_nonneg_left hn_pos.le Real.pi_pos hR_ge_pi
          _ = h⁻¹ := hn_pi
          _ ≤ (2 * Real.sin (h / 2))⁻¹ := hinv
      calc (97 : ℝ) / 100 * ((n : ℝ) / R_k) ≤ 1 * ((n : ℝ) / R_k) := by
            have : 0 ≤ (n : ℝ) / R_k := by positivity
            linarith
        _ = (n : ℝ) / R_k := one_mul _
        _ ≤ _ := hratio_ge1
    -- Subcase 3: k ≥ 2 and 2k + 2 ≤ n (so (k + 1) * h ≤ π / 2!)
    · have hk_ge2 : 2 ≤ k := by omega
      have h2k2 : 2 * k + 2 ≤ n := by omega
      let c : ℝ := ((k : ℝ) + 1 / 2) * h
      have hc_sub : c - h / 2 = (k : ℝ) * h := by dsimp [c]; ring
      have hc_add : c + h / 2 = ((k + 1 : ℕ) : ℝ) * h := by dsimp [c]; push_cast; ring
      have hlow : 0 < c - h / 2 := by rw [hc_sub]; positivity
      have hhi : c + h / 2 ≤ Real.pi / 2 := by
        rw [hc_add]; dsimp [h]; rw [mul_div_assoc', div_le_div_iff₀ hn_pos zero_lt_two]
        have hk1_le : 2 * ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2k2
        nlinarith only [hk1_le, Real.pi_pos]
      have hcot := log_sin_ratio_ge_cot (half_pos hh_pos).le hlow hhi
      rw [hc_sub, hc_add, show 2 * (h / 2) = h by ring] at hcot
      have hα_ge : Real.pi * (Real.cos c / Real.sin c) ≤ -(n : ℝ) * Real.log (trigRatio d k) := by
        have hsin1 : 0 < Real.sin ((k : ℝ) * h) :=
          Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [hc_sub, Real.pi_pos])
        have hsin2 : 0 < Real.sin (((k + 1 : ℕ) : ℝ) * h) :=
          Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [hc_add, Real.pi_pos])
        have hlog_r : -Real.log (trigRatio d k) = Real.log (Real.sin (((k + 1 : ℕ) : ℝ) * h)) -
            Real.log (Real.sin ((k : ℝ) * h)) := by
          unfold trigRatio
          have ha : (k : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ) = (k : ℝ) * h := by dsimp [h, n]; ring
          have hb : ((k + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * h := by dsimp [h, n]; ring
          rw [ha, hb, Real.log_div hsin1.ne' hsin2.ne']; ring
        have hnh : (n : ℝ) * h = Real.pi := by dsimp [h]; field_simp [hn_pos.ne']
        calc Real.pi * (Real.cos c / Real.sin c)
            = (n : ℝ) * (h * (Real.cos c / Real.sin c)) := by rw [← hnh]; ring
          _ ≤ (n : ℝ) * (Real.log (Real.sin (((k + 1 : ℕ) : ℝ) * h)) - Real.log (Real.sin ((k : ℝ) * h))) := by gcongr
          _ = -(n : ℝ) * Real.log (trigRatio d k) := by rw [← hlog_r]; ring
      have hsin_c : 0 < Real.sin c :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
      have hcos_c_nn : 0 ≤ Real.cos c :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
      -- R_k ≥ π / sin c
      have hR_ge : Real.pi / Real.sin c ≤ R_k := by
        dsimp [R_k]
        rw [Real.le_sqrt (by positivity) (by positivity)]
        have hsq := pow_le_pow_left₀ (by positivity) hα_ge 2
        have hsc := Real.sin_sq_add_cos_sq c
        have hid : Real.pi ^ 2 + (Real.pi * (Real.cos c / Real.sin c)) ^ 2 = (Real.pi / Real.sin c) ^ 2 := by
          field_simp [hsin_c.ne']
          linear_combination hsc
        linarith only [hsq, hid]
      -- sin(c - h/2) * sin(c + h/2) = sin^2 c - sin^2(h/2)
      have hprod_id : Real.sin ((k : ℝ) * h) * Real.sin (((k + 1 : ℕ) : ℝ) * h) =
          Real.sin c ^ 2 - Real.sin (h / 2) ^ 2 := by
        rw [← hc_sub, ← hc_add, Real.sin_sub, Real.sin_add]
        have hsc1 := Real.sin_sq_add_cos_sq c
        have hsc2 := Real.sin_sq_add_cos_sq (h / 2)
        linear_combination Real.sin c ^ 2 * hsc2 - Real.sin (h / 2) ^ 2 * hsc1
      -- Since k ≥ 2, c ≥ (5/2) h, so sin(h/2) / sin c ≤ 21 / 100
      have hsin_c_lb : (5 / 2 : ℝ) * h * (99 : ℝ) / 100 ≤ Real.sin c := by
        have hc_ge : (5 / 2 : ℝ) * h ≤ c := by
          dsimp [c]
          have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge2
          exact mul_le_mul_of_nonneg_right (by linarith only [hk2R]) hh_pos.le
        have hc_le_pi2 : c ≤ Real.pi / 2 := by linarith only [hhi, hh_pos]
        have h5h_le : (5 / 2 : ℝ) * h ≤ (13 : ℝ) / 100 := by linarith only [hh_le]
        have h5h_nn : 0 ≤ (5 / 2 : ℝ) * h := by linarith only [hh_pos]
        have hsin_5h := sin_ge_sub_cube_div_six h5h_nn
        have h5h_sq : ((5 / 2 : ℝ) * h) ^ 2 ≤ ((13 : ℝ) / 100) ^ 2 := pow_le_pow_left₀ h5h_nn h5h_le 2
        have hsin_5h_ge : (5 / 2 : ℝ) * h * (99 : ℝ) / 100 ≤ Real.sin ((5 / 2 : ℝ) * h) := by
          have hcub : ((5 / 2 : ℝ) * h) ^ 3 / 6 ≤ (5 / 2 : ℝ) * h * (((13 : ℝ) / 100) ^ 2 / 6) := by
            have := mul_le_mul_of_nonneg_left h5h_sq h5h_nn
            linarith only [this]
          linarith only [hsin_5h, hcub, h5h_nn]
        have hmon := Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith only [Real.pi_pos, h5h_nn]) hc_le_pi2 hc_ge
        linarith only [hsin_5h_ge, hmon]
      have hratio_sin : Real.sin (h / 2) ≤ (21 : ℝ) / 100 * Real.sin c := by
        have hs1 : Real.sin (h / 2) ≤ h / 2 := Real.sin_le (by linarith only [hh_pos])
        have hnum : h / 2 ≤ (21 : ℝ) / 100 * ((5 / 2 : ℝ) * h * (99 : ℝ) / 100) := by linarith only [hh_pos]
        linarith only [hs1, hnum, mul_le_mul_of_nonneg_left hsin_c_lb (by norm_num : (0 : ℝ) ≤ 21 / 100)]
      have hsqrt_lb : (97 : ℝ) / 100 * Real.sin c ≤
          Real.sqrt (Real.sin ((k : ℝ) * h) * Real.sin (((k + 1 : ℕ) : ℝ) * h)) := by
        have hsin_h2_nn : 0 ≤ Real.sin (h / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hh_pos]) (by linarith only [hh_le, Real.pi_gt_three])
        have hsq := pow_le_pow_left₀ hsin_h2_nn hratio_sin 2
        have hsc2_nn : 0 ≤ Real.sin c ^ 2 := sq_nonneg (Real.sin c)
        rw [hprod_id, Real.le_sqrt (by linarith only [hsin_c]) (by nlinarith only [hsq, hsc2_nn])]
        nlinarith only [hsq, hsc2_nn]
      -- Combine: (97/100)*(n/R_k) ≤ (97/100)*(n * sin c / π) = (97/100)*(sin c / h) ≤ √(...) / sin h
      calc (97 : ℝ) / 100 * ((n : ℝ) / R_k)
          ≤ (97 : ℝ) / 100 * ((n : ℝ) / (Real.pi / Real.sin c)) := by gcongr
        _ = ((97 : ℝ) / 100 * Real.sin c) / h := by dsimp [h]; field_simp [Real.pi_ne_zero, hn_pos.ne']
        _ ≤ Real.sqrt (Real.sin ((k : ℝ) * h) * Real.sin (((k + 1 : ℕ) : ℝ) * h)) / h := by gcongr
        _ ≤ Real.sqrt (Real.sin ((k : ℝ) * h) * Real.sin (((k + 1 : ℕ) : ℝ) * h)) / Real.sin h := by
            exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hsin_h hsin_le_h

/-! ## 3. Elementary Real Bound on `elemSymSq d m` (Zero Complex Contour Integrals!) -/

/-- The auxiliary function `C(x) = (1/2) log(1 + x^2) - 1 + arctan(x) / x`. -/
private noncomputable def C_fun (x : ℝ) : ℝ :=
  (1 / 2) * Real.log (1 + x ^ 2) - 1 + Real.arctan x / x

/-- **Elementary Bound on `elemSymSq d m`:**
For ALL `d ≥ 1`, `m ≤ d / 2`, and `x > 0`, letting `n = d + 1`:
`elemSymSq d m ≤ (n / (2 * x))^(2m) * exp(n * C_fun x)`. -/
private lemma elemSymSq_le_exp {d m : ℕ} (hm : m ≤ d / 2) {x : ℝ} (hx : 0 < x) :
    let n : ℕ := d + 1
    elemSymSq d m ≤ ((n : ℝ) / (2 * x)) ^ (2 * m) * Real.exp ((n : ℝ) * C_fun x) := by
  intro n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let R : ℝ := 2 * x / (n : ℝ)
  have hR_pos : 0 < R := by dsimp [R]; positivity
  -- Step 1: elemSymSq d m * R^(2m) ≤ ∏_{i < d/2} (1 + R^2 * a_i^2)
  have hprod_ge : elemSymSq d m * R ^ (2 * m) ≤
      ∏ i ∈ Finset.range (d / 2), (1 + R ^ 2 * (symShift d i) ^ 2) := by
    have hexp : ∏ i ∈ Finset.range (d / 2), (1 + R ^ 2 * (symShift d i) ^ 2) =
        ∑ S ∈ (Finset.range (d / 2)).powerset, ∏ i ∈ S, (R ^ 2 * (symShift d i) ^ 2) := by
      have hcomm : ∀ i : ℕ, 1 + R ^ 2 * (symShift d i) ^ 2 = R ^ 2 * (symShift d i) ^ 2 + 1 := fun _ => add_comm _ _
      simp_rw [hcomm, Finset.prod_add]
      refine Finset.sum_congr rfl (fun S _ => ?_)
      simp
    rw [hexp]
    have hsub : (Finset.range (d / 2)).powersetCard m ⊆ (Finset.range (d / 2)).powerset :=
      fun _ hS => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hS).1
    have hterm_eq : elemSymSq d m * R ^ (2 * m) =
        ∑ S ∈ (Finset.range (d / 2)).powersetCard m, ∏ i ∈ S, (R ^ 2 * (symShift d i) ^ 2) := by
      unfold elemSymSq
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun S hS => ?_)
      rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hS).2, ← pow_mul, mul_comm]
    rw [hterm_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun S _ _ => Finset.prod_nonneg (fun _ _ => by positivity))
  -- Step 2: Take logs and bound ∑_{i < d/2} log(1 + R^2 a_i^2) ≤ ∫_0^{n/2} log(1 + R^2 u^2) du
  -- via exact antiderivative G(u) = u log(1 + R^2 u^2) - 2 u + (2 / R) arctan(R u)!
  let G : ℝ → ℝ := fun u => u * Real.log (1 + R ^ 2 * u ^ 2) - 2 * u + (2 / R) * Real.arctan (R * u)
  have hG_deriv : ∀ u : ℝ, HasDerivAt G (Real.log (1 + R ^ 2 * u ^ 2)) u := by
    intro u
    have hpos : 0 < 1 + R ^ 2 * u ^ 2 := by positivity
    have hd_arg : HasDerivAt (fun t : ℝ => 1 + R ^ 2 * t ^ 2) (2 * R ^ 2 * u) u := by
      have := ((hasDerivAt_pow 2 u).const_mul (R ^ 2)).const_add (1 : ℝ)
      convert this using 1; ring
    have hd_log : HasDerivAt (fun t : ℝ => Real.log (1 + R ^ 2 * t ^ 2)) (2 * R ^ 2 * u / (1 + R ^ 2 * u ^ 2)) u :=
      hd_arg.log hpos.ne'
    have hd1 : HasDerivAt (fun t : ℝ => t * Real.log (1 + R ^ 2 * t ^ 2))
        (1 * Real.log (1 + R ^ 2 * u ^ 2) + u * (2 * R ^ 2 * u / (1 + R ^ 2 * u ^ 2))) u :=
      (hasDerivAt_id' u).fun_mul hd_log
    have hd2 : HasDerivAt (fun t : ℝ => 2 * t) 2 u := by
      simpa using (hasDerivAt_id' u).const_mul (2 : ℝ)
    have hd3 : HasDerivAt (fun t : ℝ => (2 / R) * Real.arctan (R * t))
        ((2 / R) * ((1 + (R * u) ^ 2)⁻¹ * R)) u := by
      have hRu : HasDerivAt (fun t : ℝ => R * t) R u := by simpa using (hasDerivAt_id' u).const_mul R
      have hc := (hRu.arctan).const_mul (2 / R)
      convert hc using 1; rw [one_div]
    have htot := (hd1.fun_sub hd2).fun_add hd3
    convert htot using 1
    rw [mul_pow]
    field_simp [hpos.ne', hR_pos.ne']; ring
  -- Since log(1 + R^2 u^2) is increasing on [0, ∞), for any a ≥ 0:
  -- log(1 + R^2 a^2) ≤ G(a + 1) - G(a)!
  have hstep_le : ∀ a : ℝ, 0 ≤ a → Real.log (1 + R ^ 2 * a ^ 2) ≤ G (a + 1) - G a := by
    intro a ha
    let H : ℝ → ℝ := fun u => G u - u * Real.log (1 + R ^ 2 * a ^ 2)
    have hHd : ∀ u : ℝ, HasDerivAt H (Real.log (1 + R ^ 2 * u ^ 2) - Real.log (1 + R ^ 2 * a ^ 2)) u := fun u =>
      (hG_deriv u).fun_sub (by simpa using (hasDerivAt_id' u).mul_const (Real.log (1 + R ^ 2 * a ^ 2)))
    have hmono : MonotoneOn H (Set.Ici a) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici a)
        (fun u _ => (hHd u).continuousAt.continuousWithinAt)
        (fun u _ => (hHd u).differentiableAt.differentiableWithinAt) ?_
      intro u hu
      have hu_ge : a ≤ u := le_of_lt (by simpa using hu)
      rw [(hHd u).deriv]
      have hsq : a ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ ha hu_ge 2
      have hlog := Real.log_le_log (by positivity) (show 1 + R ^ 2 * a ^ 2 ≤ 1 + R ^ 2 * u ^ 2 by gcongr)
      linarith
    have h := hmono (Set.mem_Ici.mpr le_rfl) (by simp : a ≤ a + 1) (by linarith)
    dsimp [H] at h; linarith
  -- G is also increasing on [0, ∞) (since G'(u) = log(1 + R^2 u^2) ≥ 0), and G(0) = 0
  have hG_mono : MonotoneOn G (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ => (hG_deriv u).continuousAt.continuousWithinAt)
      (fun u _ => (hG_deriv u).differentiableAt.differentiableWithinAt) (fun u _ => ?_)
    rw [(hG_deriv u).deriv]
    exact Real.log_nonneg (by nlinarith [sq_nonneg R, sq_nonneg u])
  have hG0 : G 0 = 0 := by simp [G]
  -- Telescoping sum: ∑_{i < d/2} log(1 + R^2 (symShift d i)^2) ≤ G(n / 2) - G(a_{d/2 - 1}) ≤ G(n / 2)
  have hsum_log : ∑ i ∈ Finset.range (d / 2), Real.log (1 + R ^ 2 * (symShift d i) ^ 2) ≤ G ((n : ℝ) / 2) := by
    rcases Nat.eq_zero_or_pos (d / 2) with hM0 | hMpos
    · rw [hM0, Finset.sum_range_zero, ← hG0]
      exact hG_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by positivity)) (by positivity)
    · calc ∑ i ∈ Finset.range (d / 2), Real.log (1 + R ^ 2 * (symShift d i) ^ 2)
          ≤ ∑ i ∈ Finset.range (d / 2), (G (symShift d i + 1) - G (symShift d i)) :=
            Finset.sum_le_sum (fun i hi => hstep_le _ (symShift_pos (Finset.mem_range.mp hi)).le)
        _ = G (symShift d 0 + 1) - G (symShift d (d / 2 - 1)) := by
            have htel : ∀ M : ℕ, 1 ≤ M → ∀ b : ℝ,
                ∑ i ∈ Finset.range M, (G (b - (i : ℝ) + 1) - G (b - (i : ℝ))) =
                  G (b + 1) - G (b - ((M - 1 : ℕ) : ℝ)) := by
              intro M hM1 b
              induction M with
              | zero => omega
              | succ r ihr =>
                cases r with
                | zero => simp
                | succ r' =>
                  rw [Finset.sum_range_succ, ihr (by omega)]
                  have heq : b - ((r' + 1 : ℕ) : ℝ) + 1 = b - (((r' + 1) - 1 : ℕ) : ℝ) := by
                    push_cast; ring
                  have hsub : r' + 1 + 1 - 1 = r' + 1 := by omega
                  rw [heq, hsub]; ring
            simpa [symShift] using htel (d / 2) hMpos (((d : ℝ) - 1) / 2)
        _ ≤ G ((n : ℝ) / 2) := by
            have htop : symShift d 0 + 1 = (n : ℝ) / 2 := by
              unfold symShift; dsimp [n]; push_cast; ring
            have hbot : 0 ≤ G (symShift d (d / 2 - 1)) := by
              rw [← hG0]
              exact hG_mono (Set.mem_Ici.mpr le_rfl) (symShift_pos (by omega)).le (symShift_pos (by omega)).le
            rw [htop]; linarith
  have hGn2 : G ((n : ℝ) / 2) = (n : ℝ) * C_fun x := by
    dsimp [G, C_fun, R]
    have hRu : 2 * x / (n : ℝ) * ((n : ℝ) / 2) = x := by field_simp [hn_pos.ne']
    have hR2u2 : (2 * x / (n : ℝ)) ^ 2 * ((n : ℝ) / 2) ^ 2 = x ^ 2 := by
      rw [← mul_pow, hRu]
    rw [hRu, hR2u2]
    field_simp [hn_pos.ne', hx.ne']
  -- Exponentiate hsum_log to get ∏ (1 + R^2 a_i^2) ≤ exp(n * C_fun x)
  have hprod_le : ∏ i ∈ Finset.range (d / 2), (1 + R ^ 2 * (symShift d i) ^ 2) ≤
      Real.exp ((n : ℝ) * C_fun x) := by
    rw [← Real.exp_log (Finset.prod_pos (fun _ _ => by positivity)),
      Real.log_prod (fun _ _ => by positivity)]
    exact Real.exp_le_exp.mpr (by rw [← hGn2]; exact hsum_log)
  have hinv_R : R⁻¹ = (n : ℝ) / (2 * x) := by dsimp [R]; rw [inv_div]
  have hR2m_pos : 0 < R ^ (2 * m) := pow_pos hR_pos (2 * m)
  calc elemSymSq d m
      = (elemSymSq d m * R ^ (2 * m)) * (R⁻¹) ^ (2 * m) := by
        rw [inv_pow, mul_assoc, mul_inv_cancel₀ hR2m_pos.ne', mul_one]
    _ ≤ Real.exp ((n : ℝ) * C_fun x) * (R⁻¹) ^ (2 * m) := by
        gcongr; exact le_trans hprod_ge hprod_le
    _ = ((n : ℝ) / (2 * x)) ^ (2 * m) * Real.exp ((n : ℝ) * C_fun x) := by
        rw [hinv_R, mul_comm]

/-! ## 4. 3-Piece Convex Exponent Bound (`f_exp x μ ≤ -11 / 50`) -/

/-- Exponent function `f_exp x μ` for `x > 0` and `μ ∈ [0, 1]`. -/
private noncomputable def f_exp (x μ : ℝ) : ℝ :=
  C_fun x + Real.log (2 / ((97 : ℝ) / 100 * Real.exp 1)) +
    2 * (1 - μ) * Real.log (1 - μ) + μ * (2 + Real.log ((7 : ℝ) / 10 / (2 * x)))

/-- Convexity of `t ↦ t * log t` on `[0, ∞)`, yielding `f_exp x μ ≤ max(f_exp x a, f_exp x b)` on `[a, b] ⊆ [0, 1]`. -/
private lemma f_exp_le_max_endpoints {x a b μ : ℝ} (hab : a ≤ b) (hb1 : b ≤ 1)
    (hμ1 : a ≤ μ) (hμ2 : μ ≤ b) :
    f_exp x μ ≤ max (f_exp x a) (f_exp x b) := by
  have hconv_mlog : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t * Real.log t) := by
    refine convexOn_of_deriv2_nonneg (convex_Ici 0) ?_ ?_ ?_ ?_
    · exact Real.continuous_mul_log.continuousOn
    · intro t ht
      have hpos : 0 < t := by simpa using ht
      have hd : HasDerivAt (fun u : ℝ => u * Real.log u) (Real.log t + 1) t := by
        have := (hasDerivAt_id' t).fun_mul (Real.hasDerivAt_log hpos.ne')
        convert this using 1; field_simp [hpos.ne']
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      have hpos : 0 < t := by simpa using ht
      have heq : deriv (fun u : ℝ => u * Real.log u) =ᶠ[𝓝 t] (fun u : ℝ => Real.log u + 1) := by
        filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hpos)] with u hu
        have hu_pos : 0 < u := Set.mem_Ioi.mp hu
        have hd : HasDerivAt (fun v : ℝ => v * Real.log v) (Real.log u + 1) u := by
          have := (hasDerivAt_id' u).fun_mul (Real.hasDerivAt_log hu_pos.ne')
          convert this using 1; field_simp [hu_pos.ne']
        exact hd.deriv
      exact ((Real.hasDerivAt_log hpos.ne').add_const 1).congr_of_eventuallyEq heq |>.differentiableAt.differentiableWithinAt
    · intro t ht
      have hpos : 0 < t := by simpa using ht
      have heq : deriv (fun u : ℝ => u * Real.log u) =ᶠ[𝓝 t] (fun u : ℝ => Real.log u + 1) := by
        filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hpos)] with u hu
        have hu_pos : 0 < u := Set.mem_Ioi.mp hu
        have hd : HasDerivAt (fun v : ℝ => v * Real.log v) (Real.log u + 1) u := by
          have := (hasDerivAt_id' u).fun_mul (Real.hasDerivAt_log hu_pos.ne')
          convert this using 1; field_simp [hu_pos.ne']
        exact hd.deriv
      have hd2 := ((Real.hasDerivAt_log hpos.ne').add_const 1).congr_of_eventuallyEq heq
      rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hd2.deriv]
      positivity
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have : μ = a := le_antisymm hμ2 hμ1
    subst this; exact le_max_left _ _
  · let t : ℝ := (μ - a) / (b - a)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : 0 ≤ 1 - t := by
      dsimp [t]; rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have hμ_eq : μ = (1 - t) * a + t * b := by
      dsimp [t]; field_simp [show b - a ≠ 0 by linarith]; ring
    have h1μ_eq : 1 - μ = (1 - t) * (1 - a) + t * (1 - b) := by linarith
    have hconv := hconv_mlog.2 (Set.mem_Ici.mpr (show 0 ≤ 1 - a by linarith))
      (Set.mem_Ici.mpr (show 0 ≤ 1 - b by linarith)) ht1 ht0 (by ring)
    simp only [smul_eq_mul] at hconv
    rw [← h1μ_eq] at hconv
    have hf_le : f_exp x μ ≤ (1 - t) * f_exp x a + t * f_exp x b := by
      unfold f_exp
      have hlin : μ * (2 + Real.log ((7 : ℝ) / 10 / (2 * x))) =
          (1 - t) * (a * (2 + Real.log ((7 : ℝ) / 10 / (2 * x)))) +
          t * (b * (2 + Real.log ((7 : ℝ) / 10 / (2 * x)))) := by
        rw [hμ_eq]; ring
      linarith
    have hmax : (1 - t) * f_exp x a + t * f_exp x b ≤ max (f_exp x a) (f_exp x b) := by
      calc (1 - t) * f_exp x a + t * f_exp x b
          ≤ (1 - t) * max (f_exp x a) (f_exp x b) + t * max (f_exp x a) (f_exp x b) := by
            gcongr; exact le_max_left _ _; exact le_max_right _ _
        _ = max (f_exp x a) (f_exp x b) := by ring
    exact le_trans hf_le hmax

/-- Helper: `log R ≤ E` whenever `0 < R`, `0 ≤ E`, and `R ≤ (1 + E/4 + (E/4)^2/2 + (E/4)^3/6)^4`. -/
private lemma log_le_of_le_cubic_pow4 {R E : ℝ} (hR : 0 < R) (hE : 0 ≤ E)
    (hle : R ≤ (1 + E / 4 + (E / 4) ^ 2 / 2 + (E / 4) ^ 3 / 6) ^ 4) :
    Real.log R ≤ E := by
  have hexp : (1 + E / 4 + (E / 4) ^ 2 / 2 + (E / 4) ^ 3 / 6) ^ 4 ≤ Real.exp E := by
    have h1 := cubic_le_exp (show 0 ≤ E / 4 by linarith)
    calc (1 + E / 4 + (E / 4) ^ 2 / 2 + (E / 4) ^ 3 / 6) ^ 4
        ≤ (Real.exp (E / 4)) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
      _ = Real.exp ((4 : ℕ) * (E / 4)) := by rw [Real.exp_natCast_mul]
      _ = Real.exp E := by congr 1; push_cast; ring
  have := Real.log_le_log hR (le_trans hle hexp)
  simpa [Real.log_exp] using this

/-- Helper: `log R ≤ -T` whenever `0 < R`, `0 ≤ T`, `0 ≤ 1 - T/4 + (T/4)^2/2 - (T/4)^3/6`,
and `R ≤ (1 - T/4 + (T/4)^2/2 - (T/4)^3/6)^4` (fast degree-4 check for negative exponents!). -/
private lemma log_le_neg_of_le_neg_cubic_pow4 {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T)
    (hbase : 0 ≤ 1 - T / 4 + (T / 4) ^ 2 / 2 - (T / 4) ^ 3 / 6)
    (hle : R ≤ (1 - T / 4 + (T / 4) ^ 2 / 2 - (T / 4) ^ 3 / 6) ^ 4) :
    Real.log R ≤ -T := by
  have hexp : (1 - T / 4 + (T / 4) ^ 2 / 2 - (T / 4) ^ 3 / 6) ^ 4 ≤ Real.exp (-T) := by
    have h1 := neg_cubic_le_exp_neg (show 0 ≤ T / 4 by linarith)
    calc (1 - T / 4 + (T / 4) ^ 2 / 2 - (T / 4) ^ 3 / 6) ^ 4
        ≤ (Real.exp (-(T / 4))) ^ 4 := pow_le_pow_left₀ hbase h1 4
      _ = Real.exp ((4 : ℕ) * (-(T / 4))) := by rw [Real.exp_natCast_mul]
      _ = Real.exp (-T) := by congr 1; push_cast; ring
  have := Real.log_le_log hR (le_trans hle hexp)
  simpa [Real.log_exp] using this

/-- **Uniform 3-Piece Exponent Bound:**
For EVERY `μ ∈ [0, 1]`, there exists `x > 0` (`x ∈ {1/2, 2, 16}`) such that `f_exp x μ ≤ -11 / 50`. -/
private lemma exists_x_f_exp_le {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    ∃ x : ℝ, 0 < x ∧ f_exp x μ ≤ -((11 : ℝ) / 50) := by
  -- Precompute elementary upper bounds on arctan(1/2), arctan(2), arctan(16)
  have ha_half : Real.arctan (1 / 2 : ℝ) ≤ 223 / 480 := by
    have h := (arctan_bounds (by norm_num : (0 : ℝ) ≤ 1 / 2)).2
    linarith
  have ha_two : Real.arctan (2 : ℝ) ≤ (31416 / 10000 : ℝ) / 2 - 11 / 24 := by
    have hinv : Real.arctan (2 : ℝ) = Real.pi / 2 - Real.arctan (1 / 2 : ℝ) := by
      have h := Real.arctan_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      norm_num at h; exact h
    have hlb : (11 : ℝ) / 24 ≤ Real.arctan (1 / 2 : ℝ) := by
      have h := (arctan_bounds (by norm_num : (0 : ℝ) ≤ 1 / 2)).1
      linarith
    have hpi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
    linarith
  have ha_16 : Real.arctan (16 : ℝ) ≤ (31416 / 10000 : ℝ) / 2 := by
    have hlt := Real.arctan_lt_pi_div_two (16 : ℝ)
    have hpi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
    linarith
  have hlog_const : Real.log (2 / ((97 : ℝ) / 100 * Real.exp 1)) =
      Real.log ((200 : ℝ) / 97) - 1 := by
    rw [show (2 : ℝ) / ((97 : ℝ) / 100 * Real.exp 1) = ((200 : ℝ) / 97) / Real.exp 1 by ring,
      Real.log_div (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
  -- Case 1: μ ∈ [0, 1/4], take x = 1 / 2
  by_cases h1 : μ ≤ 1 / 4
  · refine ⟨1 / 2, by norm_num, ?_⟩
    refine le_trans (f_exp_le_max_endpoints (by norm_num) (by norm_num) hμ0 h1) (max_le ?_ ?_)
    · -- (x = 1/2, μ = 0)
      unfold f_exp C_fun
      rw [hlog_const]
      simp only [sub_zero, Real.log_one, mul_zero, zero_mul, add_zero]
      have hlog_comb : 2 * Real.log (1 + (1 / 2 : ℝ) ^ 2) + 4 * Real.log ((200 : ℝ) / 97) =
          Real.log ((1 + (1 / 2 : ℝ) ^ 2) ^ 2 * ((200 : ℝ) / 97) ^ 4) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
      have hlog_ub : Real.log ((1 + (1 / 2 : ℝ) ^ 2) ^ 2 * ((200 : ℝ) / 97) ^ 4) ≤
          -((22 : ℝ) / 25) - (8 * ((223 : ℝ) / 480) - 8) :=
        log_le_of_le_cubic_pow4 (by positivity) (by norm_num) (by norm_num)
      linarith
    · -- (x = 1/2, μ = 1/4)
      unfold f_exp C_fun
      rw [hlog_const]
      have hlog_comb : 2 * Real.log (1 + (1 / 2 : ℝ) ^ 2) + 4 * Real.log ((200 : ℝ) / 97) +
          6 * Real.log (1 - (1 / 4 : ℝ)) + Real.log ((7 : ℝ) / 10 / (2 * (1 / 2))) =
          Real.log ((1 + (1 / 2 : ℝ) ^ 2) ^ 2 * ((200 : ℝ) / 97) ^ 4 *
            (1 - (1 / 4 : ℝ)) ^ 6 * ((7 : ℝ) / 10 / (2 * (1 / 2)))) := by
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow, Real.log_pow]
        push_cast; ring
      have hlog_ub : Real.log ((1 + (1 / 2 : ℝ) ^ 2) ^ 2 * ((200 : ℝ) / 97) ^ 4 *
            (1 - (1 / 4 : ℝ)) ^ 6 * ((7 : ℝ) / 10 / (2 * (1 / 2)))) ≤
          -((22 : ℝ) / 25) - (8 * ((223 : ℝ) / 480) - 6) :=
        log_le_of_le_cubic_pow4 (by positivity) (by norm_num) (by norm_num)
      linarith
  -- Case 2: μ ∈ [1/4, 3/4], take x = 2
  · by_cases h2 : μ ≤ 3 / 4
    · refine ⟨2, by norm_num, ?_⟩
      refine le_trans (f_exp_le_max_endpoints (a := 1 / 4) (b := 3 / 4) (by norm_num) (by norm_num) (by linarith) h2) (max_le ?_ ?_)
      · -- (x = 2, μ = 1/4)
        unfold f_exp C_fun
        rw [hlog_const]
        have hlog_comb : 2 * Real.log (1 + (2 : ℝ) ^ 2) + 4 * Real.log ((200 : ℝ) / 97) +
            6 * Real.log (1 - (1 / 4 : ℝ)) + Real.log ((7 : ℝ) / 10 / (2 * 2)) =
            Real.log ((1 + (2 : ℝ) ^ 2) ^ 2 * ((200 : ℝ) / 97) ^ 4 *
              (1 - (1 / 4 : ℝ)) ^ 6 * ((7 : ℝ) / 10 / (2 * 2))) := by
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity),
            Real.log_pow, Real.log_pow, Real.log_pow]
          push_cast; ring
        have hlog_ub : Real.log ((1 + (2 : ℝ) ^ 2) ^ 2 * ((200 : ℝ) / 97) ^ 4 *
              (1 - (1 / 4 : ℝ)) ^ 6 * ((7 : ℝ) / 10 / (2 * 2))) ≤
            -((22 : ℝ) / 25) - (2 * ((31416 / 10000 : ℝ) / 2 - 11 / 24) - 6) :=
          log_le_of_le_cubic_pow4 (by positivity) (by norm_num) (by norm_num)
        linarith
      · -- (x = 2, μ = 3/4)
        unfold f_exp C_fun
        rw [hlog_const]
        have hlog_comb : 2 * Real.log (1 + (2 : ℝ) ^ 2) + 4 * Real.log ((200 : ℝ) / 97) +
            2 * Real.log (1 - (3 / 4 : ℝ)) + 3 * Real.log ((7 : ℝ) / 10 / (2 * 2)) =
            Real.log ((1 + (2 : ℝ) ^ 2) ^ 2 * ((200 : ℝ) / 97) ^ 4 *
              (1 - (3 / 4 : ℝ)) ^ 2 * ((7 : ℝ) / 10 / (2 * 2)) ^ 3) := by
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity),
            Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
          push_cast; ring
        have hlog_ub : Real.log ((1 + (2 : ℝ) ^ 2) ^ 2 * ((200 : ℝ) / 97) ^ 4 *
              (1 - (3 / 4 : ℝ)) ^ 2 * ((7 : ℝ) / 10 / (2 * 2)) ^ 3) ≤
            -(((22 : ℝ) / 25) + (2 * ((31416 / 10000 : ℝ) / 2 - 11 / 24) - 2)) :=
          log_le_neg_of_le_neg_cubic_pow4 (by positivity) (by norm_num) (by norm_num) (by norm_num)
        linarith
    -- Case 3: μ ∈ [3/4, 1], take x = 16
    · refine ⟨16, by norm_num, ?_⟩
      refine le_trans (f_exp_le_max_endpoints (a := 3 / 4) (b := 1) (by norm_num) le_rfl (by linarith) hμ1) (max_le ?_ ?_)
      · -- (x = 16, μ = 3/4)
        unfold f_exp C_fun
        rw [hlog_const]
        have hlog_comb : 2 * Real.log (1 + (16 : ℝ) ^ 2) + 4 * Real.log ((200 : ℝ) / 97) +
            2 * Real.log (1 - (3 / 4 : ℝ)) + 3 * Real.log ((7 : ℝ) / 10 / (2 * 16)) =
            Real.log ((1 + (16 : ℝ) ^ 2) ^ 2 * ((200 : ℝ) / 97) ^ 4 *
              (1 - (3 / 4 : ℝ)) ^ 2 * ((7 : ℝ) / 10 / (2 * 16)) ^ 3) := by
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity),
            Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
          push_cast; ring
        have hlog_ub : Real.log ((1 + (16 : ℝ) ^ 2) ^ 2 * ((200 : ℝ) / 97) ^ 4 *
              (1 - (3 / 4 : ℝ)) ^ 2 * ((7 : ℝ) / 10 / (2 * 16)) ^ 3) ≤
            -((22 : ℝ) / 25) - (((31416 / 10000 : ℝ) / 2) / 4 - 2) :=
          log_le_of_le_cubic_pow4 (by positivity) (by norm_num) (by norm_num)
        linarith
      · -- (x = 16, μ = 1)
        unfold f_exp C_fun
        rw [hlog_const]
        simp only [sub_self, mul_zero, Real.log_zero, add_zero, one_mul]
        have hlog_comb : 2 * Real.log (1 + (16 : ℝ) ^ 2) + 4 * Real.log ((200 : ℝ) / 97) +
            4 * Real.log ((7 : ℝ) / 10 / (2 * 16)) =
            Real.log ((1 + (16 : ℝ) ^ 2) ^ 2 * ((200 : ℝ) / 97) ^ 4 *
              ((7 : ℝ) / 10 / (2 * 16)) ^ 4) := by
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity),
            Real.log_pow, Real.log_pow, Real.log_pow]
          push_cast; ring
        have hlog_ub : Real.log ((1 + (16 : ℝ) ^ 2) ^ 2 * ((200 : ℝ) / 97) ^ 4 *
              ((7 : ℝ) / 10 / (2 * 16)) ^ 4) ≤
            -(((22 : ℝ) / 25) + (((31416 / 10000 : ℝ) / 2) / 4)) :=
          log_le_neg_of_le_neg_cubic_pow4 (by positivity) (by norm_num) (by norm_num) (by norm_num)
        linarith

/-! ## 5. Lemma B (`|F_Q| < (1 / 2) L_T` for ALL `d ≥ 63`, ALL `1 ≤ k ≤ d / 2`) -/

/-- Uniform exponential bound for ANY `α > 0` with `R = √(π² + α²) ≤ (7 / 10) * n` (`d ≥ 63`, `n = d + 1`):
`|e^{-α/2} * h*(Q_d; -e^{-α}) / (1 + e^{-α})^n| ≤ (2 / 5) * exp(-(529/3200)*(d - 63)) * (2 / n) * ((97 / 100) * n / R)^n`. -/
private lemma FQ_bound_of_pos_alpha {d : ℕ} (hd : 63 ≤ d) {α : ℝ} (hα : 0 < α)
    (hR_ub : Real.sqrt (Real.pi ^ 2 + α ^ 2) ≤ (7 : ℝ) / 10 * ((d + 1 : ℕ) : ℝ)) :
    let n : ℕ := d + 1
    let R : ℝ := Real.sqrt (Real.pi ^ 2 + α ^ 2)
    |Real.exp (-α / 2) * (hStar_Q d).eval (-Real.exp (-α)) / (1 + Real.exp (-α)) ^ n| ≤
      (2 : ℝ) / 5 * Real.exp (-((529 : ℝ) / 3200 * ((d : ℝ) - 63))) *
        ((2 / (n : ℝ)) * (((97 : ℝ) / 100 * (n : ℝ)) / R) ^ n) := by
  intro n R
  have hn_ge : 64 ≤ n := by dsimp [n]; omega
  have hn_geR : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  let L_proxy : ℝ := (2 / (n : ℝ)) * (((97 : ℝ) / 100 * (n : ℝ)) / R) ^ n
  have hLp_pos : 0 < L_proxy := by dsimp [L_proxy]; positivity
  rw [hStar_Q_altHalfSum_identity d hα]
  -- Bound each term m ∈ Finset.range (d / 2 + 1)
  have hterm : ∀ m ∈ Finset.range (d / 2 + 1),
      |qCoeff d m * altHalfSum (d - 2 * m) α| ≤
        (2 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.sqrt (n : ℝ) * (1 + (7 / 40 : ℝ) * (n : ℝ)) /
          (Real.pi * Real.sqrt (2 * Real.pi))) * Real.exp ((n : ℝ) * -((11 : ℝ) / 50)) * L_proxy := by
    intro m hm
    have hmle : m ≤ d / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    let p : ℕ := n - 2 * m
    have hp1 : 1 ≤ p := by dsimp [p, n]; omega
    have hpm : p + 2 * m = n := by dsimp [p, n]; omega
    have hp_pred : p - 1 = d - 2 * m := by dsimp [p, n]; omega
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
    let μ : ℝ := ((2 * m : ℕ) : ℝ) / (n : ℝ)
    have hμ0 : 0 ≤ μ := by dsimp [μ]; positivity
    have hμ1 : μ ≤ 1 := by
      dsimp [μ]; rw [div_le_one hn_pos]
      exact_mod_cast (by omega : 2 * m ≤ n)
    have h1μ : 1 - μ = (p : ℝ) / (n : ℝ) := by
      dsimp [μ, p]; rw [one_sub_div hn_pos.ne']; congr 1
      have hsub : (n : ℝ) - ((2 * m : ℕ) : ℝ) = ((n - 2 * m : ℕ) : ℝ) :=
        (Nat.cast_sub (by omega : 2 * m ≤ n)).symm
      exact hsub
    obtain ⟨x, hx_pos, hf_le⟩ := exists_x_f_exp_le hμ0 hμ1
    have hq_pos : 0 < qCoeff d m := qCoeff_pos (by omega) hmle
    have hq_le := qCoeff_le (by omega) hmle
    have he_nn : 0 ≤ elemSymSq d m :=
      Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => sq_nonneg _))
    have halt_le : |altHalfSum (d - 2 * m) α| ≤
        2 * (Nat.factorial (d - 2 * m) : ℝ) * (1 + R / 4) / R ^ (d - 2 * m + 1) :=
      altHalfSum_bound_all (d - 2 * m) hα
    have he_le := elemSymSq_le_exp hmle hx_pos
    have hst_p := sq_factorial_pred_le_stirling hp1
    have hst_n := Stirling.le_factorial_stirling n
    have hfac_n : (Nat.factorial n : ℝ) = (n : ℝ) * (Nat.factorial d : ℝ) := by
      dsimp [n]; rw [Nat.factorial_succ, Nat.cast_mul]
    -- Product bound: |qCoeff d m * altHalfSum (p - 1) α|
    have hprod1 : |qCoeff d m * altHalfSum (d - 2 * m) α| ≤
        (4 * (2 : ℝ) ^ n * (n : ℝ) * ((Nat.factorial (p - 1) : ℝ) ^ 2) * (1 + R / 4) /
          (Real.pi * (Nat.factorial n : ℝ) * R ^ p)) * elemSymSq d m := by
      rw [abs_mul, abs_of_pos hq_pos]
      have hcomb := mul_le_mul hq_le halt_le (abs_nonneg _) (by positivity)
      refine le_trans hcomb ?_
      rw [← hp_pred, show p - 1 + 1 = p by omega, hfac_n, show (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ d by
        dsimp [n]; rw [pow_succ']]
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      have hfd_ne : (Nat.factorial d : ℝ) ≠ 0 := by positivity
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hRp_ne : R ^ p ≠ 0 := by positivity
      field_simp [hpi_ne, hfd_ne, hn_ne, hRp_ne]; exact le_rfl
    -- Now divide by L_proxy and bound ratio by prefactor * exp(n * f_exp x μ)!
    have hratio : (4 * (2 : ℝ) ^ n * (n : ℝ) * ((Nat.factorial (p - 1) : ℝ) ^ 2) * (1 + R / 4) /
          (Real.pi * (Nat.factorial n : ℝ) * R ^ p)) * elemSymSq d m / L_proxy ≤
        (2 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.sqrt (n : ℝ) * (1 + (7 / 40 : ℝ) * (n : ℝ)) /
          (Real.pi * Real.sqrt (2 * Real.pi))) * Real.exp ((n : ℝ) * f_exp x μ) := by
      -- Substitute Stirling bounds, elemSymSq_le_exp, R ≤ (7/10)*n, and algebraic cancellation of n^(2n)!
      have hR4 : 1 + R / 4 ≤ 1 + (7 / 40 : ℝ) * (n : ℝ) := by linarith
      have hRn_div : R ^ n / R ^ p = R ^ (2 * m) := by
        rw [div_eq_mul_inv, ← pow_sub₀ R hR_pos.ne' (by omega : p ≤ n), show n - p = 2 * m by omega]
      have hR2m_le : R ^ (2 * m) ≤ ((7 : ℝ) / 10 * (n : ℝ)) ^ (2 * m) :=
        pow_le_pow_left₀ hR_pos.le hR_ub (2 * m)
      -- Exact exponential identity for the main exponential piece:
      have hexp_main : (2 : ℝ) ^ n * ((p : ℝ) / Real.exp 1) ^ (2 * p) *
          ((7 : ℝ) / 10 * (n : ℝ)) ^ (2 * m) * ((n : ℝ) / (2 * x)) ^ (2 * m) *
          Real.exp ((n : ℝ) * C_fun x) /
          (((n : ℝ) / Real.exp 1) ^ n * ((97 : ℝ) / 100 * (n : ℝ)) ^ n) =
          Real.exp ((n : ℝ) * f_exp x μ) := by
        have hpos_lhs : 0 < (2 : ℝ) ^ n * ((p : ℝ) / Real.exp 1) ^ (2 * p) *
            ((7 : ℝ) / 10 * (n : ℝ)) ^ (2 * m) * ((n : ℝ) / (2 * x)) ^ (2 * m) *
            Real.exp ((n : ℝ) * C_fun x) /
            (((n : ℝ) / Real.exp 1) ^ n * ((97 : ℝ) / 100 * (n : ℝ)) ^ n) := by positivity
        rw [← Real.exp_log hpos_lhs]
        congr 1
        rw [Real.log_div (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_exp, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
          Real.log_pow, Real.log_pow]
        -- Simplify each log(a/b) and log(a*b)
        have hl7 : Real.log ((7 : ℝ) / 10) = Real.log 7 - Real.log 10 := Real.log_div (by norm_num) (by norm_num)
        have hl97 : Real.log ((97 : ℝ) / 100) = Real.log 97 - Real.log 100 := Real.log_div (by norm_num) (by norm_num)
        have hl_c : Real.log (2 / ((97 : ℝ) / 100 * Real.exp 1)) =
            Real.log 2 - (Real.log 97 - Real.log 100) - 1 := by
          rw [Real.log_div (by norm_num) (by positivity),
            Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp, hl97]; ring
        have hl_x : Real.log ((7 : ℝ) / 10 / (2 * x)) = Real.log 7 - Real.log 10 - Real.log (2 * x) := by
          rw [Real.log_div (by norm_num) (by positivity), hl7]
        rw [Real.log_div hp_pos.ne' (Real.exp_pos 1).ne', Real.log_exp,
          Real.log_mul (by norm_num) hn_pos.ne', hl7,
          Real.log_div hn_pos.ne' (by positivity),
          Real.log_div hn_pos.ne' (Real.exp_pos 1).ne', Real.log_exp,
          Real.log_mul (by norm_num) hn_pos.ne', hl97]
        unfold f_exp
        rw [hl_c, hl_x, h1μ, Real.log_div hp_pos.ne' hn_pos.ne']
        have hp_add : (p : ℝ) + 2 * (m : ℝ) = (n : ℝ) := by exact_mod_cast hpm
        dsimp [μ]
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
        push_cast
        field_simp [hn_ne]
        rw [← hp_add]; ring
      -- Combine all inequalities cleanly
      have hLHS_rew : (4 * (2 : ℝ) ^ n * (n : ℝ) * ((Nat.factorial (p - 1) : ℝ) ^ 2) * (1 + R / 4) /
            (Real.pi * (Nat.factorial n : ℝ) * R ^ p)) * elemSymSq d m / L_proxy =
          (2 * (n : ℝ) ^ 2 * (1 + R / 4) / (Real.pi * (Nat.factorial n : ℝ))) *
          ((2 : ℝ) ^ n * ((Nat.factorial (p - 1) : ℝ) ^ 2) * R ^ (2 * m) * elemSymSq d m /
            ((97 : ℝ) / 100 * (n : ℝ)) ^ n) := by
        dsimp [L_proxy]
        rw [div_pow, ← hRn_div]
        have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
        have hfn_ne : (Nat.factorial n : ℝ) ≠ 0 := by positivity
        have hRp_ne : R ^ p ≠ 0 := by positivity
        have hRn_ne : R ^ n ≠ 0 := by positivity
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
        have h97_ne : ((97 : ℝ) / 100 * (n : ℝ)) ^ n ≠ 0 := by positivity
        field_simp [hpi_ne, hfn_ne, hRp_ne, hRn_ne, hn_ne, h97_ne]; ring
      rw [hLHS_rew]
      have hst_n' : Real.sqrt (2 * Real.pi) * Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n ≤ (Nat.factorial n : ℝ) := by
        have h := hst_n
        rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at h
        exact h
      calc (2 * (n : ℝ) ^ 2 * (1 + R / 4) / (Real.pi * (Nat.factorial n : ℝ))) *
            ((2 : ℝ) ^ n * ((Nat.factorial (p - 1) : ℝ) ^ 2) * R ^ (2 * m) * elemSymSq d m /
              ((97 : ℝ) / 100 * (n : ℝ)) ^ n)
          ≤ (2 * (n : ℝ) ^ 2 * (1 + (7 / 40 : ℝ) * (n : ℝ)) /
              (Real.pi * (Real.sqrt (2 * Real.pi) * Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n))) *
            ((2 : ℝ) ^ n * ((Real.exp 1) ^ 2 * ((p : ℝ) / Real.exp 1) ^ (2 * p)) *
              ((7 : ℝ) / 10 * (n : ℝ)) ^ (2 * m) * (((n : ℝ) / (2 * x)) ^ (2 * m) * Real.exp ((n : ℝ) * C_fun x)) /
              ((97 : ℝ) / 100 * (n : ℝ)) ^ n) := by
            gcongr
        _ = (2 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.sqrt (n : ℝ) * (1 + (7 / 40 : ℝ) * (n : ℝ)) /
              (Real.pi * Real.sqrt (2 * Real.pi))) *
            ((2 : ℝ) ^ n * ((p : ℝ) / Real.exp 1) ^ (2 * p) *
              ((7 : ℝ) / 10 * (n : ℝ)) ^ (2 * m) * ((n : ℝ) / (2 * x)) ^ (2 * m) *
              Real.exp ((n : ℝ) * C_fun x) /
              (((n : ℝ) / Real.exp 1) ^ n * ((97 : ℝ) / 100 * (n : ℝ)) ^ n)) := by
            have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
            have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
            have hs2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
            have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := by positivity
            have hne_pow : ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := by positivity
            have h97_ne : ((97 : ℝ) / 100 * (n : ℝ)) ^ n ≠ 0 := by positivity
            field_simp [hpi_ne, hs2pi_ne, hsn_ne, hne_pow, h97_ne]
            rw [Real.sq_sqrt hn_pos.le]
        _ = (2 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.sqrt (n : ℝ) * (1 + (7 / 40 : ℝ) * (n : ℝ)) /
              (Real.pi * Real.sqrt (2 * Real.pi))) * Real.exp ((n : ℝ) * f_exp x μ) := by
            rw [hexp_main]
    have hmul_Lp := mul_le_mul_of_nonneg_right hratio hLp_pos.le
    rw [div_mul_cancel₀ _ hLp_pos.ne'] at hmul_Lp
    calc |qCoeff d m * altHalfSum (d - 2 * m) α|
        ≤ (4 * (2 : ℝ) ^ n * (n : ℝ) * ((Nat.factorial (p - 1) : ℝ) ^ 2) * (1 + R / 4) /
            (Real.pi * (Nat.factorial n : ℝ) * R ^ p)) * elemSymSq d m := hprod1
      _ ≤ (2 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.sqrt (n : ℝ) * (1 + (7 / 40 : ℝ) * (n : ℝ)) /
            (Real.pi * Real.sqrt (2 * Real.pi))) * Real.exp ((n : ℝ) * f_exp x μ) * L_proxy := hmul_Lp
      _ ≤ (2 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.sqrt (n : ℝ) * (1 + (7 / 40 : ℝ) * (n : ℝ)) /
            (Real.pi * Real.sqrt (2 * Real.pi))) * Real.exp ((n : ℝ) * -((11 : ℝ) / 50)) * L_proxy := by
          gcongr
  -- Sum over m ∈ Finset.range (d / 2 + 1) and show total prefactor * exp(-11/50 * n) ≤ 2 / 5!
  have hsum_le : |∑ m ∈ Finset.range (d / 2 + 1), qCoeff d m * altHalfSum (d - 2 * m) α| ≤
      ((d / 2 + 1 : ℕ) : ℝ) *
        ((2 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.sqrt (n : ℝ) * (1 + (7 / 40 : ℝ) * (n : ℝ)) /
          (Real.pi * Real.sqrt (2 * Real.pi))) * Real.exp ((n : ℝ) * -((11 : ℝ) / 50)) * L_proxy) := by
    calc |∑ m ∈ Finset.range (d / 2 + 1), qCoeff d m * altHalfSum (d - 2 * m) α|
        ≤ ∑ m ∈ Finset.range (d / 2 + 1), |qCoeff d m * altHalfSum (d - 2 * m) α| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ Finset.range (d / 2 + 1),
            ((2 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.sqrt (n : ℝ) * (1 + (7 / 40 : ℝ) * (n : ℝ)) /
              (Real.pi * Real.sqrt (2 * Real.pi))) * Real.exp ((n : ℝ) * -((11 : ℝ) / 50)) * L_proxy) :=
          Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine le_trans hsum_le ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hLp_pos.le
  -- Show ((d/2 + 1) * (2 e^2 n √n (1 + 7n/40)) / (π √(2π))) * exp(-11/50 * n) ≤ 2 / 5 for ALL n ≥ 64!
  have hd2_le : ((d / 2 + 1 : ℕ) : ℝ) ≤ (65 : ℝ) / 128 * (n : ℝ) := by
    have hnat : 128 * (d / 2 + 1) ≤ 65 * n := by dsimp [n]; omega
    have hR : (128 : ℝ) * ((d / 2 + 1 : ℕ) : ℝ) ≤ 65 * (n : ℝ) := by exact_mod_cast hnat
    linarith
  have h1740 : 1 + (7 / 40 : ℝ) * (n : ℝ) ≤ (1 / 64 + 7 / 40 : ℝ) * (n : ℝ) := by nlinarith
  have hconst_le : (65 : ℝ) / 128 * (1 / 64 + 7 / 40 : ℝ) *
      (2 * (Real.exp 1) ^ 2 / (Real.pi * Real.sqrt (2 * Real.pi))) ≤ (183 : ℝ) / 1000 := by
    have he : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpi : 314 / 100 < Real.pi := by linarith [Real.pi_gt_d2]
    have hs2pi : 25 / 10 < Real.sqrt (2 * Real.pi) := by
      rw [Real.lt_sqrt (by norm_num)]; linarith
    have he2 : (Real.exp 1) ^ 2 ≤ (272 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 2
    have hden : (314 / 100 : ℝ) * (25 / 10) ≤ Real.pi * Real.sqrt (2 * Real.pi) :=
      mul_le_mul hpi.le hs2pi.le (by norm_num) Real.pi_pos.le
    calc (65 : ℝ) / 128 * (1 / 64 + 7 / 40 : ℝ) *
          (2 * (Real.exp 1) ^ 2 / (Real.pi * Real.sqrt (2 * Real.pi)))
        ≤ (65 : ℝ) / 128 * (1 / 64 + 7 / 40 : ℝ) *
          (2 * (272 / 100 : ℝ) ^ 2 / ((314 / 100 : ℝ) * (25 / 10))) := by
          gcongr
      _ ≤ (183 : ℝ) / 1000 := by norm_num
  -- Now bound (1/5) * n^3 * √n * exp(-11/50 * n) ≤ 2/5 for all n ≥ 64!
  -- Write n = 64 + v (v ≥ 0): n^3 √n = 64^3 * 8 * (1 + v/64)^(7/2) ≤ 2097152 * exp((7/128)*v),
  -- preserving the full exponential decay rate 11/50 - 7/128 = 529/3200!
  let v : ℝ := (n : ℝ) - 64
  have hv0 : 0 ≤ v := by dsimp [v]; linarith
  have hn_pow_le : (n : ℝ) ^ 3 * Real.sqrt (n : ℝ) ≤ (2097152 : ℝ) * Real.exp ((7 : ℝ) / 128 * v) := by
    have h1 : (n : ℝ) / 64 = 1 + v / 64 := by dsimp [v]; ring
    have h1_exp : (n : ℝ) / 64 ≤ Real.exp (v / 64) := by
      rw [h1]; linarith [Real.add_one_le_exp (v / 64)]
    have hpow7 : ((n : ℝ) / 64) ^ 7 ≤ Real.exp ((7 : ℝ) / 64 * v) := by
      calc ((n : ℝ) / 64) ^ 7 ≤ (Real.exp (v / 64)) ^ 7 := pow_le_pow_left₀ (by positivity) h1_exp 7
        _ = Real.exp ((7 : ℕ) * (v / 64)) := by rw [Real.exp_natCast_mul]
        _ = Real.exp ((7 : ℝ) / 64 * v) := by congr 1; push_cast; ring
    have hsq_lhs : ((n : ℝ) ^ 3 * Real.sqrt (n : ℝ)) ^ 2 = (64 : ℝ) ^ 7 * ((n : ℝ) / 64) ^ 7 := by
      rw [mul_pow, ← pow_mul, Real.sq_sqrt hn_pos.le, div_pow]
      field_simp
    have hsq_rhs : ((2097152 : ℝ) * Real.exp ((7 : ℝ) / 128 * v)) ^ 2 =
        (64 : ℝ) ^ 7 * Real.exp ((7 : ℝ) / 64 * v) := by
      rw [mul_pow, ← Real.exp_natCast_mul]
      have h64 : (2097152 : ℝ) ^ 2 = (64 : ℝ) ^ 7 := by norm_num
      rw [h64]; congr 2; push_cast; ring
    have hsq_le : ((n : ℝ) ^ 3 * Real.sqrt (n : ℝ)) ^ 2 ≤
        ((2097152 : ℝ) * Real.exp ((7 : ℝ) / 128 * v)) ^ 2 := by
      rw [hsq_lhs, hsq_rhs]; gcongr
    exact le_of_sq_le_sq hsq_le (by positivity)
  have hcancel_v : Real.exp ((7 : ℝ) / 128 * v) * Real.exp ((n : ℝ) * -((11 : ℝ) / 50)) =
      Real.exp (-((352 : ℝ) / 25)) * Real.exp (-((529 : ℝ) / 3200 * ((d : ℝ) - 63))) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [v, n]; push_cast; ring
  -- exp(352 / 25) = exp(16 * (22 / 25)) ≥ (119 / 50)^16 > (183 / 1000) * 2097152 / (2 / 5)!
  have hexp_neg_le : Real.exp (-((352 : ℝ) / 25)) ≤ (((119 : ℝ) / 50) ^ 16)⁻¹ := by
    have h1 : (119 : ℝ) / 50 ≤ Real.exp ((22 : ℝ) / 25) :=
      le_trans (by norm_num) (cubic_le_exp (by norm_num : (0 : ℝ) ≤ 22 / 25))
    have h16 : ((119 : ℝ) / 50) ^ 16 ≤ Real.exp ((352 : ℝ) / 25) := by
      calc ((119 : ℝ) / 50) ^ 16 ≤ (Real.exp ((22 : ℝ) / 25)) ^ 16 := pow_le_pow_left₀ (by norm_num) h1 16
        _ = Real.exp ((16 : ℕ) * ((22 : ℝ) / 25)) := by rw [Real.exp_natCast_mul]
        _ = Real.exp ((352 : ℝ) / 25) := by congr 1; norm_num
    rw [Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr h16
  rw [← mul_assoc]
  calc ((d / 2 + 1 : ℕ) : ℝ) *
        (2 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.sqrt (n : ℝ) * (1 + (7 / 40 : ℝ) * (n : ℝ)) /
          (Real.pi * Real.sqrt (2 * Real.pi))) * Real.exp ((n : ℝ) * -((11 : ℝ) / 50))
      ≤ ((65 : ℝ) / 128 * (n : ℝ)) *
        (2 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.sqrt (n : ℝ) * ((1 / 64 + 7 / 40 : ℝ) * (n : ℝ)) /
          (Real.pi * Real.sqrt (2 * Real.pi))) * Real.exp ((n : ℝ) * -((11 : ℝ) / 50)) := by
        gcongr
    _ = ((65 : ℝ) / 128 * (1 / 64 + 7 / 40 : ℝ) *
          (2 * (Real.exp 1) ^ 2 / (Real.pi * Real.sqrt (2 * Real.pi)))) *
        ((n : ℝ) ^ 3 * Real.sqrt (n : ℝ)) * Real.exp ((n : ℝ) * -((11 : ℝ) / 50)) := by ring
    _ ≤ ((183 : ℝ) / 1000) * ((2097152 : ℝ) * Real.exp ((7 : ℝ) / 128 * v)) *
        Real.exp ((n : ℝ) * -((11 : ℝ) / 50)) := by gcongr
    _ = ((183 : ℝ) / 1000 * 2097152) *
        (Real.exp ((7 : ℝ) / 128 * v) * Real.exp ((n : ℝ) * -((11 : ℝ) / 50))) := by ring
    _ = ((183 : ℝ) / 1000 * 2097152) *
        (Real.exp (-((352 : ℝ) / 25)) * Real.exp (-((529 : ℝ) / 3200 * ((d : ℝ) - 63)))) := by rw [hcancel_v]
    _ = ((183 : ℝ) / 1000 * 2097152 * Real.exp (-((352 : ℝ) / 25))) *
        Real.exp (-((529 : ℝ) / 3200 * ((d : ℝ) - 63))) := by ring
    _ ≤ ((183 : ℝ) / 1000 * 2097152 * (((119 : ℝ) / 50) ^ 16)⁻¹) *
        Real.exp (-((529 : ℝ) / 3200 * ((d : ℝ) - 63))) := by gcongr
    _ ≤ ((2 : ℝ) / 5) * Real.exp (-((529 : ℝ) / 3200 * ((d : ℝ) - 63))) := by
        have hc : (183 : ℝ) / 1000 * 2097152 * (((119 : ℝ) / 50) ^ 16)⁻¹ ≤ (2 : ℝ) / 5 := by norm_num
        gcongr

/-- **Lemma B′ (Explicit Exponential Decay Bound on `Q_d`, ALL `d ≥ 63`, ALL `1 ≤ k ≤ d / 2`):**
`|(hStar_Q d).eval (trigPoint d k) / (1 + (trigRatio d k)^(d + 1))^(d + 1)|`
  `≤ (4 / 5) * exp(-(529 / 3200) * (d - 63)) * (1 / (d + 1)) * L₀(d, k)`. -/
theorem lemmaB_exp_upper_bound {d k : ℕ} (hd : 63 ≤ d) (hk1 : 1 ≤ k) (hk2 : k ≤ d / 2) :
    let n : ℕ := d + 1
    let r : ℝ := trigRatio d k
    let L₀ : ℝ := (Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) /
      Real.sin (Real.pi / (n : ℝ))) ^ n
    |(hStar_Q d).eval (trigPoint d k) / (1 + r ^ n) ^ n| ≤
      (4 : ℝ) / 5 * Real.exp (-((529 : ℝ) / 3200 * ((d : ℝ) - 63))) * ((1 / (n : ℝ)) * L₀) := by
  intro n r L₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have ⟨hr_pos, hr_le1⟩ := trigRatio_bounds hk1 hk2
  let h : ℝ := Real.pi / (n : ℝ)
  let α : ℝ := -(n : ℝ) * Real.log r
  let R : ℝ := Real.sqrt (Real.pi ^ 2 + α ^ 2)
  let E_d : ℝ := Real.exp (-((529 : ℝ) / 3200 * ((d : ℝ) - 63)))
  have hE_pos : 0 < E_d := Real.exp_pos _
  have hR_ub : R ≤ (7 : ℝ) / 10 * (n : ℝ) := Rk_le_seven_tenths_n hd hk1 hk2
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hgn := gn_lower_bound hd hk1 hk2
  have hmain_le : |Real.sqrt (r ^ n) * ((hStar_Q d).eval (trigPoint d k) / (1 + r ^ n) ^ n)| ≤
      (2 : ℝ) / 5 * E_d * ((2 / (n : ℝ)) * (((97 : ℝ) / 100 * (n : ℝ)) / R) ^ n) := by
    rcases lt_or_eq_of_le hr_le1 with hr_lt | hr_eq1
    · have hα_pos : 0 < α := by
        dsimp [α]; have := Real.log_neg hr_pos hr_lt; nlinarith
      have hrexp : Real.exp (-α) = r ^ n := by
        dsimp [α]
        rw [show -(-(n : ℝ) * Real.log r) = (n : ℕ) * Real.log r by ring,
          Real.exp_natCast_mul, Real.exp_log hr_pos]
      have hrexp2 : Real.exp (-α / 2) = Real.sqrt (r ^ n) := by
        rw [← hrexp, show -α = (-α / 2) + (-α / 2) by ring, Real.exp_add, ← sq,
          Real.sqrt_sq (Real.exp_pos _).le]
        congr 1; ring
      have hbound := FQ_bound_of_pos_alpha hd hα_pos hR_ub
      have hrew : trigPoint d k = -Real.exp (-α) := by
        unfold trigPoint; rw [hrexp]
      rw [hrew, ← hrexp2, ← hrexp, ← mul_div_assoc]
      exact hbound
    · -- r = 1 (so α = 0, R = π, trigPoint d k = -1): pass to limit β → 0⁺!
      have hα0 : α = 0 := by dsimp [α, r]; rw [hr_eq1, Real.log_one, mul_zero]
      have hRpi : R = Real.pi := by dsimp [R]; rw [hα0]; simp [Real.pi_pos.le]
      have hLHS_lim : Tendsto
          (fun β : ℝ => |Real.exp (-β / 2) * (hStar_Q d).eval (-Real.exp (-β)) / (1 + Real.exp (-β)) ^ n|)
          (𝓝[>] 0)
          (𝓝 |Real.sqrt (r ^ n) * ((hStar_Q d).eval (trigPoint d k) / (1 + r ^ n) ^ n)|) := by
        have hval : |Real.sqrt (r ^ n) * ((hStar_Q d).eval (trigPoint d k) / (1 + r ^ n) ^ n)| =
            |Real.exp (-(0 : ℝ) / 2) * (hStar_Q d).eval (-Real.exp (-(0 : ℝ))) / (1 + Real.exp (-(0 : ℝ))) ^ n| := by
          unfold trigPoint; dsimp [r] at hr_eq1 ⊢; rw [hr_eq1]; simp
        rw [hval]
        have hcont : ContinuousAt
            (fun β : ℝ => |Real.exp (-β / 2) * (hStar_Q d).eval (-Real.exp (-β)) / (1 + Real.exp (-β)) ^ n|) 0 := by
          have hnum : ContinuousAt (fun β : ℝ => Real.exp (-β / 2) * (hStar_Q d).eval (-Real.exp (-β))) 0 :=
            ContinuousAt.mul (by fun_prop) ((hStar_Q d).continuous.continuousAt.comp (by fun_prop))
          have hden : ContinuousAt (fun β : ℝ => (1 + Real.exp (-β)) ^ n) 0 :=
            ((continuous_const.add (Real.continuous_exp.comp continuous_neg)).pow n).continuousAt
          exact (hnum.div hden (by positivity)).abs
        exact hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hRHS_lim : Tendsto
          (fun β : ℝ => (2 : ℝ) / 5 * E_d * ((2 / (n : ℝ)) * (((97 : ℝ) / 100 * (n : ℝ)) / Real.sqrt (Real.pi ^ 2 + β ^ 2)) ^ n))
          (𝓝[>] 0)
          (𝓝 ((2 : ℝ) / 5 * E_d * ((2 / (n : ℝ)) * (((97 : ℝ) / 100 * (n : ℝ)) / R) ^ n))) := by
        rw [hRpi]
        have hcont : ContinuousAt
            (fun β : ℝ => (2 : ℝ) / 5 * E_d * ((2 / (n : ℝ)) * (((97 : ℝ) / 100 * (n : ℝ)) / Real.sqrt (Real.pi ^ 2 + β ^ 2)) ^ n)) 0 := by
          have hsq : ContinuousAt (fun β : ℝ => Real.sqrt (Real.pi ^ 2 + β ^ 2)) 0 := by fun_prop
          have hdiv : ContinuousAt (fun β : ℝ => ((97 : ℝ) / 100 * (n : ℝ)) / Real.sqrt (Real.pi ^ 2 + β ^ 2)) 0 :=
            continuousAt_const.div hsq (by positivity)
          exact (continuousAt_const.mul (continuousAt_const.mul (hdiv.pow n)))
        have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        simpa [Real.pi_pos.le] using hlim
      refine le_of_tendsto_of_tendsto hLHS_lim hRHS_lim ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with β hβ
      refine FQ_bound_of_pos_alpha hd hβ.1 ?_
      rw [Real.sqrt_le_left (by positivity)]
      have hpi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
      have hpi2 : Real.pi ^ 2 ≤ (315 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ Real.pi_pos.le hpi.le 2
      have hβ2 : β ^ 2 ≤ 1 := by nlinarith only [hβ.1, hβ.2]
      have hn64 : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 64 ≤ n)
      nlinarith only [hpi2, hβ2, hn64]
  have hgn_pow : (((97 : ℝ) / 100 * (n : ℝ)) / R) ^ n ≤ Real.sqrt (r ^ n) * L₀ := by
    have hsin_h : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi (by dsimp [h]; positivity) (by
      dsimp [h]; rw [div_lt_iff₀ hn_pos]
      have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      nlinarith only [hn1, Real.pi_pos])
    have hsin_k1 : 0 < Real.sin (((k + 1 : ℕ) : ℝ) * h) :=
      Real.sin_pos_of_pos_of_lt_pi (by dsimp [h]; positivity) (by
        dsimp [h]; rw [mul_div_assoc', div_lt_iff₀ hn_pos]
        have hk1n : ((k + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : k + 1 < n)
        nlinarith only [hk1n, Real.pi_pos])
    have hsin_k_nn : 0 ≤ Real.sin ((k : ℝ) * h) :=
      (Real.sin_pos_of_pos_of_lt_pi (by dsimp [h]; positivity) (by
        dsimp [h]; rw [mul_div_assoc', div_lt_iff₀ hn_pos]
        have hkn : (k : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : k < n)
        nlinarith only [hkn, Real.pi_pos])).le
    have hsqrt_id : Real.sqrt (Real.sin ((k : ℝ) * h) * Real.sin (((k + 1 : ℕ) : ℝ) * h)) / Real.sin h =
        Real.sqrt r * (Real.sin (((k + 1 : ℕ) : ℝ) * h) / Real.sin h) := by
      have hr_eq : r = Real.sin ((k : ℝ) * h) / Real.sin (((k + 1 : ℕ) : ℝ) * h) := by
        dsimp [r, trigRatio, h, n]; rw [mul_div_assoc, mul_div_assoc]
      rw [hr_eq, Real.sqrt_div hsin_k_nn, Real.sqrt_mul hsin_k_nn]
      have hsq : Real.sqrt (Real.sin (((k + 1 : ℕ) : ℝ) * h)) *
          Real.sqrt (Real.sin (((k + 1 : ℕ) : ℝ) * h)) = Real.sin (((k + 1 : ℕ) : ℝ) * h) :=
        Real.mul_self_sqrt hsin_k1.le
      have hsk_ne : Real.sqrt (Real.sin (((k + 1 : ℕ) : ℝ) * h)) ≠ 0 := by positivity
      have hnum_eq : Real.sqrt (Real.sin ((k : ℝ) * h)) * Real.sqrt (Real.sin (((k + 1 : ℕ) : ℝ) * h)) =
          Real.sqrt (Real.sin ((k : ℝ) * h)) / Real.sqrt (Real.sin (((k + 1 : ℕ) : ℝ) * h)) *
            Real.sin (((k + 1 : ℕ) : ℝ) * h) := by
        rw [div_mul_eq_mul_div, mul_div_assoc]
        congr 1
        rw [eq_div_iff hsk_ne, hsq]
      rw [hnum_eq, mul_div_assoc]
    have hpow := pow_le_pow_left₀ (by positivity) hgn n
    rw [show (97 : ℝ) / 100 * ((n : ℝ) / R) = ((97 : ℝ) / 100 * (n : ℝ)) / R by ring] at hpow
    rw [hsqrt_id, mul_pow, sqrt_pow_eq hr_pos.le] at hpow
    have hL0_eq : (Real.sin (((k + 1 : ℕ) : ℝ) * h) / Real.sin h) ^ n = L₀ := by
      dsimp [L₀, h]; rw [mul_div_assoc]
    rw [hL0_eq] at hpow
    exact hpow
  have hsqrt_rn_pos : 0 < Real.sqrt (r ^ n) := Real.sqrt_pos.mpr (pow_pos hr_pos n)
  rw [abs_mul, abs_of_pos hsqrt_rn_pos] at hmain_le
  have hle : Real.sqrt (r ^ n) * |(hStar_Q d).eval (trigPoint d k) / (1 + r ^ n) ^ n| ≤
      Real.sqrt (r ^ n) * ((4 : ℝ) / 5 * E_d * ((1 / (n : ℝ)) * L₀)) := by
    calc Real.sqrt (r ^ n) * |(hStar_Q d).eval (trigPoint d k) / (1 + r ^ n) ^ n|
        ≤ (2 : ℝ) / 5 * E_d * ((2 / (n : ℝ)) * (((97 : ℝ) / 100 * (n : ℝ)) / R) ^ n) := hmain_le
      _ ≤ (2 : ℝ) / 5 * E_d * ((2 / (n : ℝ)) * (Real.sqrt (r ^ n) * L₀)) := by gcongr
      _ = Real.sqrt (r ^ n) * ((4 : ℝ) / 5 * E_d * ((1 / (n : ℝ)) * L₀)) := by ring
  exact le_of_mul_le_mul_left hle hsqrt_rn_pos

/-- **Lemma B (Exponentially Small `Q_d` Bound, ALL `d ≥ 63`, ALL `1 ≤ k ≤ d / 2`):**
`|(hStar_Q d).eval (trigPoint d k) / (1 + (trigRatio d k)^(d + 1))^(d + 1)|`
  `< (1 / (d + 1)) * (sin((k + 1)π/(d + 1)) / sin(π/(d + 1)))^(d + 1)`. -/
theorem lemmaB_upper_bound {d k : ℕ} (hd : 63 ≤ d) (hk1 : 1 ≤ k) (hk2 : k ≤ d / 2) :
    let n : ℕ := d + 1
    let r : ℝ := trigRatio d k
    let L₀ : ℝ := (Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) /
      Real.sin (Real.pi / (n : ℝ))) ^ n
    |(hStar_Q d).eval (trigPoint d k) / (1 + r ^ n) ^ n| < (1 / (n : ℝ)) * L₀ := by
  intro n r L₀
  have h1 := lemmaB_exp_upper_bound hd hk1 hk2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hL0_pos : 0 < L₀ := by
    have h1s : 0 < Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
        rw [div_lt_iff₀ hn_pos]
        have hk1n : ((k + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : k + 1 < n)
        nlinarith only [hk1n, Real.pi_pos])
    have h2s : 0 < Real.sin (Real.pi / (n : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
        rw [div_lt_iff₀ hn_pos]
        have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
        nlinarith only [hn1, Real.pi_pos])
    dsimp [L₀]; positivity
  have hE_le1 : Real.exp (-((529 : ℝ) / 3200 * ((d : ℝ) - 63))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hdR : (63 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith only [hdR]
  have hpos : 0 < (1 / (n : ℝ)) * L₀ := by positivity
  calc |(hStar_Q d).eval (trigPoint d k) / (1 + r ^ n) ^ n|
      ≤ (4 : ℝ) / 5 * Real.exp (-((529 : ℝ) / 3200 * ((d : ℝ) - 63))) * ((1 / (n : ℝ)) * L₀) := h1
    _ ≤ (4 : ℝ) / 5 * 1 * ((1 / (n : ℝ)) * L₀) := by gcongr
    _ < (1 / (n : ℝ)) * L₀ := by linarith only [hpos]

/-! ## 6. Main Asymptotic Theorem (`ALL d ≥ 63`) -/

/-- Exact alternating signs of BOTH `hStar_T d` and `hStar_Ray d` at `trigPoint d k` for ALL `d ≥ 63`. -/
theorem asymptotic_signs_T_and_Ray {d k : ℕ} (hd : 63 ≤ d) (hk1 : 1 ≤ k) (hk2 : k ≤ d / 2) :
    0 < (-1 : ℝ) ^ k * (hStar_T d).eval (trigPoint d k) ∧
    0 < (-1 : ℝ) ^ k * (hStar_Ray d).eval (trigPoint d k) := by
  let n : ℕ := d + 1
  let r : ℝ := trigRatio d k
  have ⟨hr_pos, _⟩ := trigRatio_bounds hk1 hk2
  have hden_pos : 0 < (1 + r ^ n) ^ n := by positivity
  have hA := lemmaA_lower_bound hd hk1 hk2
  have hB := lemmaB_upper_bound hd hk1 hk2
  have hT_div : 0 < (-1 : ℝ) ^ k * ((hStar_T d).eval (trigPoint d k) / (1 + r ^ n) ^ n) := by
    have hL0_nn : 0 ≤ (1 / (n : ℝ)) * (Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) /
        Real.sin (Real.pi / (n : ℝ))) ^ n := by
      have h1 : 0 ≤ Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by
          rw [div_le_iff₀ (by positivity)]
          have : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ n)
          nlinarith [Real.pi_pos])
      have h2 : 0 ≤ Real.sin (Real.pi / (n : ℝ)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by
          rw [div_le_iff₀ (by positivity)]
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          nlinarith [Real.pi_pos])
      positivity
    linarith
  have hQ_le : (-1 : ℝ) ^ k * ((hStar_Q d).eval (trigPoint d k) / (1 + r ^ n) ^ n) ≤
      |(hStar_Q d).eval (trigPoint d k) / (1 + r ^ n) ^ n| := by
    calc (-1 : ℝ) ^ k * ((hStar_Q d).eval (trigPoint d k) / (1 + r ^ n) ^ n)
        ≤ |(-1 : ℝ) ^ k * ((hStar_Q d).eval (trigPoint d k) / (1 + r ^ n) ^ n)| := le_abs_self _
      _ = |(hStar_Q d).eval (trigPoint d k) / (1 + r ^ n) ^ n| := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hR_div : 0 < (-1 : ℝ) ^ k * (((hStar_T d).eval (trigPoint d k) -
      (hStar_Q d).eval (trigPoint d k)) / (1 + r ^ n) ^ n) := by
    rw [sub_div, mul_sub]; linarith
  refine ⟨?_, ?_⟩
  · have hmul := mul_pos hT_div hden_pos
    rw [mul_div_assoc', div_mul_cancel₀ _ hden_pos.ne'] at hmul
    exact hmul
  · have hmul := mul_pos hR_div hden_pos
    rw [mul_div_assoc', div_mul_cancel₀ _ hden_pos.ne'] at hmul
    simpa [hStar_Ray, Polynomial.eval_sub] using hmul

/-- **Main Asymptotic Theorem (ALL `d ≥ 63`):**
For EVERY integer `d ≥ 63`:
1. For ALL `lam ≥ 1`, `hStar_pencil d lam` has `d` distinct strictly negative real roots
   and is strictly `γ`-positive;
2. `hStar_Sigma d` has `d` distinct strictly negative real roots and is strictly `γ`-positive;
3. `hStar_RayReduced d` has `d - 2` distinct strictly negative real roots and is strictly `γ`-positive. -/
theorem main_asymptotic_all_d_ge_63 {d : ℕ} (hd : 63 ≤ d) :
    (∀ lam : ℝ, 1 ≤ lam →
      HasDistinctNegRealRoots d (hStar_pencil d lam) ∧ IsStrictlyGammaPositive d (hStar_pencil d lam)) ∧
    (HasDistinctNegRealRoots d (hStar_Sigma d) ∧ IsStrictlyGammaPositive d (hStar_Sigma d)) ∧
    (HasDistinctNegRealRoots (d - 2) (hStar_RayReduced d) ∧ IsStrictlyGammaPositive (d - 2) (hStar_RayReduced d)) := by
  let pts : Fin (d / 2 + 1) → ℝ := fun k => trigPoint d k.1
  have hpts0 : pts 0 ≤ 0 := by
    dsimp [pts, trigPoint, trigRatio]; simp
  have hpts_ge : ∀ k : Fin (d / 2 + 1), -1 ≤ pts k := by
    intro k
    dsimp [pts, trigPoint]
    rcases Nat.eq_zero_or_pos k.1 with h0 | hpos
    · rw [h0]; unfold trigRatio; simp
    · have ⟨hr0, hr1⟩ := trigRatio_bounds hpos (Nat.lt_succ_iff.mp k.2)
      have hpow : (trigRatio d k.1) ^ (d + 1) ≤ 1 := by
        simpa using pow_le_pow_left₀ hr0.le hr1 (d + 1)
      linarith
  have hpts_anti : StrictAnti pts := by
    intro a b hab
    dsimp [pts, trigPoint]
    have hlt := trigRatio_strictMono (d := d) hab (Nat.lt_succ_iff.mp b.2)
    have ha_nn : 0 ≤ trigRatio d a.1 := by
      rcases Nat.eq_zero_or_pos a.1 with h0 | hpos
      · rw [h0]; unfold trigRatio; simp
      · exact (trigRatio_bounds hpos (Nat.lt_succ_iff.mp a.2)).1.le
    have hpow : (trigRatio d a.1) ^ (d + 1) < (trigRatio d b.1) ^ (d + 1) :=
      pow_lt_pow_left₀ hlt ha_nn (Nat.succ_ne_zero d)
    linarith
  have hpencil : ∀ lam : ℝ, 1 ≤ lam →
      HasDistinctNegRealRoots d (hStar_pencil d lam) ∧ IsStrictlyGammaPositive d (hStar_pencil d lam) := by
    intro lam hlam
    refine real_rooted_and_gamma_pos_of_palindromic_IVT (by omega)
      (hStar_pencil_palindromic d lam) ?_ pts hpts0 hpts_ge hpts_anti ?_
    · rw [← Polynomial.coeff_zero_eq_eval_zero, hStar_pencil_coeff_zero]; norm_num
    · intro k
      rcases Nat.eq_zero_or_pos k.1 with h0 | hpos
      · have hk0 : pts k = 0 := by dsimp [pts, trigPoint, trigRatio]; rw [h0]; simp
        rw [h0, hk0, pow_zero, one_mul, ← Polynomial.coeff_zero_eq_eval_zero, hStar_pencil_coeff_zero]
        norm_num
      · have ⟨hT, hR⟩ := asymptotic_signs_T_and_Ray hd hpos (Nat.lt_succ_iff.mp k.2)
        have hdecomp : (hStar_pencil d lam).eval (pts k) =
            (hStar_T d).eval (pts k) + (lam - 1) * (hStar_Ray d).eval (pts k) := by
          unfold hStar_pencil hStar_Ray
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub]
          ring
        rw [hdecomp, mul_add, ← mul_assoc, mul_comm ((-1 : ℝ) ^ k.1) (lam - 1), mul_assoc]
        have h2 : 0 ≤ (lam - 1) * ((-1 : ℝ) ^ k.1 * (hStar_Ray d).eval (pts k)) :=
          mul_nonneg (by linarith) hR.le
        linarith
  have hSigma : HasDistinctNegRealRoots d (hStar_Sigma d) ∧ IsStrictlyGammaPositive d (hStar_Sigma d) := by
    rw [hStar_Sigma_eq_pencil_two]
    exact hpencil 2 (by norm_num)
  have hRay : HasDistinctNegRealRoots (d - 2) (hStar_RayReduced d) ∧
      IsStrictlyGammaPositive (d - 2) (hStar_RayReduced d) := by
    -- Evaluate hStar_RayReduced at u_j = trigPoint d (j + 1) < 0 for j = 0 .. (d - 2) / 2!
    let u : Fin ((d - 2) / 2 + 1) → ℝ := fun j => trigPoint d (j.1 + 1)
    have hu_neg : ∀ j : Fin ((d - 2) / 2 + 1), u j < 0 := by
      intro j; dsimp [u, trigPoint]
      have ⟨hr0, _⟩ := trigRatio_bounds (d := d) (k := j.1 + 1) (by omega) (by have := j.2; omega)
      have := pow_pos hr0 (d + 1)
      linarith
    have hu0 : u 0 ≤ 0 := (hu_neg 0).le
    have hu_ge : ∀ j : Fin ((d - 2) / 2 + 1), -1 ≤ u j := by
      intro j
      exact hpts_ge ⟨j.1 + 1, by have := j.2; omega⟩
    have hu_anti : StrictAnti u := by
      intro a b hab
      exact hpts_anti (a := ⟨a.1 + 1, by have := a.2; omega⟩)
        (b := ⟨b.1 + 1, by have := b.2; omega⟩) (Nat.add_lt_add_right hab 1)
    -- Show (hStar_RayReduced d).eval 0 > 0 via T_lattice(d, 1) strictly larger than Q_lattice(d, 1)!
    have hRred0 : 0 < (hStar_RayReduced d).eval 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero]
      unfold hStar_RayReduced
      change 0 < (Polynomial.lcoeff ℝ 0) _
      rw [map_sum]
      have hterm0 : ∀ k : ℕ, (Polynomial.lcoeff ℝ 0)
          (Polynomial.C ((hStarCoeff_int d (fun t => (L_T d t : ℤ)) (k + 1) -
            hStarCoeff_int d (L_Q_int d) (k + 1) : ℤ) : ℝ) * Polynomial.X ^ k) =
          if 0 = k then ((hStarCoeff_int d (fun t => (L_T d t : ℤ)) (k + 1) -
            hStarCoeff_int d (L_Q_int d) (k + 1) : ℤ) : ℝ) else 0 := fun k =>
        Polynomial.coeff_C_mul_X_pow _ _ _
      simp_rw [hterm0]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by omega))]
      -- hStarCoeff_int d L 1 = L 1 - (d + 1) * L 0, so difference = L_T d 1 - L_Q_int d 1!
      have hdiff1 : hStarCoeff_int d (fun t => (L_T d t : ℤ)) 1 - hStarCoeff_int d (L_Q_int d) 1 =
          (L_T d 1 : ℤ) - L_Q_int d 1 := by
        unfold hStarCoeff_int
        rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
        have hT0 : (L_T d 0 : ℤ) = 1 := by simp [L_T]
        have hQ0 : L_Q_int d 0 = 1 := by
          have := Q_lattice_card d 0
          have hcard : (Q_lattice d 0).card = 1 := by
            have hT : (T_lattice d 0).card = 1 := by rw [T_lattice_card]; simp [L_T]
            have heq : Q_lattice d 0 = T_lattice d 0 := by
              ext x; simp only [Q_lattice, Finset.mem_filter, and_iff_left_iff_imp]
              intro hx i
              have hxsum : ∑ j, x j = 0 := by
                have := (Finset.mem_filter.mp hx).2; simpa using this
              have hxi : x i = 0 := Nat.eq_zero_of_le_zero (by
                calc x i ≤ ∑ j : Fin (d + 1), x j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                  _ = 0 := hxsum)
              omega
            rw [heq, hT]
          rw [← this, hcard]; norm_num
        simp [hT0, hQ0]
      rw [hdiff1, ← T_lattice_card d 1, ← Q_lattice_card d 1]
      have hss : Q_lattice d 1 ⊂ T_lattice d 1 := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, ?_⟩
        intro heq
        let e0 : Fin (d + 1) → ℕ := fun i => if i = 0 then d + 1 else 0
        have he0_T : e0 ∈ T_lattice d 1 := by
          unfold T_lattice
          rw [Finset.mem_filter]
          refine ⟨Fintype.mem_piFinset.mpr (fun i => Finset.mem_range.mpr (by dsimp [e0]; split_ifs <;> omega)), ?_⟩
          simp [e0]
        have he0_Q : e0 ∈ Q_lattice d 1 := heq ▸ he0_T
        have hle2 : e0 0 ≤ 2 * 1 := (Finset.mem_filter.mp he0_Q).2 0
        dsimp [e0] at hle2; simp at hle2; omega
      have hlt_card : (Q_lattice d 1).card < (T_lattice d 1).card := Finset.card_lt_card hss
      have hlt_int : ((Q_lattice d 1).card : ℤ) < ((T_lattice d 1).card : ℤ) := by exact_mod_cast hlt_card
      have hpos_int : (0 : ℤ) < ((T_lattice d 1).card : ℤ) - ((Q_lattice d 1).card : ℤ) := by omega
      exact_mod_cast hpos_int
    refine real_rooted_and_gamma_pos_of_palindromic_IVT (by omega)
      (hStar_RayReduced_palindromic (by omega)) hRred0 u hu0 hu_ge hu_anti ?_
    intro j
    have hR := (asymptotic_signs_T_and_Ray hd (k := j.1 + 1) (by omega) (by have := j.2; omega)).2
    have hfac := congrArg (fun P => P.eval (u j)) (hStar_Ray_eq_X_mul_reduced (d := d) (by omega))
    simp only [Polynomial.eval_mul, Polynomial.eval_X] at hfac
    have hneg_u : 0 < -(u j) := neg_pos.mpr (hu_neg j)
    have hrew : (-1 : ℝ) ^ (j.1 + 1) * (hStar_Ray d).eval (u j) =
        (-(u j)) * ((-1 : ℝ) ^ j.1 * (hStar_RayReduced d).eval (u j)) := by
      rw [hfac, pow_succ]; ring
    rw [hrew] at hR
    exact pos_of_mul_pos_right hR hneg_u.le
  exact ⟨hpencil, hSigma, hRay⟩

end StellatedTower.Ehrhart
