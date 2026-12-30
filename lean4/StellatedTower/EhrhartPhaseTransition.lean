import StellatedTower.EhrhartDefs
import StellatedTower.EhrhartGeometry
import StellatedTower.EhrhartCentered
import StellatedTower.EhrhartLemmaA
import StellatedTower.EhrhartLemmaB
import StellatedTower.EhrhartFiniteBase
import Mathlib.Tactic

/-!
# StellatedTower.EhrhartPhaseTransition — ADOMAH v3.1 Two-Sided Asymptotic Signature Phase Transition

This module proves the four formal pillars of ADOMAH v3.1:
1. **`lemmaB_exponential_decay`:** Explicit exponential dominance bound for ALL `d ≥ 63` and
   ALL `1 ≤ k ≤ d / 2`:
   `0 < (-1)^k h*(T_+^(d); z_k)` and `|h*(Q_d; z_k)| ≤ (4 / 5) * exp(-(529 / 3200) * (d - 63)) * |h*(T_+^(d); z_k)|`.
2. **`volume_ratio_decay`:** Exact volume evaluations `h*(T_+^(d); 1) = (d + 1)^d`,
   `h*(Q_d; 1) = d! * q_{d,0}`, and explicit Stirling exponential decay for ALL `d ≥ 1`:
   `h*(Q_d; 1) / h*(T_+^(d); 1) ≤ (4 / π) * √(d + 1) * (2 / e)^d → 0`.
3. **`gamma_top_sign_from_root_signature`:** For EVERY `d ≥ 2` and EVERY palindromic `P : Polynomial ℝ`
   of degree `d` with `0 < P.eval 0` and mixed root signature `(d - 2, 2, 0)` (`HasMixedRootSignature d P`),
   `P` has a strictly negative top `γ`-coefficient (`HasNegativeTopGamma d P`, valid for BOTH even and odd `d`).
4. **`two_sided_asymptotic_phase_transition`:**
   - For EVERY `λ > 0`, `∃ d₀ ≥ 1, ∀ d ≥ d₀`: `h*_λ` has `d` distinct strictly negative real roots
     (signature `(d, 0, 0)`) and is strictly `γ`-positive.
   - For EVERY `λ < 0`, `∃ d₁ ≥ 2, ∀ d ≥ d₁`: `h*_λ` has `d` distinct real roots with mixed signature
     `(d - 2, 2, 0)` (`d - 2` negative + reciprocal positive pair `u ∈ (0, 1), u⁻¹ > 1`) and strictly
     negative top `γ`-coefficient `γ_{⌊d/2⌋} < 0`.
-/

namespace StellatedTower.Ehrhart

open scoped BigOperators
open Filter Topology

/-! ## 1. Task 1: Explicit Exponential Dominance Bound (`lemmaB_exponential_decay`) -/

/-- **Lemma B′ (Quantitative Dominance Ratio, ALL `d ≥ 63`, ALL `1 ≤ k ≤ d / 2`):**
At every canonical trigonometric test point `z_k = trigPoint d k`:
1. `0 < (-1)^k * (hStar_T d).eval z_k`, and
2. `|(hStar_Q d).eval z_k| ≤ (4 / 5) * exp(-(529 / 3200) * (d - 63)) * |((hStar_T d).eval z_k)|`. -/
theorem lemmaB_exponential_decay {d k : ℕ} (hd : 63 ≤ d) (hk1 : 1 ≤ k) (hk2 : k ≤ d / 2) :
    0 < (-1 : ℝ) ^ k * (hStar_T d).eval (trigPoint d k) ∧
    |(hStar_Q d).eval (trigPoint d k)| ≤
      (4 : ℝ) / 5 * Real.exp (-((529 : ℝ) / 3200 * ((d : ℝ) - 63))) *
        |(hStar_T d).eval (trigPoint d k)| := by
  let n : ℕ := d + 1
  let r : ℝ := trigRatio d k
  let L₀ : ℝ := (Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) /
    Real.sin (Real.pi / (n : ℝ))) ^ n
  have ⟨hr_pos, _⟩ := trigRatio_bounds hk1 hk2
  have hden_pos : 0 < (1 + r ^ n) ^ n := by positivity
  have hA := lemmaA_lower_bound hd hk1 hk2
  have hB := lemmaB_exp_upper_bound hd hk1 hk2
  have hL0_pos : 0 < (1 / (n : ℝ)) * L₀ := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h1 : 0 < Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
        rw [div_lt_iff₀ hn_pos]
        have hk1n : ((k + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : k + 1 < n)
        nlinarith only [hk1n, Real.pi_pos])
    have h2 : 0 < Real.sin (Real.pi / (n : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
        rw [div_lt_iff₀ hn_pos]
        have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
        nlinarith only [hn1, Real.pi_pos])
    dsimp [L₀]; positivity
  have hT_div_pos : 0 < (-1 : ℝ) ^ k * ((hStar_T d).eval (trigPoint d k) / (1 + r ^ n) ^ n) :=
    lt_trans hL0_pos hA
  have hT_pos : 0 < (-1 : ℝ) ^ k * (hStar_T d).eval (trigPoint d k) := by
    have hmul := mul_pos hT_div_pos hden_pos
    rw [mul_div_assoc', div_mul_cancel₀ _ hden_pos.ne'] at hmul
    exact hmul
  have hT_abs_div : |(hStar_T d).eval (trigPoint d k) / (1 + r ^ n) ^ n| =
      (-1 : ℝ) ^ k * ((hStar_T d).eval (trigPoint d k) / (1 + r ^ n) ^ n) := by
    rw [← abs_of_pos hT_div_pos, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hdiv_le : |(hStar_Q d).eval (trigPoint d k) / (1 + r ^ n) ^ n| ≤
      (4 : ℝ) / 5 * Real.exp (-((529 : ℝ) / 3200 * ((d : ℝ) - 63))) *
        |(hStar_T d).eval (trigPoint d k) / (1 + r ^ n) ^ n| := by
    rw [hT_abs_div]
    exact le_trans hB (mul_le_mul_of_nonneg_left hA.le (by positivity))
  refine ⟨hT_pos, ?_⟩
  rw [abs_div, abs_div, abs_of_pos hden_pos] at hdiv_le
  have hmul := mul_le_mul_of_nonneg_right hdiv_le hden_pos.le
  rw [div_mul_cancel₀ _ hden_pos.ne', mul_div_assoc', div_mul_cancel₀ _ hden_pos.ne'] at hmul
  exact hmul

/-- The explicit decay factor `(4 / 5) * exp(-(529 / 3200) * (d - 63))` tends to `0` as `d → ∞`. -/
lemma lemmaB_decay_tendsto_zero :
    Tendsto (fun d : ℕ => (4 : ℝ) / 5 * Real.exp (-((529 : ℝ) / 3200 * ((d : ℝ) - 63))))
      atTop (𝓝 0) := by
  have hlin : Tendsto (fun d : ℕ => -((529 : ℝ) / 3200 * ((d : ℝ) - 63))) atTop atBot := by
    have h1 : Tendsto (fun d : ℕ => (d : ℝ) - 63) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h2 : Tendsto (fun d : ℕ => (529 : ℝ) / 3200 * ((d : ℝ) - 63)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) h1
    exact tendsto_neg_atTop_atBot.comp h2
  have hexp : Tendsto (fun d : ℕ => Real.exp (-((529 : ℝ) / 3200 * ((d : ℝ) - 63)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  simpa using hexp.const_mul ((4 : ℝ) / 5)

/-! ## 2. Task 2: Exact Volume Evaluations & Exponential Decay (`volume_ratio_decay`) -/

/-- Alternating partial sum of binomial coefficients:
`∑_{j=0}^m (-1)^j C(d + 1, j) = (-1)^m C(d, m)` for all `m ≤ d`. -/
private lemma sum_alt_choose_succ (d : ℕ) :
    ∀ m ≤ d,
      ∑ j ∈ Finset.range (m + 1), ((-1 : ℝ) ^ j) * (Nat.choose (d + 1) j : ℝ) =
        ((-1 : ℝ) ^ m) * (Nat.choose d m : ℝ)
  | 0, _ => by simp
  | m + 1, hm => by
      rw [Finset.sum_range_succ, sum_alt_choose_succ d m (by omega),
        Nat.choose_succ_succ d m, Nat.cast_add, pow_succ]
      ring

/-- Forward difference of a polynomial `P` of degree `≤ m`:
`∑_{i=0}^m (-1)^(m - i) C(m, i) P(x + i) = m! * P.coeff m`. -/
private lemma forward_diff_poly : ∀ (m : ℕ) (P : Polynomial ℝ), P.natDegree ≤ m → ∀ x : ℝ,
    ∑ i ∈ Finset.range (m + 1), ((-1 : ℝ) ^ (m - i)) * (Nat.choose m i : ℝ) * P.eval (x + (i : ℝ)) =
      (Nat.factorial m : ℝ) * P.coeff m
  | 0, P, hdeg, x => by
      have hC := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
      conv_lhs => rw [hC]
      simp
  | m + 1, P, hdeg, x => by
      let Q : Polynomial ℝ := P.comp (Polynomial.X + 1) - P
      have hQ_eval : ∀ y : ℝ, Q.eval y = P.eval (y + 1) - P.eval y := fun y => by
        dsimp [Q]; simp [Polynomial.eval_comp]
      have hQ_coeff : ∀ k : ℕ, k ≥ m + 1 → Q.coeff k = 0 := by
        intro k hk
        change (P.comp (Polynomial.X + 1) - P).coeff k = 0
        rw [Polynomial.coeff_sub]
        have hPsum : P = ∑ j ∈ Finset.range (m + 2), Polynomial.C (P.coeff j) * Polynomial.X ^ j :=
          Polynomial.as_sum_range_C_mul_X_pow' P (Nat.lt_succ_of_le hdeg)
        have hcomp : P.comp (Polynomial.X + 1) =
            ∑ j ∈ Finset.range (m + 2), Polynomial.C (P.coeff j) * (Polynomial.X + 1) ^ j := by
          conv_lhs => rw [hPsum]
          change (Polynomial.compRingHom (Polynomial.X + 1)) _ = _
          rw [map_sum]
          refine Finset.sum_congr rfl (fun j _ => by simp)
        rw [hcomp]
        change (Polynomial.lcoeff ℝ k) _ - P.coeff k = 0
        rw [map_sum]
        have hterm : ∀ j ∈ Finset.range (m + 2),
            (Polynomial.lcoeff ℝ k) (Polynomial.C (P.coeff j) * (Polynomial.X + 1) ^ j) =
              if j = k then P.coeff k else 0 := by
          intro j hj
          have hjle : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          change (Polynomial.C (P.coeff j) * (Polynomial.X + 1) ^ j).coeff k = _
          rw [Polynomial.coeff_C_mul]
          by_cases hjk : j = k
          · subst hjk
            have hX1 : (Polynomial.X + 1 : Polynomial ℝ) = Polynomial.X + Polynomial.C 1 := by simp
            have hmon : ((Polynomial.X + 1 : Polynomial ℝ) ^ j).Monic := by
              rw [hX1]; exact (Polynomial.monic_X_add_C 1).pow j
            have hd : ((Polynomial.X + 1 : Polynomial ℝ) ^ j).natDegree = j := by
              rw [hX1, Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
            have hcj : ((Polynomial.X + 1 : Polynomial ℝ) ^ j).coeff j = 1 := by
              have h := hmon.leadingCoeff; rw [Polynomial.leadingCoeff, hd] at h; exact h
            rw [hcj, mul_one]; simp
          · have hlt : j < k := by omega
            have hX1 : (Polynomial.X + 1 : Polynomial ℝ) = Polynomial.X + Polynomial.C 1 := by simp
            have hdeg_lt : ((Polynomial.X + 1 : Polynomial ℝ) ^ j).natDegree < k := by
              rw [hX1, Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]; exact hlt
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero]; simp [hjk]
        rw [Finset.sum_congr rfl hterm]
        by_cases hkm : k = m + 1
        · subst hkm
          rw [Finset.sum_ite_eq']; simp [Finset.mem_range.mpr (by omega : m + 1 < m + 2)]
        · have hnot : k ∉ Finset.range (m + 2) := by simp only [Finset.mem_range]; omega
          rw [Finset.sum_ite_eq']; simp [hnot, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k)]
      have hQ_deg : Q.natDegree ≤ m := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => hQ_coeff k hk)
      have hQ_lead : Q.coeff m = ((m + 1 : ℕ) : ℝ) * P.coeff (m + 1) := by
        change (P.comp (Polynomial.X + 1) - P).coeff m = ((m + 1 : ℕ) : ℝ) * P.coeff (m + 1)
        rw [Polynomial.coeff_sub]
        have hPsum : P = ∑ j ∈ Finset.range (m + 2), Polynomial.C (P.coeff j) * Polynomial.X ^ j :=
          Polynomial.as_sum_range_C_mul_X_pow' P (Nat.lt_succ_of_le hdeg)
        have hcomp : P.comp (Polynomial.X + 1) =
            ∑ j ∈ Finset.range (m + 2), Polynomial.C (P.coeff j) * (Polynomial.X + 1) ^ j := by
          conv_lhs => rw [hPsum]
          change (Polynomial.compRingHom (Polynomial.X + 1)) _ = _
          rw [map_sum]
          refine Finset.sum_congr rfl (fun j _ => by simp)
        rw [hcomp]
        change (Polynomial.lcoeff ℝ m) _ - P.coeff m = _
        rw [map_sum, Finset.sum_range_succ, Finset.sum_range_succ]
        have hlow : ∑ j ∈ Finset.range m,
            (Polynomial.lcoeff ℝ m) (Polynomial.C (P.coeff j) * (Polynomial.X + 1) ^ j) = 0 := by
          refine Finset.sum_eq_zero (fun j hj => ?_)
          have hjlt : j < m := Finset.mem_range.mp hj
          change (Polynomial.C (P.coeff j) * (Polynomial.X + 1) ^ j).coeff m = 0
          have hcz : ((Polynomial.X + 1 : Polynomial ℝ) ^ j).coeff m = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by
              have hX1 : (Polynomial.X + 1 : Polynomial ℝ) = Polynomial.X + Polynomial.C 1 := by simp
              rw [hX1, Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]; exact hjlt)
          rw [Polynomial.coeff_C_mul, hcz, mul_zero]
        have hm_term : (Polynomial.lcoeff ℝ m) (Polynomial.C (P.coeff m) * (Polynomial.X + 1) ^ m) =
            P.coeff m := by
          change (Polynomial.C (P.coeff m) * (Polynomial.X + 1) ^ m).coeff m = P.coeff m
          rw [Polynomial.coeff_C_mul]
          have hX1 : (Polynomial.X + 1 : Polynomial ℝ) = Polynomial.X + Polynomial.C 1 := by simp
          have hmon : ((Polynomial.X + 1 : Polynomial ℝ) ^ m).Monic := by
            rw [hX1]; exact (Polynomial.monic_X_add_C 1).pow m
          have hd : ((Polynomial.X + 1 : Polynomial ℝ) ^ m).natDegree = m := by
            rw [hX1, Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
          have hcm : ((Polynomial.X + 1 : Polynomial ℝ) ^ m).coeff m = 1 := by
            have h := hmon.leadingCoeff; rw [Polynomial.leadingCoeff, hd] at h; exact h
          rw [hcm, mul_one]
        have hm1_term : (Polynomial.lcoeff ℝ m) (Polynomial.C (P.coeff (m + 1)) * (Polynomial.X + 1) ^ (m + 1)) =
            ((m + 1 : ℕ) : ℝ) * P.coeff (m + 1) := by
          change (Polynomial.C (P.coeff (m + 1)) * (Polynomial.X + 1) ^ (m + 1)).coeff m = _
          rw [Polynomial.coeff_C_mul, add_pow]
          have hbm : (∑ r ∈ Finset.range (m + 2), Polynomial.X ^ r * (1 : Polynomial ℝ) ^ (m + 1 - r) *
              (((m + 1).choose r : ℕ) : Polynomial ℝ)).coeff m = ((m + 1 : ℕ) : ℝ) := by
            change (Polynomial.lcoeff ℝ m) _ = _
            rw [map_sum]
            have ht : ∀ r : ℕ, (Polynomial.lcoeff ℝ m)
                (Polynomial.X ^ r * (1 : Polynomial ℝ) ^ (m + 1 - r) * (((m + 1).choose r : ℕ) : Polynomial ℝ)) =
                if m = r then ((m + 1).choose r : ℝ) else 0 := fun r => by
              simp only [one_pow, mul_one, ← map_natCast Polynomial.C]
              change (Polynomial.X ^ r * Polynomial.C (((m + 1).choose r : ℕ) : ℝ)).coeff m = _
              rw [mul_comm, Polynomial.coeff_C_mul_X_pow]
            simp_rw [ht]
            rw [Finset.sum_ite_eq]; simp only [Finset.mem_range.mpr (by omega : m < m + 2), ite_true]
            rw [Nat.choose_succ_self_right]
          rw [hbm, mul_comm]
        rw [hlow, hm_term, hm1_term]; ring
      -- Split ∑_{i=0}^{m+1} (-1)^{m+1-i} C(m+1, i) P(x + i) = ∑_{i=0}^m (-1)^{m-i} C(m, i) Q(x + i)
      have hsplit : ∑ i ∈ Finset.range (m + 2),
          ((-1 : ℝ) ^ (m + 1 - i)) * (Nat.choose (m + 1) i : ℝ) * P.eval (x + (i : ℝ)) =
          ∑ i ∈ Finset.range (m + 1),
            ((-1 : ℝ) ^ (m - i)) * (Nat.choose m i : ℝ) * Q.eval (x + (i : ℝ)) := by
        have hS1 : ∑ i ∈ Finset.range (m + 1),
            ((-1 : ℝ) ^ (m - i)) * (Nat.choose m i : ℝ) * P.eval (x + (i : ℝ) + 1) =
            ∑ i ∈ Finset.range (m + 1),
              ((-1 : ℝ) ^ (m + 1 - (i + 1))) * (Nat.choose m i : ℝ) * P.eval (x + ((i + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have : m + 1 - (i + 1) = m - i := by omega
          rw [this]; push_cast; ring
        have hQsum : ∑ i ∈ Finset.range (m + 1),
            ((-1 : ℝ) ^ (m - i)) * (Nat.choose m i : ℝ) * Q.eval (x + (i : ℝ)) =
            (∑ i ∈ Finset.range (m + 1),
              ((-1 : ℝ) ^ (m + 1 - (i + 1))) * (Nat.choose m i : ℝ) * P.eval (x + ((i + 1 : ℕ) : ℝ))) -
            (∑ i ∈ Finset.range (m + 1),
              ((-1 : ℝ) ^ (m - i)) * (Nat.choose m i : ℝ) * P.eval (x + (i : ℝ))) := by
          simp_rw [hQ_eval, mul_sub, Finset.sum_sub_distrib, hS1]
        rw [hQsum]
        rw [Finset.sum_range_succ' (fun i => ((-1 : ℝ) ^ (m + 1 - i)) * (Nat.choose (m + 1) i : ℝ) * P.eval (x + (i : ℝ))) (m + 1)]
        rw [Finset.sum_range_succ (fun i => ((-1 : ℝ) ^ (m + 1 - (i + 1))) * (Nat.choose m i : ℝ) * P.eval (x + ((i + 1 : ℕ) : ℝ))) m]
        rw [Finset.sum_range_succ' (fun i => ((-1 : ℝ) ^ (m - i)) * (Nat.choose m i : ℝ) * P.eval (x + (i : ℝ))) m]
        rw [Finset.sum_range_succ (fun i => ((-1 : ℝ) ^ (m + 1 - (i + 1))) * (Nat.choose (m + 1) (i + 1) : ℝ) * P.eval (x + ((i + 1 : ℕ) : ℝ))) m]
        have hmid : ∑ k ∈ Finset.range m,
            ((-1 : ℝ) ^ (m + 1 - (k + 1))) * (Nat.choose (m + 1) (k + 1) : ℝ) * P.eval (x + ((k + 1 : ℕ) : ℝ)) =
            (∑ k ∈ Finset.range m,
              ((-1 : ℝ) ^ (m + 1 - (k + 1))) * (Nat.choose m k : ℝ) * P.eval (x + ((k + 1 : ℕ) : ℝ))) -
            (∑ k ∈ Finset.range m,
              ((-1 : ℝ) ^ (m - (k + 1))) * (Nat.choose m (k + 1) : ℝ) * P.eval (x + ((k + 1 : ℕ) : ℝ))) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun k hk => ?_)
          have hklt : k < m := Finset.mem_range.mp hk
          rw [Nat.choose_succ_succ m k, Nat.cast_add]
          have hpow : (-1 : ℝ) ^ (m + 1 - (k + 1)) = -((-1 : ℝ) ^ (m - (k + 1))) := by
            have : m + 1 - (k + 1) = (m - (k + 1)) + 1 := by omega
            rw [this, pow_succ]; ring
          rw [hpow]; ring
        rw [hmid]
        simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, mul_one,
          Nat.sub_zero, Nat.sub_self, pow_zero, one_mul, Nat.cast_zero]
        have hpow0 : (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) := by rw [pow_succ]; ring
        rw [hpow0]; ring
      rw [hsplit, forward_diff_poly m Q hQ_deg x, hQ_lead, Nat.factorial_succ, Nat.cast_mul]
      ring

/-- Master volume identity: for any degree-`≤ d` polynomial `P` matching `L : ℕ → ℤ` on `ℕ`,
`(hStarPoly_R d L).eval 1 = d! * P.coeff d`. -/
theorem hStarPoly_R_eval_one {d : ℕ} {L : ℕ → ℤ} {P : Polynomial ℝ}
    (hdeg : P.natDegree ≤ d) (heval : ∀ t : ℕ, P.eval (t : ℝ) = (L t : ℝ)) :
    (hStarPoly_R d L).eval 1 = (Nat.factorial d : ℝ) * P.coeff d := by
  unfold hStarPoly_R
  have hev : (∑ k ∈ Finset.range (d + 1),
      Polynomial.C (hStarCoeff_int d L k : ℝ) * Polynomial.X ^ k).eval 1 =
      ∑ k ∈ Finset.range (d + 1), (hStarCoeff_int d L k : ℝ) := by
    change (Polynomial.evalRingHom 1) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl (fun k _ => by simp)
  rw [hev]
  -- Swap double sum ∑_{k=0}^d ∑_{i=0}^k (-1)^{k-i} C(d+1, k-i) L(i)
  -- = ∑_{i=0}^d L(i) * ∑_{j=0}^{d-i} (-1)^j C(d+1, j)
  have hswap : ∑ k ∈ Finset.range (d + 1), (hStarCoeff_int d L k : ℝ) =
      ∑ i ∈ Finset.range (d + 1),
        (L i : ℝ) * ∑ j ∈ Finset.range (d - i + 1), ((-1 : ℝ) ^ j) * (Nat.choose (d + 1) j : ℝ) := by
    have hinner : ∀ k ∈ Finset.range (d + 1), (hStarCoeff_int d L k : ℝ) =
        ∑ i ∈ Finset.range (d + 1),
          if i ≤ k then ((-1 : ℝ) ^ (k - i)) * (Nat.choose (d + 1) (k - i) : ℝ) * (L i : ℝ) else 0 := by
      intro k hk
      have hkle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      unfold hStarCoeff_int
      push_cast
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hile : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_bij (fun k _ => k - i) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
    · intro a ha b hb hab; simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨j + i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
    · intro k _; ring
  rw [hswap]
  have hsum : ∑ i ∈ Finset.range (d + 1),
      (L i : ℝ) * ∑ j ∈ Finset.range (d - i + 1), ((-1 : ℝ) ^ j) * (Nat.choose (d + 1) j : ℝ) =
      ∑ i ∈ Finset.range (d + 1), ((-1 : ℝ) ^ (d - i)) * (Nat.choose d i : ℝ) * P.eval (0 + (i : ℝ)) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hile : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [sum_alt_choose_succ d (d - i) (by omega), Nat.choose_symm hile, zero_add, heval i]
    ring
  rw [hsum]
  exact forward_diff_poly d P hdeg 0

/-- Exact volume of `T_+^(d)`: `(hStar_T d).eval 1 = (d + 1)^d`. -/
theorem hStar_T_eval_one (d : ℕ) : (hStar_T d).eval 1 = ((d + 1 : ℕ) : ℝ) ^ d := by
  have h1 := hStarPoly_R_eval_one (ehrhartPoly_T_natDegree_le d)
    (fun t => by rw [ehrhartPoly_T_eval_nat d t]; norm_cast)
  change (hStar_T d).eval 1 = (Nat.factorial d : ℝ) * (ehrhartPoly_T d).coeff d at h1
  -- Compute (ehrhartPoly_T d).coeff d = (d + 1)^d / d!
  have hT_coeff : (ehrhartPoly_T d).coeff d = ((d + 1 : ℕ) : ℝ) ^ d / (Nat.factorial d : ℝ) := by
    unfold ehrhartPoly_T risingBinomPoly
    let a : ℝ := ((d + 1 : ℕ) : ℝ)
    have ha : a ≠ 0 := by positivity
    have hcomp_mul : (Polynomial.C ((Nat.factorial d : ℝ)⁻¹) *
        ∏ j ∈ Finset.range d, (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℝ))).comp
        (Polynomial.C a * Polynomial.X) =
        Polynomial.C ((Nat.factorial d : ℝ)⁻¹) *
        ∏ j ∈ Finset.range d, (Polynomial.C a * Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℝ)) := by
      rw [Polynomial.mul_comp, Polynomial.C_comp]
      congr 1
      change (Polynomial.compRingHom (Polynomial.C a * Polynomial.X)) _ = _
      rw [map_prod]
      refine Finset.prod_congr rfl (fun j _ => by simp)
    rw [hcomp_mul, Polynomial.coeff_C_mul]
    have hprod_c : (∏ j ∈ Finset.range d,
        (Polynomial.C a * Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℝ))).coeff d = a ^ d := by
      have hfac_eq : ∀ j ∈ Finset.range d,
          Polynomial.C a * Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℝ) =
          Polynomial.C a * (Polynomial.X + Polynomial.C (((j + 1 : ℕ) : ℝ) / a)) := fun j _ => by
        rw [mul_add, ← map_mul, mul_div_cancel₀ _ ha]
      rw [Finset.prod_congr rfl hfac_eq, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range, ← map_pow, Polynomial.coeff_C_mul]
      have hmon : (∏ j ∈ Finset.range d, (Polynomial.X + Polynomial.C (((j + 1 : ℕ) : ℝ) / a))).Monic :=
        Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_add_C _)
      have hdeg : (∏ j ∈ Finset.range d, (Polynomial.X + Polynomial.C (((j + 1 : ℕ) : ℝ) / a))).natDegree = d := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_add_C _)]
        simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      have hcd : (∏ j ∈ Finset.range d, (Polynomial.X + Polynomial.C (((j + 1 : ℕ) : ℝ) / a))).coeff d = 1 := by
        have h := hmon.leadingCoeff; rw [Polynomial.leadingCoeff, hdeg] at h; exact h
      rw [hcd, mul_one]
    rw [hprod_c, div_eq_inv_mul]
  rw [h1, hT_coeff, mul_div_cancel₀ _ (by positivity)]

/-- Exact volume of `Q_d`: `(hStar_Q d).eval 1 = d! * qCoeff d 0`. -/
theorem hStar_Q_eval_one (d : ℕ) : (hStar_Q d).eval 1 = (Nat.factorial d : ℝ) * qCoeff d 0 := by
  have h1 := hStarPoly_R_eval_one (ehrhartPoly_Q_natDegree_le d) (ehrhartPoly_Q_eval_nat d)
  change (hStar_Q d).eval 1 = (Nat.factorial d : ℝ) * (ehrhartPoly_Q d).coeff d at h1
  -- Show (ehrhartPoly_Q d).coeff d = qCoeff d 0 from ehrhartPoly_Q_centered
  have hpoly_eq : (ehrhartPoly_Q d).comp (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) =
      ∑ m ∈ Finset.range (d / 2 + 1), Polynomial.C (qCoeff d m) * Polynomial.X ^ (d - 2 * m) := by
    apply Polynomial.funext
    intro s
    rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      ehrhartPoly_Q_centered d s]
    change _ = (Polynomial.evalRingHom s) _
    rw [map_sum]
    refine Finset.sum_congr rfl (fun m _ => by simp)
  have hRHS_coeff : (∑ m ∈ Finset.range (d / 2 + 1),
      Polynomial.C (qCoeff d m) * Polynomial.X ^ (d - 2 * m)).coeff d = qCoeff d 0 := by
    change (Polynomial.lcoeff ℝ d) _ = _
    rw [map_sum]
    have hterm : ∀ m ∈ Finset.range (d / 2 + 1),
        (Polynomial.lcoeff ℝ d) (Polynomial.C (qCoeff d m) * Polynomial.X ^ (d - 2 * m)) =
        if m = 0 then qCoeff d 0 else 0 := by
      intro m hm
      change (Polynomial.C (qCoeff d m) * Polynomial.X ^ (d - 2 * m)).coeff d = _
      rw [Polynomial.coeff_C_mul_X_pow]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hne : d ≠ d - 2 * m := by
          have : m ≤ d / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          omega
        simp [hm0, hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp
  have hLHS_coeff : ((ehrhartPoly_Q d).comp (Polynomial.X - Polynomial.C (1 / 2 : ℝ))).coeff d =
      (ehrhartPoly_Q d).coeff d := by
    have hQsum : ehrhartPoly_Q d =
        ∑ j ∈ Finset.range (d + 1), Polynomial.C ((ehrhartPoly_Q d).coeff j) * Polynomial.X ^ j :=
      Polynomial.as_sum_range_C_mul_X_pow' (ehrhartPoly_Q d) (Nat.lt_succ_of_le (ehrhartPoly_Q_natDegree_le d))
    conv_lhs => rw [hQsum]
    have hcomp : (∑ j ∈ Finset.range (d + 1),
        Polynomial.C ((ehrhartPoly_Q d).coeff j) * Polynomial.X ^ j).comp
        (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) =
        ∑ j ∈ Finset.range (d + 1),
          Polynomial.C ((ehrhartPoly_Q d).coeff j) * (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) ^ j := by
      change (Polynomial.compRingHom (Polynomial.X - Polynomial.C (1 / 2 : ℝ))) _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl (fun j _ => by simp)
    rw [hcomp]
    change (Polynomial.lcoeff ℝ d) _ = _
    rw [map_sum]
    have hterm : ∀ j ∈ Finset.range (d + 1),
        (Polynomial.lcoeff ℝ d) (Polynomial.C ((ehrhartPoly_Q d).coeff j) *
          (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) ^ j) =
        if j = d then (ehrhartPoly_Q d).coeff d else 0 := by
      intro j hj
      change (Polynomial.C ((ehrhartPoly_Q d).coeff j) * (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) ^ j).coeff d = _
      rw [Polynomial.coeff_C_mul]
      by_cases hjd : j = d
      · subst hjd
        have hmon : ((Polynomial.X - Polynomial.C (1 / 2 : ℝ)) ^ j).Monic := (Polynomial.monic_X_sub_C _).pow j
        have hd : ((Polynomial.X - Polynomial.C (1 / 2 : ℝ)) ^ j).natDegree = j := by
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        have hcj : ((Polynomial.X - Polynomial.C (1 / 2 : ℝ)) ^ j).coeff j = 1 := by
          have h := hmon.leadingCoeff; rw [Polynomial.leadingCoeff, hd] at h; exact h
        rw [hcj, mul_one]; simp
      · have hjlt : j < d := by have := Finset.mem_range.mp hj; omega
        have hcz : ((Polynomial.X - Polynomial.C (1 / 2 : ℝ)) ^ j).coeff d = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by
            rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]; exact hjlt)
        rw [hcz, mul_zero]; simp [hjd]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp
  have hQc : (ehrhartPoly_Q d).coeff d = qCoeff d 0 := by
    rw [← hLHS_coeff, hpoly_eq, hRHS_coeff]
  rw [h1, hQc]

/-- **Volume Ratio Decay Lemma (`ALL d ≥ 1`):**
1. `0 < (hStar_Q d).eval 1`,
2. `(hStar_Q d).eval 1 / (hStar_T d).eval 1 ≤ (4 / π) * √(d + 1) * (2 / e)^d`, and
3. `(hStar_Q d).eval 1 / (hStar_T d).eval 1 → 0` as `d → ∞`. -/
theorem volume_ratio_decay {d : ℕ} (hd : 1 ≤ d) :
    0 < (hStar_Q d).eval 1 ∧
    (hStar_Q d).eval 1 / (hStar_T d).eval 1 ≤
      (4 / Real.pi) * Real.sqrt ((d + 1 : ℕ) : ℝ) * (2 / Real.exp 1) ^ d := by
  have hQpos : 0 < (hStar_Q d).eval 1 := by
    rw [hStar_Q_eval_one]
    exact mul_pos (by positivity) (qCoeff_pos hd (Nat.zero_le _))
  refine ⟨hQpos, ?_⟩
  rw [hStar_Q_eval_one, hStar_T_eval_one]
  have hq0 : qCoeff d 0 ≤ 4 * (2 : ℝ) ^ d / Real.pi := by
    have h := qCoeff_le hd (Nat.zero_le _)
    rw [elemSymSq_zero, mul_one, mul_zero, Nat.sub_zero] at h
    have hfac_ne : (Nat.factorial d : ℝ) ≠ 0 := by positivity
    have hrew : 4 * (2 : ℝ) ^ d * (Nat.factorial d : ℝ) / (Real.pi * (Nat.factorial d : ℝ)) =
        4 * (2 : ℝ) ^ d / Real.pi := by field_simp [hfac_ne]
    rwa [hrew] at h
  -- Stirling upper bound: d! ≤ √(d + 1) * ((d + 1) / e)^d
  have hst_d : (Nat.factorial d : ℝ) ≤
      Real.sqrt ((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) / Real.exp 1) ^ d := by
    let n : ℕ := d + 1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hst : Stirling.stirlingSeq n ≤ Stirling.stirlingSeq 1 := by
      have h := Stirling.stirlingSeq'_antitone (show 0 ≤ d by omega)
      simpa [Function.comp_apply, n] using h
    rw [Stirling.stirlingSeq_one] at hst
    unfold Stirling.stirlingSeq at hst
    have hden_pos : 0 < Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by positivity
    rw [div_le_iff₀ hden_pos] at hst
    have hfac_n : (Nat.factorial n : ℝ) = (n : ℝ) * (Nat.factorial d : ℝ) := by
      dsimp [n]; rw [Nat.factorial_succ, Nat.cast_mul]
    have hsqrt_mul : (Real.exp 1 / Real.sqrt 2) * (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) =
        (n : ℝ) * (Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ d) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), show ((n : ℝ) / Real.exp 1) ^ n =
        ((n : ℝ) / Real.exp 1) ^ d * ((n : ℝ) / Real.exp 1) by dsimp [n]; rw [pow_succ]]
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      field_simp [hs2, he]
    rw [hfac_n, hsqrt_mul] at hst
    exact le_of_mul_le_mul_left hst hn_pos
  have hn_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hq0_nn : 0 ≤ qCoeff d 0 := (qCoeff_pos hd (Nat.zero_le _)).le
  calc (Nat.factorial d : ℝ) * qCoeff d 0 / ((d + 1 : ℕ) : ℝ) ^ d
      ≤ (Real.sqrt ((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) / Real.exp 1) ^ d) *
          (4 * (2 : ℝ) ^ d / Real.pi) / ((d + 1 : ℕ) : ℝ) ^ d := by gcongr
    _ = (4 / Real.pi) * Real.sqrt ((d + 1 : ℕ) : ℝ) * (2 / Real.exp 1) ^ d := by
        rw [div_pow, div_pow]
        have hnd : ((d + 1 : ℕ) : ℝ) ^ d ≠ 0 := by positivity
        have hed : (Real.exp 1) ^ d ≠ 0 := by positivity
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hnd, hed, hpi]

/-- Explicit convergence of the volume ratio `(hStar_Q d).eval 1 / (hStar_T d).eval 1 → 0`. -/
theorem volume_ratio_tendsto_zero :
    Tendsto (fun d : ℕ => (hStar_Q d).eval 1 / (hStar_T d).eval 1) atTop (𝓝 0) := by
  have he_gt : (8 : ℝ) / 3 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h2e_lt : 2 / Real.exp 1 < 3 / 4 := by
    rw [div_lt_div_iff₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  have h2e_nn : 0 ≤ 2 / Real.exp 1 := by positivity
  -- Bound √(d + 1) * (2 / e)^d ≤ (d + 1) * (3 / 4)^d → 0
  have hdom : Tendsto (fun d : ℕ => (4 / Real.pi) * ((d + 1 : ℕ) : ℝ) * ((3 : ℝ) / 4) ^ d) atTop (𝓝 0) := by
    have hpow : Tendsto (fun d : ℕ => ((d : ℝ) ^ 1) * ((3 : ℝ) / 4) ^ d) atTop (𝓝 0) :=
      tendsto_pow_const_mul_const_pow_of_lt_one 1 (by norm_num) (by norm_num)
    have hpow0 : Tendsto (fun d : ℕ => ((3 : ℝ) / 4) ^ d) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hcomb : Tendsto (fun d : ℕ => (4 / Real.pi) * (((d : ℝ) ^ 1 * ((3 : ℝ) / 4) ^ d) + ((3 : ℝ) / 4) ^ d))
        atTop (𝓝 ((4 / Real.pi) * (0 + 0))) :=
      (hpow.add hpow0).const_mul (4 / Real.pi)
    simp only [add_zero, mul_zero] at hcomb
    refine hcomb.congr (fun d => ?_)
    push_cast; ring
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [eventually_ge_atTop 1] with d hd
    have hQpos := (volume_ratio_decay hd).1
    have hTpos : 0 < (hStar_T d).eval 1 := by rw [hStar_T_eval_one]; positivity
    exact div_nonneg hQpos.le hTpos.le
  · filter_upwards [eventually_ge_atTop 1] with d hd
    have hle := (volume_ratio_decay hd).2
    have hsq_le : Real.sqrt ((d + 1 : ℕ) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 1)
      rw [Real.sqrt_le_left (by positivity)]; nlinarith only [h1]
    have hpow_le : (2 / Real.exp 1) ^ d ≤ ((3 : ℝ) / 4) ^ d :=
      pow_le_pow_left₀ h2e_nn h2e_lt.le d
    calc (hStar_Q d).eval 1 / (hStar_T d).eval 1
        ≤ (4 / Real.pi) * Real.sqrt ((d + 1 : ℕ) : ℝ) * (2 / Real.exp 1) ^ d := hle
      _ ≤ (4 / Real.pi) * ((d + 1 : ℕ) : ℝ) * ((3 : ℝ) / 4) ^ d := by gcongr

/-! ## 3. Task 4: Uniqueness of `γ`-Expansion & Gamma Sign Theorem -/

/-- Uniqueness of `γ`-coefficients: if `gammaExpansion d γ₁ = gammaExpansion d γ₂`,
then `γ₁ j = γ₂ j` for every `j ≤ d / 2`. -/
theorem gammaExpansion_unique {d : ℕ} {γ₁ γ₂ : ℕ → ℝ}
    (heq : gammaExpansion d γ₁ = gammaExpansion d γ₂) :
    ∀ j ≤ d / 2, γ₁ j = γ₂ j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have hcoeff := congrArg (fun P => P.coeff j) heq
    unfold gammaExpansion at hcoeff
    have hcalc : ∀ (γ : ℕ → ℝ),
        (∑ k ∈ Finset.range (d / 2 + 1),
          Polynomial.C (γ k) * Polynomial.X ^ k * (1 + Polynomial.X) ^ (d - 2 * k)).coeff j =
        γ j + ∑ k ∈ Finset.range j,
          (Polynomial.C (γ k) * Polynomial.X ^ k * (1 + Polynomial.X) ^ (d - 2 * k)).coeff j := by
      intro γ
      change (Polynomial.lcoeff ℝ j) _ = _
      rw [map_sum]
      have hsplit : Finset.range (d / 2 + 1) =
          (Finset.range j ∪ {j}) ∪ (Finset.Ioo j (d / 2 + 1)) := by
        ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ioo]; omega
      have hdisj1 : Disjoint (Finset.range j ∪ {j}) (Finset.Ioo j (d / 2 + 1)) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ioo] at hk1 hk2; omega
      have hdisj2 : Disjoint (Finset.range j) {j} := by simp
      rw [hsplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton]
      have hhi0 : ∑ k ∈ Finset.Ioo j (d / 2 + 1),
          (Polynomial.lcoeff ℝ j) (Polynomial.C (γ k) * Polynomial.X ^ k * (1 + Polynomial.X) ^ (d - 2 * k)) = 0 := by
        refine Finset.sum_eq_zero (fun k hk => ?_)
        have hjk : j < k := (Finset.mem_Ioo.mp hk).1
        change (Polynomial.C (γ k) * Polynomial.X ^ k * (1 + Polynomial.X) ^ (d - 2 * k)).coeff j = 0
        rw [mul_assoc, Polynomial.coeff_C_mul, mul_comm (Polynomial.X ^ k),
          Polynomial.coeff_mul_X_pow']
        simp [show ¬ k ≤ j by omega]
      have hjterm : (Polynomial.lcoeff ℝ j)
          (Polynomial.C (γ j) * Polynomial.X ^ j * (1 + Polynomial.X) ^ (d - 2 * j)) = γ j := by
        change (Polynomial.C (γ j) * Polynomial.X ^ j * (1 + Polynomial.X) ^ (d - 2 * j)).coeff j = γ j
        rw [mul_assoc, Polynomial.coeff_C_mul, mul_comm (Polynomial.X ^ j),
          Polynomial.coeff_mul_X_pow']
        simp [Polynomial.coeff_zero_eq_eval_zero]
      rw [hhi0, add_zero, hjterm, add_comm]; rfl
    rw [hcalc γ₁, hcalc γ₂] at hcoeff
    have hlow_eq : ∑ k ∈ Finset.range j,
        (Polynomial.C (γ₁ k) * Polynomial.X ^ k * (1 + Polynomial.X) ^ (d - 2 * k)).coeff j =
        ∑ k ∈ Finset.range j,
        (Polynomial.C (γ₂ k) * Polynomial.X ^ k * (1 + Polynomial.X) ^ (d - 2 * k)).coeff j := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hkj : k < j := Finset.mem_range.mp hk
      rw [ih k hkj (by omega)]
    linarith

/-- Helper: `∏_{j < m} ((1 + X)^2 + c_j X)` expands into the `γ`-basis with strictly positive coefficients. -/
private lemma prod_quad_gamma_pos_v31 : ∀ (m : ℕ) (c : Fin m → ℝ), (∀ j, 0 < c j) →
    ∃ γ : ℕ → ℝ, (∀ s ≤ m, 0 < γ s) ∧
      ∏ j : Fin m, ((1 + Polynomial.X) ^ 2 + Polynomial.C (c j) * Polynomial.X) =
      ∑ s ∈ Finset.range (m + 1),
        Polynomial.C (γ s) * Polynomial.X ^ s * (1 + Polynomial.X) ^ (2 * (m - s))
  | 0, _, _ => ⟨fun _ => 1, fun _ _ => by norm_num, by simp⟩
  | m + 1, c, hc => by
      obtain ⟨γ, hγpos, hγeq⟩ := prod_quad_gamma_pos_v31 m (fun j => c j.castSucc) (fun j => hc j.castSucc)
      let cm : ℝ := c (Fin.last m)
      have hcm : 0 < cm := hc (Fin.last m)
      let γ' : ℕ → ℝ := fun s =>
        (if s ≤ m then γ s else 0) + (if 1 ≤ s then cm * γ (s - 1) else 0)
      refine ⟨γ', ?_, ?_⟩
      · intro s hs
        dsimp [γ']
        by_cases hs0 : s = 0
        · subst hs0; simp [hγpos 0 (Nat.zero_le m)]
        · by_cases hsm : s ≤ m
          · have h1 : 0 < γ s := hγpos s hsm
            have h2 : 0 < cm * γ (s - 1) := mul_pos hcm (hγpos (s - 1) (by omega))
            simp only [hsm, ↓reduceIte, show 1 ≤ s by omega]
            linarith
          · have hseq : s = m + 1 := by omega
            subst hseq
            simp only [show ¬ m + 1 ≤ m by omega, ↓reduceIte, zero_add,
              show 1 ≤ m + 1 by omega, Nat.add_sub_cancel]
            exact mul_pos hcm (hγpos m le_rfl)
      · rw [Fin.prod_univ_castSucc, hγeq]
        change (∑ s ∈ Finset.range (m + 1),
            Polynomial.C (γ s) * Polynomial.X ^ s * (1 + Polynomial.X) ^ (2 * (m - s))) *
            ((1 + Polynomial.X) ^ 2 + Polynomial.C cm * Polynomial.X) = _
        rw [mul_add, Finset.sum_mul, Finset.sum_mul]
        have hS1 : ∑ s ∈ Finset.range (m + 1),
            Polynomial.C (γ s) * Polynomial.X ^ s * (1 + Polynomial.X) ^ (2 * (m - s)) *
              (1 + Polynomial.X) ^ 2 =
            ∑ s ∈ Finset.range (m + 2),
              Polynomial.C (if s ≤ m then γ s else 0) * Polynomial.X ^ s *
                (1 + Polynomial.X) ^ (2 * (m + 1 - s)) := by
          symm; rw [Finset.sum_range_succ]
          have hlast0 : Polynomial.C (if m + 1 ≤ m then γ (m + 1) else 0) *
              Polynomial.X ^ (m + 1) * (1 + Polynomial.X) ^ (2 * (m + 1 - (m + 1))) = 0 := by
            simp [show ¬ m + 1 ≤ m by omega]
          rw [hlast0, add_zero]
          refine Finset.sum_congr rfl (fun s hs => ?_)
          have hsle : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          simp only [hsle, ↓reduceIte]
          have : 2 * (m + 1 - s) = 2 * (m - s) + 2 := by omega
          rw [this, pow_add]; ring
        have hS2 : ∑ s ∈ Finset.range (m + 1),
            Polynomial.C (γ s) * Polynomial.X ^ s * (1 + Polynomial.X) ^ (2 * (m - s)) *
              (Polynomial.C cm * Polynomial.X) =
            ∑ s ∈ Finset.range (m + 2),
              Polynomial.C (if 1 ≤ s then cm * γ (s - 1) else 0) * Polynomial.X ^ s *
                (1 + Polynomial.X) ^ (2 * (m + 1 - s)) := by
          symm; rw [Finset.sum_range_succ']
          have hfirst0 : Polynomial.C (if 1 ≤ 0 then cm * γ (0 - 1) else 0) *
              Polynomial.X ^ 0 * (1 + Polynomial.X) ^ (2 * (m + 1 - 0)) = 0 := by simp
          rw [hfirst0, add_zero]
          refine Finset.sum_congr rfl (fun s _ => ?_)
          simp only [show 1 ≤ s + 1 by omega, ↓reduceIte, Nat.add_sub_cancel, map_mul, pow_succ]
          have : m + 1 - (s + 1) = m - s := by omega
          rw [this]; ring
        rw [hS1, hS2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        dsimp [γ']; rw [map_add]; ring

/-- Any palindromic polynomial `Q` of degree `m' ≥ 0` with `0 < Q.eval 0` that splits into
`m'` distinct strictly negative real roots is strictly `γ`-positive. -/
private lemma strictly_gamma_pos_of_palindromic_neg_roots {m' : ℕ} {Q : Polynomial ℝ}
    (hpal : IsPalindromic m' Q) (hQ0 : 0 < Q.eval 0)
    (r : Fin m' → ℝ) (hmono : StrictMono r) (hneg : ∀ i, r i < 0)
    (hzero : ∀ i, Q.eval (r i) = 0)
    (hfac : Q = Polynomial.C (Q.coeff m') * ∏ i : Fin m', (Polynomial.X - Polynomial.C (r i))) :
    IsStrictlyGammaPositive m' Q := by
  have hlead : Q.coeff m' = Q.eval 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, ← hpal.2 0 (Nat.zero_le m'), Nat.sub_zero]
  have hlead_pos : 0 < Q.coeff m' := by rw [hlead]; exact hQ0
  -- Every root r i has reciprocal (r i)⁻¹ also among the roots of Q!
  have hinv_mem : ∀ i : Fin m', ∃ j : Fin m', r j = (r i)⁻¹ := by
    intro i
    have hne : r i ≠ 0 := (hneg i).ne
    have h0 : Q.eval (r i)⁻¹ = 0 := by
      have h := palindromic_eval_inv hpal hne
      rw [hzero i] at h
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero m' hne)
    have hev_prod : (∏ j : Fin m', (Polynomial.X - Polynomial.C (r j))).eval (r i)⁻¹ =
        ∏ j : Fin m', ((r i)⁻¹ - r j) := by
      change (Polynomial.evalRingHom (r i)⁻¹) _ = _
      rw [map_prod]; refine Finset.prod_congr rfl (fun j _ => by simp)
    rw [hfac, Polynomial.eval_mul, Polynomial.eval_C, hev_prod] at h0
    have hprod0 : ∏ j : Fin m', ((r i)⁻¹ - r j) = 0 :=
      (mul_eq_zero.mp h0).resolve_left hlead_pos.ne'
    obtain ⟨j, _, hj0⟩ := Finset.prod_eq_zero_iff.mp hprod0
    exact ⟨j, by linarith⟩
  choose σ hσ using hinv_mem
  -- σ is strictly order-reversing on Fin m' (since x ↦ x⁻¹ reverses order on (-∞, 0)), hence σ = Fin.rev!
  have hσ_anti : StrictAnti σ := by
    intro a b hab
    have hlt : r a < r b := hmono hab
    have hinv_lt : (r b)⁻¹ < (r a)⁻¹ := by
      have ha : 0 < -r a := by linarith [hneg a]
      have hb : 0 < -r b := by linarith [hneg b]
      have h1 : (-r a)⁻¹ < (-r b)⁻¹ := inv_strictAnti₀ hb (by linarith)
      rw [inv_neg, inv_neg] at h1; linarith
    rw [← hσ a, ← hσ b] at hinv_lt
    exact hmono.lt_iff_lt.mp hinv_lt
  have hσ_invol : ∀ i : Fin m', σ (σ i) = i := fun i =>
    hmono.injective (by rw [hσ, hσ, inv_inv])
  have hσ_rev : ∀ i : Fin m', σ i = Fin.rev i := by
    -- StrictAnti involution on Fin m' equals Fin.rev: count elements strictly greater than σ i!
    intro i
    -- Both {j | i < j} and {k | k < σ i} have the same image under σ!
    have hcard1 : (Finset.univ.filter (fun j : Fin m' => i < j)).card = m' - 1 - i.1 := by
      have heq : Finset.univ.filter (fun j : Fin m' => i < j) =
          (Finset.Ioo i.1 m').attach.map
            ⟨fun x => ⟨x.1, (Finset.mem_Ioo.mp x.2).2⟩, fun a b h => by
              ext; exact congrArg Fin.val h⟩ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach]
        constructor
        · intro hij; exact ⟨⟨j.1, Finset.mem_Ioo.mpr ⟨hij, j.2⟩⟩, by ext; rfl⟩
        · rintro ⟨⟨v, hv⟩, rfl⟩; exact (Finset.mem_Ioo.mp hv).1
      rw [heq, Finset.card_map, Finset.card_attach, Nat.card_Ioo]; omega
    have hcard2 : (Finset.univ.filter (fun k : Fin m' => k < σ i)).card = (σ i).1 := by
      have heq : Finset.univ.filter (fun k : Fin m' => k < σ i) =
          (Finset.range (σ i).1).attach.map
            ⟨fun x => ⟨x.1, lt_trans (Finset.mem_range.mp x.2) (σ i).2⟩, fun a b h => by
              ext; exact congrArg Fin.val h⟩ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach]
        constructor
        · intro hk; exact ⟨⟨k.1, Finset.mem_range.mpr hk⟩, by ext; rfl⟩
        · rintro ⟨⟨v, hv⟩, rfl⟩; exact Finset.mem_range.mp hv
      rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]
    have hbij : (Finset.univ.filter (fun j : Fin m' => i < j)).card =
        (Finset.univ.filter (fun k : Fin m' => k < σ i)).card := by
      refine Finset.card_bij (fun j _ => σ j) ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hσ_anti hj
      · intro a _ b _ hab; exact hσ_anti.injective hab
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        refine ⟨σ k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hσ_invol k⟩
        have := hσ_anti hk; rwa [hσ_invol] at this
    rw [hcard1, hcard2] at hbij
    exact Fin.ext (by simp [Fin.rev]; omega)
  have hr_rev : ∀ i : Fin m', r (Fin.rev i) = (r i)⁻¹ := fun i => by rw [← hσ_rev, hσ]
  let M : ℕ := m' / 2
  have hr_lt_neg1 : ∀ j : Fin M, r ⟨j.1, by omega⟩ < -1 := by
    intro j
    let a : Fin m' := ⟨j.1, by omega⟩
    have ha_lt_rev : a < Fin.rev a := by
      change j.1 < m' - (j.1 + 1); omega
    have hlt : r a < (r a)⁻¹ := by rw [← hr_rev a]; exact hmono ha_lt_rev
    have hneg_a : 0 < -r a := by linarith [hneg a]
    have hsq : 1 < (-r a) ^ 2 := by
      have h1 : (-r a)⁻¹ < -r a := by rw [inv_neg]; linarith
      have := mul_lt_mul_of_pos_right h1 hneg_a
      rw [inv_mul_cancel₀ hneg_a.ne', ← sq] at this; exact this
    nlinarith only [hsq, hneg_a]
  have hquad_id : ∀ j : Fin M,
      let a : Fin m' := ⟨j.1, by omega⟩
      (Polynomial.X - Polynomial.C (r a)) * (Polynomial.X - Polynomial.C (r a)⁻¹) =
      (1 + Polynomial.X) ^ 2 + Polynomial.C ((1 + r a) ^ 2 / (-r a)) * Polynomial.X := by
    intro j a
    have hne : r a ≠ 0 := (hneg a).ne
    have h1 : r a * (r a)⁻¹ = 1 := mul_inv_cancel₀ hne
    have h2 : -(r a + (r a)⁻¹) = 2 + (1 + r a) ^ 2 / (-r a) := by field_simp [hne]; ring
    calc (Polynomial.X - Polynomial.C (r a)) * (Polynomial.X - Polynomial.C (r a)⁻¹)
        = Polynomial.X ^ 2 + Polynomial.C (-(r a + (r a)⁻¹)) * Polynomial.X +
          Polynomial.C (r a * (r a)⁻¹) := by simp only [map_neg, map_add, map_mul]; ring
      _ = Polynomial.X ^ 2 + Polynomial.C (2 + (1 + r a) ^ 2 / (-r a)) * Polynomial.X + 1 := by
          rw [h1, h2, map_one]
      _ = (1 + Polynomial.X) ^ 2 + Polynomial.C ((1 + r a) ^ 2 / (-r a)) * Polynomial.X := by
          rw [map_add, show (2 : ℝ) = 1 + 1 by norm_num, map_add, map_one]; ring
  have hc_pos : ∀ j : Fin M, 0 < (1 + r ⟨j.1, by omega⟩) ^ 2 / (-r ⟨j.1, by omega⟩) := fun j =>
    div_pos (sq_pos_of_ne_zero (by linarith [hr_lt_neg1 j])) (by linarith [hneg ⟨j.1, by omega⟩])
  obtain ⟨γ, hγpos, hγeq⟩ := prod_quad_gamma_pos_v31 M
    (fun j => (1 + r ⟨j.1, by omega⟩) ^ 2 / (-r ⟨j.1, by omega⟩)) hc_pos
  rcases Nat.even_or_odd m' with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hmM : m' = 2 * M := by dsimp [M]; omega
    have hprod_eq : ∏ i : Fin m', (Polynomial.X - Polynomial.C (r i)) =
        ∏ j : Fin M, ((1 + Polynomial.X) ^ 2 +
          Polynomial.C ((1 + r ⟨j.1, by omega⟩) ^ 2 / (-r ⟨j.1, by omega⟩)) * Polynomial.X) := by
      simp_rw [← hquad_id]
      rw [Finset.prod_mul_distrib]
      let e : Fin M ⊕ Fin M ≃ Fin m' :=
        { toFun := fun s => match s with
            | Sum.inl j => ⟨j.1, by omega⟩
            | Sum.inr j => Fin.rev ⟨j.1, by omega⟩
          invFun := fun i =>
            if h : i.1 < M then Sum.inl ⟨i.1, h⟩
            else Sum.inr ⟨m' - 1 - i.1, by omega⟩
          left_inv := fun s => by
            cases s with
            | inl j => simp [j.2]
            | inr j =>
              have hnot : ¬ (Fin.rev (⟨j.1, by omega⟩ : Fin m')).1 < M := by simp [Fin.rev]; omega
              simp only [hnot, ↓reduceDIte, Sum.inr.injEq]; ext; simp [Fin.rev]; omega
          right_inv := fun i => by
            dsimp; split_ifs with h
            · ext; rfl
            · ext; simp [Fin.rev]; omega }
      rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
      congr 1
      refine Finset.prod_congr rfl (fun j _ => by dsimp [e]; rw [hr_rev])
    refine ⟨fun s => Q.coeff m' * γ s, fun s hs => mul_pos hlead_pos (hγpos s hs), ?_⟩
    conv_lhs => rw [hfac, hprod_eq, hγeq]
    rw [gammaExpansion, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    have hsle : s ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hpow : 2 * (M - s) = m' - 2 * s := by omega
    rw [hpow, map_mul]; ring
  · have hmM : m' = 2 * M + 1 := by dsimp [M]; omega
    let mid : Fin m' := ⟨M, by omega⟩
    have hmid_rev : Fin.rev mid = mid := Fin.ext (by simp [mid, Fin.rev]; omega)
    have hmid_val : r mid = -1 := by
      have h1 : r mid = (r mid)⁻¹ := by rw [← hr_rev mid, hmid_rev]
      have hne : r mid ≠ 0 := (hneg mid).ne
      have hsq : (r mid) ^ 2 = 1 := by
        have := congrArg (· * r mid) h1
        rw [inv_mul_cancel₀ hne, ← sq] at this; exact this
      nlinarith only [hsq, hneg mid]
    have hprod_eq : ∏ i : Fin m', (Polynomial.X - Polynomial.C (r i)) =
        (1 + Polynomial.X) *
        ∏ j : Fin M, ((1 + Polynomial.X) ^ 2 +
          Polynomial.C ((1 + r ⟨j.1, by omega⟩) ^ 2 / (-r ⟨j.1, by omega⟩)) * Polynomial.X) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ mid), hmid_val]
      have h1X : Polynomial.X - Polynomial.C (-1 : ℝ) = 1 + Polynomial.X := by rw [map_neg, map_one]; ring
      rw [h1X]; congr 1
      simp_rw [← hquad_id]
      rw [Finset.prod_mul_distrib]
      let e2 : Fin M ⊕ Fin M ≃ {i : Fin m' // i ∈ Finset.univ.erase mid} :=
        { toFun := fun s => match s with
            | Sum.inl j => ⟨⟨j.1, by omega⟩, Finset.mem_erase.mpr
                ⟨fun h => by have := congrArg Fin.val h; dsimp [mid] at this; omega, Finset.mem_univ _⟩⟩
            | Sum.inr j => ⟨Fin.rev ⟨j.1, by omega⟩, Finset.mem_erase.mpr
                ⟨fun h => by have := congrArg Fin.val h; simp [mid, Fin.rev] at this; omega, Finset.mem_univ _⟩⟩
          invFun := fun x =>
            if h : x.1.1 < M then Sum.inl ⟨x.1.1, h⟩
            else Sum.inr ⟨m' - 1 - x.1.1, by
              have hne : x.1.1 ≠ M := fun hm => (Finset.mem_erase.mp x.2).1 (Fin.ext hm)
              omega⟩
          left_inv := fun s => by
            cases s with
            | inl j => simp [j.2]
            | inr j =>
              have hnot : ¬ (Fin.rev (⟨j.1, by omega⟩ : Fin m')).1 < M := by simp [Fin.rev]; omega
              simp only [hnot, ↓reduceDIte, Sum.inr.injEq]; ext; simp [Fin.rev]; omega
          right_inv := fun x => by
            dsimp; split_ifs with h
            · ext; rfl
            · have hne : x.1.1 ≠ M := fun hm => (Finset.mem_erase.mp x.2).1 (Fin.ext hm)
              ext; simp [Fin.rev]; omega }
      rw [← Finset.prod_coe_sort (Finset.univ.erase mid), ← Equiv.prod_comp e2, Fintype.prod_sum_type]
      congr 1
      refine Finset.prod_congr rfl (fun j _ => by dsimp [e2]; rw [hr_rev])
    refine ⟨fun s => Q.coeff m' * γ s, fun s hs => mul_pos hlead_pos (hγpos s hs), ?_⟩
    conv_lhs => rw [hfac, hprod_eq, hγeq]
    rw [gammaExpansion, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    have hsle : s ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hpow : m' - 2 * s = 2 * (M - s) + 1 := by omega
    rw [hpow, pow_succ, map_mul]; ring

/-- **Gamma Sign Theorem (Task 4, BOTH even and odd `d ≥ 2`):**
For ANY palindromic polynomial `P` of degree `d ≥ 2` with `0 < P.eval 0` and mixed root signature
`(d - 2, 2, 0)` (`HasMixedRootSignature d P`), the unique `γ`-expansion of `P` has strictly
negative top coefficient `γ(⌊d/2⌋) < 0` (`HasNegativeTopGamma d P`). -/
theorem gamma_top_sign_from_root_signature {d : ℕ} (hd : 2 ≤ d) {P : Polynomial ℝ}
    (hpal : IsPalindromic d P) (hP0 : 0 < P.eval 0) (hmix : HasMixedRootSignature d P) :
    HasNegativeTopGamma d P := by
  rcases hmix with ⟨hlead_ne, r, u, hmono, hneg, hu0, hu1, hr0, hu_zero, huinv_zero, hfac⟩
  let Q : Polynomial ℝ := (Polynomial.X - Polynomial.C u) * (Polynomial.X - Polynomial.C u⁻¹)
  let Ptilde : Polynomial ℝ := Polynomial.C (P.coeff d) * ∏ i : Fin (d - 2), (Polynomial.X - Polynomial.C (r i))
  have hPeq : P = Q * Ptilde := by
    dsimp [Q, Ptilde]; conv_lhs => rw [hfac]
    ring
  have hu_ne : u ≠ 0 := hu0.ne'
  have hQ_id : Q = (1 + Polynomial.X) ^ 2 - Polynomial.C ((1 + u) ^ 2 / u) * Polynomial.X := by
    dsimp [Q]
    have h1 : u * u⁻¹ = 1 := mul_inv_cancel₀ hu_ne
    have h2 : u + u⁻¹ = (1 + u) ^ 2 / u - 2 := by field_simp [hu_ne]; ring
    calc (Polynomial.X - Polynomial.C u) * (Polynomial.X - Polynomial.C u⁻¹)
        = Polynomial.X ^ 2 - Polynomial.C (u + u⁻¹) * Polynomial.X + Polynomial.C (u * u⁻¹) := by
          simp only [map_add, map_mul]; ring
      _ = Polynomial.X ^ 2 - Polynomial.C ((1 + u) ^ 2 / u - 2) * Polynomial.X + 1 := by
          rw [h1, h2, map_one]
      _ = (1 + Polynomial.X) ^ 2 - Polynomial.C ((1 + u) ^ 2 / u) * Polynomial.X := by
          rw [map_sub, show (2 : ℝ) = 1 + 1 by norm_num, map_add, map_one]; ring
  have hQ_eval_inv : ∀ z : ℝ, z ≠ 0 → z ^ 2 * Q.eval z⁻¹ = Q.eval z := by
    intro z hz
    dsimp [Q]; simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have h1 : u * u⁻¹ = 1 := mul_inv_cancel₀ hu_ne
    have h2 : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
    have h1' : (z - u) * (z - u⁻¹) = z ^ 2 - (u + u⁻¹) * z + u * u⁻¹ := by ring
    calc z ^ 2 * ((z⁻¹ - u) * (z⁻¹ - u⁻¹))
        = (z * z⁻¹ - u * z) * (z * z⁻¹ - u⁻¹ * z) := by ring
      _ = (1 - u * z) * (1 - u⁻¹ * z) := by rw [h2]
      _ = (u * u⁻¹) * z ^ 2 - (u + u⁻¹) * z + 1 := by ring
      _ = (z - u) * (z - u⁻¹) := by rw [h1', h1]; ring
  have hPtilde_deg : Ptilde.natDegree ≤ d - 2 := by
    dsimp [Ptilde]
    have hprod_deg : (∏ i : Fin (d - 2), (Polynomial.X - Polynomial.C (r i))).natDegree = d - 2 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]; simp
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) hprod_deg.le
  have hPtilde_lead : Ptilde.coeff (d - 2) = P.coeff d := by
    dsimp [Ptilde]
    rw [Polynomial.coeff_C_mul]
    have hmon : (∏ i : Fin (d - 2), (Polynomial.X - Polynomial.C (r i))).Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
    have hdeg : (∏ i : Fin (d - 2), (Polynomial.X - Polynomial.C (r i))).natDegree = d - 2 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]; simp
    have hcoeff_prod : (∏ i : Fin (d - 2), (Polynomial.X - Polynomial.C (r i))).coeff (d - 2) = 1 := by
      have h := hmon.leadingCoeff; rw [Polynomial.leadingCoeff, hdeg] at h; exact h
    rw [hcoeff_prod, mul_one]
  -- Prove IsPalindromic (d - 2) Ptilde using polynomial identity on all z > u⁻¹!
  have hPtilde_pal : IsPalindromic (d - 2) Ptilde := by
    refine ⟨hPtilde_deg, ?_⟩
    let Prev : Polynomial ℝ := ∑ k ∈ Finset.range (d - 1),
      Polynomial.C (Ptilde.coeff (d - 2 - k)) * Polynomial.X ^ k
    have hPrev_eq : Prev = Ptilde := by
      -- Agree on all z > u⁻¹ (infinitely many points), so Prev - Ptilde = 0!
      have hsub0 : Prev - Ptilde = 0 := by
        by_contra hne
        have hinf : (Set.Ioi u⁻¹).Infinite := Set.Ioi_infinite u⁻¹
        have hroots : ∀ z ∈ Set.Ioi u⁻¹, (Prev - Ptilde).eval z = 0 := by
          intro z hz
          have huinv_gt1 : 1 < u⁻¹ := (one_lt_inv₀ hu0).mpr hu1
          have hz_gt : u⁻¹ < z := Set.mem_Ioi.mp hz
          have hz_pos : 0 < z := lt_trans (lt_trans zero_lt_one huinv_gt1) hz_gt
          have hQ_ne : Q.eval z ≠ 0 := by
            dsimp [Q]; simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
            exact mul_ne_zero (by linarith) (by linarith)
          have hPrev_eval : Prev.eval z = z ^ (d - 2) * Ptilde.eval z⁻¹ := by
            have hsum : Ptilde = ∑ k ∈ Finset.range (d - 1),
                Polynomial.C (Ptilde.coeff k) * Polynomial.X ^ k :=
              Polynomial.as_sum_range_C_mul_X_pow' Ptilde (by omega)
            dsimp [Prev]
            conv_rhs => rw [hsum]
            change (Polynomial.evalRingHom z) _ = z ^ (d - 2) * (Polynomial.evalRingHom z⁻¹) _
            rw [map_sum, map_sum, Finset.mul_sum]
            refine Finset.sum_bij (fun k _ => d - 2 - k) ?_ ?_ ?_ ?_
            · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
            · intro a ha b hb hab; simp only [Finset.mem_range] at ha hb; omega
            · intro m hm; simp only [Finset.mem_range] at hm
              exact ⟨d - 2 - m, Finset.mem_range.mpr (by omega), by omega⟩
            · intro k hk
              have hkle : k ≤ d - 2 := by have := Finset.mem_range.mp hk; omega
              simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
                Polynomial.eval_pow, Polynomial.eval_X]
              have hpow : z ^ (d - 2) * (z⁻¹) ^ (d - 2 - k) = z ^ k := by
                rw [inv_pow, ← pow_sub₀ z hz_pos.ne' (by omega : d - 2 - k ≤ d - 2),
                  show d - 2 - (d - 2 - k) = k by omega]
              calc Ptilde.coeff (d - 2 - k) * z ^ k
                  = Ptilde.coeff (d - 2 - k) * (z ^ (d - 2) * (z⁻¹) ^ (d - 2 - k)) := by rw [hpow]
                _ = z ^ (d - 2) * (Ptilde.coeff (d - 2 - k) * (z⁻¹) ^ (d - 2 - k)) := by ring
          have hPinv : z ^ d * (Q.eval z⁻¹ * Ptilde.eval z⁻¹) = Q.eval z * Ptilde.eval z := by
            rw [← Polynomial.eval_mul, ← Polynomial.eval_mul, ← hPeq]
            exact palindromic_eval_inv hpal hz_pos.ne'
          have hQinv := hQ_eval_inv z hz_pos.ne'
          have hmul_eq : Q.eval z * Prev.eval z = Q.eval z * Ptilde.eval z := by
            rw [hPrev_eval]
            calc Q.eval z * (z ^ (d - 2) * Ptilde.eval z⁻¹)
                = (z ^ 2 * Q.eval z⁻¹) * (z ^ (d - 2) * Ptilde.eval z⁻¹) := by rw [hQinv]
              _ = z ^ d * (Q.eval z⁻¹ * Ptilde.eval z⁻¹) := by
                  rw [show z ^ 2 * Q.eval z⁻¹ * (z ^ (d - 2) * Ptilde.eval z⁻¹) =
                    (z ^ 2 * z ^ (d - 2)) * (Q.eval z⁻¹ * Ptilde.eval z⁻¹) by ring, ← pow_add,
                    show 2 + (d - 2) = d by omega]
              _ = Q.eval z * Ptilde.eval z := hPinv
          rw [Polynomial.eval_sub, sub_eq_zero]
          exact mul_left_cancel₀ hQ_ne hmul_eq
        have hsub_fin : (Set.Ioi u⁻¹).Finite := by
          refine Set.Finite.subset (Prev - Ptilde).roots.toFinset.finite_toSet ?_
          intro z hz
          simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
          exact hroots z hz
        exact hinf hsub_fin
      exact sub_eq_zero.mp hsub0
    intro k hk
    have hc := congrArg (fun R => R.coeff k) hPrev_eq
    dsimp [Prev] at hc
    change (Polynomial.lcoeff ℝ k) _ = _ at hc
    rw [map_sum] at hc
    have ht : ∀ j : ℕ, (Polynomial.lcoeff ℝ k)
        (Polynomial.C (Ptilde.coeff (d - 2 - j)) * Polynomial.X ^ j) =
        if k = j then Ptilde.coeff (d - 2 - j) else 0 := fun j => Polynomial.coeff_C_mul_X_pow _ _ _
    simp_rw [ht] at hc
    rw [Finset.sum_ite_eq] at hc
    simp only [Finset.mem_range.mpr (by omega : k < d - 1), ite_true] at hc
    exact hc
  have hPtilde0 : 0 < Ptilde.eval 0 := by
    have hQ0 : Q.eval 0 = 1 := by
      dsimp [Q]; simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rw [zero_sub, zero_sub, neg_mul_neg, mul_inv_cancel₀ hu_ne]
    have h := congrArg (fun R => R.eval 0) hPeq
    rw [Polynomial.eval_mul, hQ0, one_mul] at h
    linarith
  have hPtilde_zero : ∀ i : Fin (d - 2), Ptilde.eval (r i) = 0 := fun i => by
    dsimp [Ptilde]
    have hev : (∏ j : Fin (d - 2), (Polynomial.X - Polynomial.C (r j))).eval (r i) =
        ∏ j : Fin (d - 2), (r i - r j) := by
      change (Polynomial.evalRingHom (r i)) _ = _
      rw [map_prod]; refine Finset.prod_congr rfl (fun j _ => by simp)
    rw [Polynomial.eval_mul, hev, Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), mul_zero]
  have hPtilde_fac : Ptilde = Polynomial.C (Ptilde.coeff (d - 2)) *
      ∏ i : Fin (d - 2), (Polynomial.X - Polynomial.C (r i)) := by
    rw [hPtilde_lead]
  obtain ⟨γtilde, hγtilde_pos, hγtilde_eq⟩ :=
    strictly_gamma_pos_of_palindromic_neg_roots hPtilde_pal hPtilde0 r hmono hneg hPtilde_zero hPtilde_fac
  -- Multiply Ptilde = gammaExpansion (d - 2) γtilde by Q = (1 + X)^2 - C_u * X!
  let M : ℕ := d / 2
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  have hM_pred : (d - 2) / 2 = M - 1 := by dsimp [M]; omega
  let Cu : ℝ := (1 + u) ^ 2 / u
  have hCu_pos : 0 < Cu := div_pos (sq_pos_of_pos (by linarith)) hu0
  let γ : ℕ → ℝ := fun j =>
    (if j < M then γtilde j else 0) - (if 1 ≤ j then Cu * γtilde (j - 1) else 0)
  have hP_gamma : P = gammaExpansion d γ := by
    rw [hPeq, hQ_id, hγtilde_eq]
    unfold gammaExpansion
    rw [hM_pred, show M - 1 + 1 = M by omega, sub_mul, Finset.mul_sum, Finset.mul_sum]
    have hS1 : ∑ j ∈ Finset.range M,
        (1 + Polynomial.X) ^ 2 * (Polynomial.C (γtilde j) * Polynomial.X ^ j * (1 + Polynomial.X) ^ (d - 2 - 2 * j)) =
        ∑ j ∈ Finset.range (M + 1),
          Polynomial.C (if j < M then γtilde j else 0) * Polynomial.X ^ j * (1 + Polynomial.X) ^ (d - 2 * j) := by
      symm; rw [Finset.sum_range_succ]
      have hlast0 : Polynomial.C (if M < M then γtilde M else 0) *
          Polynomial.X ^ M * (1 + Polynomial.X) ^ (d - 2 * M) = 0 := by simp
      rw [hlast0, add_zero]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjlt : j < M := Finset.mem_range.mp hj
      simp only [hjlt, ↓reduceIte]
      have hpow : d - 2 * j = (d - 2 - 2 * j) + 2 := by dsimp [M] at hjlt; omega
      rw [hpow, pow_add]; ring
    have hS2 : ∑ j ∈ Finset.range M,
        (Polynomial.C Cu * Polynomial.X) *
          (Polynomial.C (γtilde j) * Polynomial.X ^ j * (1 + Polynomial.X) ^ (d - 2 - 2 * j)) =
        ∑ j ∈ Finset.range (M + 1),
          Polynomial.C (if 1 ≤ j then Cu * γtilde (j - 1) else 0) *
            Polynomial.X ^ j * (1 + Polynomial.X) ^ (d - 2 * j) := by
      symm; rw [Finset.sum_range_succ']
      have hfirst0 : Polynomial.C (if 1 ≤ 0 then Cu * γtilde (0 - 1) else 0) *
          Polynomial.X ^ 0 * (1 + Polynomial.X) ^ (d - 2 * 0) = 0 := by simp
      rw [hfirst0, add_zero]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjlt : j < M := Finset.mem_range.mp hj
      simp only [show 1 ≤ j + 1 by omega, ↓reduceIte, Nat.add_sub_cancel, map_mul, pow_succ]
      have hpow : d - 2 * (j + 1) = d - 2 - 2 * j := by omega
      rw [hpow]; ring
    rw [hS1, hS2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    dsimp [γ]; rw [map_sub]; ring
  have hγ_top_neg : γ (d / 2) < 0 := by
    change γ M < 0
    dsimp [γ]
    simp only [lt_irrefl, ↓reduceIte, hM1, zero_sub, neg_lt_zero]
    exact mul_pos hCu_pos (hγtilde_pos (M - 1) (by omega))
  refine ⟨⟨γ, hP_gamma, hγ_top_neg⟩, fun γ' hγ' => ?_⟩
  have heq : γ' (d / 2) = γ (d / 2) := gammaExpansion_unique (hγ'.symm.trans hP_gamma) (d / 2) le_rfl
  rw [heq]; exact hγ_top_neg

/-! ## 4. Task 3: Palindromic Mixed-Signature IVT & Two-Sided Phase Transition -/

/-- **Palindromic Mixed-Signature IVT Criterion (`d ≥ 2`):**
If `P : Polynomial ℝ` is palindromic of degree `d ≥ 2` with `P(0) > 0`, `P(1) < 0`, and
at `M = ⌊d / 2⌋` strictly decreasing strictly negative points `0 > pts 0 > ... > pts (M - 1) ≥ -1`
(corresponding to `z_1, ..., z_M`, deliberately NOT using `z_0 = 0`!), the signs alternate as
`0 < (-1)^j * P(pts j)` (`j = 0 .. M - 1`), then `HasMixedRootSignature d P` and `HasNegativeTopGamma d P`. -/
theorem mixed_signature_and_neg_top_gamma_of_palindromic_IVT {d : ℕ} (hd : 2 ≤ d)
    {P : Polynomial ℝ} (hpal : IsPalindromic d P) (hP0 : 0 < P.eval 0) (hP1 : P.eval 1 < 0)
    (pts : Fin (d / 2) → ℝ)
    (hpts_neg : ∀ j, pts j < 0)
    (hpts_ge : ∀ j, -1 ≤ pts j)
    (hpts_anti : StrictAnti pts)
    (hsign : ∀ j : Fin (d / 2), 0 < (-1 : ℝ) ^ j.1 * P.eval (pts j)) :
    HasMixedRootSignature d P ∧ HasNegativeTopGamma d P := by
  let M : ℕ := d / 2
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  let K : ℕ := M - 1
  -- Extract K = M - 1 roots in (-1, 0) between consecutive points pts j and pts (j + 1)
  have hexist_neg : ∀ j : Fin K, ∃ r : ℝ,
      pts ⟨j.1 + 1, by omega⟩ < r ∧ r < pts ⟨j.1, by omega⟩ ∧ P.eval r = 0 := by
    intro j
    let a : Fin M := ⟨j.1, by omega⟩
    let b : Fin M := ⟨j.1 + 1, by omega⟩
    have hlt : pts b < pts a := hpts_anti (show a < b from Nat.lt_succ_self j.1)
    have h1 := hsign a
    have h2 := hsign b
    have hcont : ContinuousOn (fun x => P.eval x) (Set.Icc (pts b) (pts a)) := P.continuous.continuousOn
    have hopp : (P.eval (pts b) < 0 ∧ 0 < P.eval (pts a)) ∨
                (0 < P.eval (pts b) ∧ P.eval (pts a) < 0) := by
      rcases Nat.even_or_odd j.1 with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hp1 : (-1 : ℝ) ^ a.1 = 1 := by dsimp [a]; simp [hm, ← two_mul, pow_mul]
        have hp2 : (-1 : ℝ) ^ b.1 = -1 := by dsimp [b]; simp [hm, pow_succ, ← two_mul, pow_mul]
        rw [hp1, one_mul] at h1; rw [hp2] at h2
        exact Or.inl ⟨by linarith, h1⟩
      · have hp1 : (-1 : ℝ) ^ a.1 = -1 := by dsimp [a]; simp [hm, pow_succ, pow_mul]
        have hp2 : (-1 : ℝ) ^ b.1 = 1 := by
          have : b.1 = 2 * (m + 1) := by dsimp [b]; omega
          rw [this, pow_mul]; norm_num
        rw [hp1] at h1; rw [hp2, one_mul] at h2
        exact Or.inr ⟨h2, by linarith⟩
    obtain ⟨r, hrIcc, hr0⟩ : ∃ r ∈ Set.Icc (pts b) (pts a), P.eval r = 0 := by
      rcases hopp with ⟨hneg, hpos⟩ | ⟨hpos, hneg⟩
      · exact intermediate_value_Icc hlt.le hcont ⟨hneg.le, hpos.le⟩
      · exact intermediate_value_Icc' hlt.le hcont ⟨hneg.le, hpos.le⟩
    have hr_ne1 : r ≠ pts b := by intro h; subst h; rcases hopp with ⟨hneg, _⟩ | ⟨hpos, _⟩ <;> linarith
    have hr_ne2 : r ≠ pts a := by intro h; subst h; rcases hopp with ⟨_, hpos⟩ | ⟨_, hneg⟩ <;> linarith
    exact ⟨r, lt_of_le_of_ne hrIcc.1 hr_ne1.symm, lt_of_le_of_ne hrIcc.2 hr_ne2, hr0⟩
  choose r_hi hr_gt hr_lt hr_zero using hexist_neg
  have hr_hi_bounds : ∀ j : Fin K, -1 < r_hi j ∧ r_hi j < 0 := fun j =>
    ⟨lt_of_le_of_lt (hpts_ge ⟨j.1 + 1, by omega⟩) (hr_gt j),
     lt_trans (hr_lt j) (hpts_neg ⟨j.1, by omega⟩)⟩
  have hr_hi_anti : StrictAnti r_hi := by
    intro a b hab
    have hle : pts ⟨b.1, by omega⟩ ≤ pts ⟨a.1 + 1, by omega⟩ :=
      hpts_anti.antitone (show (⟨a.1 + 1, by omega⟩ : Fin M) ≤ ⟨b.1, by omega⟩ from Nat.succ_le_of_lt hab)
    exact lt_trans (lt_of_lt_of_le (hr_lt b) hle) (hr_gt a)
  let r_in : Fin K → ℝ := fun j => r_hi (Fin.rev j)
  have hr_in_mono : StrictMono r_in := fun a b hab => hr_hi_anti (Fin.rev_lt_rev.mpr hab)
  have hr_in_bounds : ∀ j : Fin K, -1 < r_in j ∧ r_in j < 0 := fun j => hr_hi_bounds (Fin.rev j)
  have hr_in_zero : ∀ j : Fin K, P.eval (r_in j) = 0 := fun j => hr_zero (Fin.rev j)
  let r_out : Fin K → ℝ := fun j => (r_hi j)⁻¹
  have hr_out_lt : ∀ j : Fin K, r_out j < -1 := fun j => by
    have ⟨hgt, hlt⟩ := hr_hi_bounds j
    dsimp [r_out]
    have h1 : 1 < (-r_hi j)⁻¹ := (one_lt_inv₀ (by linarith)).mpr (by linarith)
    rw [inv_neg] at h1; linarith
  have hr_out_mono : StrictMono r_out := fun a b hab => by
    have hanti := hr_hi_anti hab
    have ha := (hr_hi_bounds a).2; have hb := (hr_hi_bounds b).2
    dsimp [r_out]
    have hinv := inv_strictAnti₀ (by linarith : 0 < -r_hi a) (by linarith : -r_hi a < -r_hi b)
    rw [inv_neg, inv_neg] at hinv; linarith
  have hr_out_zero : ∀ j : Fin K, P.eval (r_out j) = 0 := fun j => by
    have hne : r_hi j ≠ 0 := (hr_hi_bounds j).2.ne
    have h := palindromic_eval_inv hpal hne
    rw [hr_zero j] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero d hne)
  -- Extract positive root u ∈ (0, 1) via IVT on [0, 1] and its reciprocal u⁻¹ ∈ (1, ∞)
  have hcont01 : ContinuousOn (fun x => P.eval x) (Set.Icc 0 1) := P.continuous.continuousOn
  obtain ⟨u, huIcc, hu0_eval⟩ : ∃ u ∈ Set.Icc (0 : ℝ) 1, P.eval u = 0 :=
    intermediate_value_Icc' zero_le_one hcont01 ⟨hP1.le, hP0.le⟩
  have hu_pos : 0 < u := lt_of_le_of_ne huIcc.1 (by intro h; rw [← h] at hu0_eval; linarith)
  have hu_lt1 : u < 1 := lt_of_le_of_ne huIcc.2 (by intro h; rw [h] at hu0_eval; linarith)
  have huinv_gt1 : 1 < u⁻¹ := (one_lt_inv₀ hu_pos).mpr hu_lt1
  have huinv_eval : P.eval u⁻¹ = 0 := by
    have h := palindromic_eval_inv hpal hu_pos.ne'
    rw [hu0_eval] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero d hu_pos.ne')
  -- Leading coefficient and degree
  have hlead : P.coeff d = P.eval 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, ← hpal.2 0 (Nat.zero_le d), Nat.sub_zero]
  have hlead_pos : 0 < P.coeff d := by rw [hlead]; exact hP0
  have hP_deg : P.natDegree = d :=
    le_antisymm hpal.1 (Polynomial.le_natDegree_of_ne_zero hlead_pos.ne')
  -- Factorization helper from d - 2 distinct negative roots + u + u⁻¹
  have hfactor : ∀ (negR : Fin (d - 2) → ℝ), StrictMono negR → (∀ i, negR i < 0) →
      (∀ i, P.eval (negR i) = 0) →
      P = Polynomial.C (P.coeff d) *
        (Polynomial.X - Polynomial.C u) * (Polynomial.X - Polynomial.C u⁻¹) *
        ∏ i : Fin (d - 2), (Polynomial.X - Polynomial.C (negR i)) := by
    intro negR hmono hneg hzeros
    let Q : Polynomial ℝ :=
      (Polynomial.X - Polynomial.C u) * (Polynomial.X - Polynomial.C u⁻¹) *
      ∏ i : Fin (d - 2), (Polynomial.X - Polynomial.C (negR i))
    have hQmonic : Q.Monic :=
      ((Polynomial.monic_X_sub_C u).mul (Polynomial.monic_X_sub_C u⁻¹)).mul
        (Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _))
    have hQdeg : Q.natDegree = d := by
      dsimp [Q]
      have h1 : ((Polynomial.X - Polynomial.C u) * (Polynomial.X - Polynomial.C u⁻¹)).Monic :=
        (Polynomial.monic_X_sub_C u).mul (Polynomial.monic_X_sub_C u⁻¹)
      have h2 : (∏ i : Fin (d - 2), (Polynomial.X - Polynomial.C (negR i))).Monic :=
        Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
      rw [Polynomial.natDegree_mul h1.ne_zero h2.ne_zero,
        Polynomial.natDegree_mul (Polynomial.monic_X_sub_C u).ne_zero (Polynomial.monic_X_sub_C u⁻¹).ne_zero,
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C,
        Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
      simp; omega
    -- Pairwise coprimality of all d linear factors
    let fullR : Fin d → ℝ := fun i =>
      if h : i.1 < d - 2 then negR ⟨i.1, h⟩
      else if i.1 = d - 2 then u else u⁻¹
    have hfull_mono : StrictMono fullR := by
      intro a b hab
      dsimp [fullR]
      split_ifs with ha1 hb1 hb2 ha2 hb1' hb2' ha2'
      · exact hmono hab
      · exact lt_trans (hneg _) hu_pos
      · exact lt_trans (hneg _) (lt_trans zero_lt_one huinv_gt1)
      · omega
      · omega
      · exact lt_trans hu_lt1 huinv_gt1
      · omega
      · omega
      · omega
    have hfull_zero : ∀ i : Fin d, P.eval (fullR i) = 0 := by
      intro i; dsimp [fullR]; split_ifs with h1 h2
      · exact hzeros _
      · exact hu0_eval
      · exact huinv_eval
    have hQ_eq_full : Q = ∏ i : Fin d, (Polynomial.X - Polynomial.C (fullR i)) := by
      let last1 : Fin d := ⟨d - 1, by omega⟩
      let last2 : Fin d := ⟨d - 2, by omega⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last1)]
      have hmem2 : last2 ∈ Finset.univ.erase last1 :=
        Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp [last1, last2] at this; omega, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase last1) _ hmem2]
      have hl1 : fullR last1 = u⁻¹ := by dsimp [fullR, last1]; split_ifs <;> first | rfl | omega
      have hl2 : fullR last2 = u := by dsimp [fullR, last2]; split_ifs <;> first | rfl | omega
      rw [hl1, hl2]
      let e : Fin (d - 2) ≃ {i : Fin d // i ∈ (Finset.univ.erase last1).erase last2} :=
        { toFun := fun j => ⟨⟨j.1, by omega⟩, Finset.mem_erase.mpr
            ⟨fun h => by have := congrArg Fin.val h; dsimp [last2] at this; omega,
             Finset.mem_erase.mpr
              ⟨fun h => by have := congrArg Fin.val h; dsimp [last1] at this; omega, Finset.mem_univ _⟩⟩⟩
          invFun := fun x => ⟨x.1.1, by
            have h1 : x.1.1 ≠ d - 2 := fun h => (Finset.mem_erase.mp x.2).1 (Fin.ext h)
            have h2 : x.1.1 ≠ d - 1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp x.2).2).1 (Fin.ext h)
            omega⟩
          left_inv := fun j => by ext; rfl
          right_inv := fun x => by ext; rfl }
      rw [← Finset.prod_coe_sort ((Finset.univ.erase last1).erase last2), ← Equiv.prod_comp e]
      have hprod_congr : ∏ j : Fin (d - 2), (Polynomial.X - Polynomial.C (fullR (e j).1)) =
          ∏ j : Fin (d - 2), (Polynomial.X - Polynomial.C (negR j)) :=
        Finset.prod_congr rfl (fun j _ => by dsimp [e, fullR]; simp only [j.2, ite_true])
      rw [hprod_congr]; dsimp [Q]; ring
    have hdiv : Q ∣ P := by
      rw [hQ_eq_full]
      have hcop : Set.Pairwise (↑(Finset.univ : Finset (Fin d)))
          (fun i j => IsCoprime (Polynomial.X - Polynomial.C (fullR i))
                                (Polynomial.X - Polynomial.C (fullR j))) := fun i _ j _ hij =>
        Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (IsUnit.mk0 _ (sub_ne_zero.mpr (hfull_mono.injective.ne hij)))
      exact Finset.prod_dvd_of_coprime hcop (fun i _ => Polynomial.dvd_iff_isRoot.mpr (hfull_zero i))
    rcases hdiv with ⟨R, hPR⟩
    have hRne : R ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hPR
      have := hlead_pos.ne'; rw [hPR] at this; simp at this
    have hRdeg : R.natDegree = 0 := by
      have hdeg_mul : P.natDegree = Q.natDegree + R.natDegree := by
        rw [hPR, Polynomial.natDegree_mul hQmonic.ne_zero hRne]
      omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hRdeg] at hPR
    have hRc : R.coeff 0 = P.coeff d := by
      have hld := congrArg Polynomial.leadingCoeff hPR
      rw [Polynomial.leadingCoeff_mul, hQmonic.leadingCoeff, one_mul,
        Polynomial.leadingCoeff_C, Polynomial.leadingCoeff, hP_deg] at hld
      exact hld.symm
    rw [hRc, mul_comm] at hPR
    dsimp [Q] at hPR
    conv_lhs => rw [hPR]
    ring
  -- Assemble negR : Fin (d - 2) → ℝ for even and odd d
  have hmix : HasMixedRootSignature d P := by
    rcases Nat.even_or_odd d with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hdK : d - 2 = 2 * K := by dsimp [K, M]; omega
      let negR : Fin (d - 2) → ℝ := fun i =>
        if h : i.1 < K then r_out ⟨i.1, h⟩ else r_in ⟨i.1 - K, by omega⟩
      have hmono : StrictMono negR := by
        intro a b hab; dsimp [negR]
        split_ifs with ha hb hb
        · exact hr_out_mono hab
        · exact lt_trans (hr_out_lt _) (hr_in_bounds _).1
        · omega
        · exact hr_in_mono (show (⟨a.1 - K, _⟩ : Fin K) < ⟨b.1 - K, _⟩ by change a.1 - K < b.1 - K; omega)
      have hneg : ∀ i, negR i < 0 := fun i => by
        dsimp [negR]; split_ifs with h
        · linarith [hr_out_lt ⟨i.1, h⟩]
        · exact (hr_in_bounds _).2
      have hzeros : ∀ i, P.eval (negR i) = 0 := fun i => by
        dsimp [negR]; split_ifs with h
        · exact hr_out_zero ⟨i.1, h⟩
        · exact hr_in_zero _
      exact ⟨hlead_pos.ne', negR, u, hmono, hneg, hu_pos, hu_lt1, hzeros, hu0_eval, huinv_eval,
        hfactor negR hmono hneg hzeros⟩
    · have hdK : d - 2 = 2 * K + 1 := by dsimp [K, M]; omega
      have hneg1 : P.eval (-1) = 0 := palindromic_eval_neg_one_of_odd hpal ⟨m, hm⟩
      let negR : Fin (d - 2) → ℝ := fun i =>
        if h1 : i.1 < K then r_out ⟨i.1, h1⟩
        else if h2 : i.1 = K then -1
        else r_in ⟨i.1 - (K + 1), by omega⟩
      have hmono : StrictMono negR := by
        intro a b hab; dsimp [negR]
        split_ifs with ha1 hb1 hb2 ha2 hb1' hb2' ha2'
        · exact hr_out_mono hab
        · exact hr_out_lt _
        · exact lt_trans (hr_out_lt _) (hr_in_bounds _).1
        · omega
        · omega
        · exact (hr_in_bounds _).1
        · omega
        · omega
        · exact hr_in_mono (show (⟨a.1 - (K + 1), _⟩ : Fin K) < ⟨b.1 - (K + 1), _⟩ by
            change a.1 - (K + 1) < b.1 - (K + 1); omega)
      have hneg : ∀ i, negR i < 0 := fun i => by
        dsimp [negR]; split_ifs with h1 h2
        · linarith [hr_out_lt ⟨i.1, h1⟩]
        · norm_num
        · exact (hr_in_bounds _).2
      have hzeros : ∀ i, P.eval (negR i) = 0 := fun i => by
        dsimp [negR]; split_ifs with h1 h2
        · exact hr_out_zero ⟨i.1, h1⟩
        · exact hneg1
        · exact hr_in_zero _
      exact ⟨hlead_pos.ne', negR, u, hmono, hneg, hu_pos, hu_lt1, hzeros, hu0_eval, huinv_eval,
        hfactor negR hmono hneg hzeros⟩
  exact ⟨hmix, gamma_top_sign_from_root_signature hd hpal hP0 hmix⟩

/-- **Positive Branch (`∀ λ > 0`):** For EVERY fixed `λ > 0`, there exists `d₀ ≥ 1` such that
for ALL `d ≥ d₀`, `hStar_pencil d λ` has `d` distinct strictly negative real roots (signature `(d, 0, 0)`)
and is strictly `γ`-positive. -/
theorem positive_lambda_asymptotic {lam : ℝ} (hlam : 0 < lam) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      HasDistinctNegRealRoots d (hStar_pencil d lam) ∧
      IsStrictlyGammaPositive d (hStar_pencil d lam) := by
  by_cases hge1 : 1 ≤ lam
  · exact ⟨1, le_rfl, fun d hd => semi_infinite_pencil_real_rooted_and_gamma_pos d hd lam hge1⟩
  · have hlt1 : lam < 1 := lt_of_not_ge hge1
    have hthresh_pos : 0 < lam / (1 - lam) := div_pos hlam (by linarith)
    have hev := (lemmaB_decay_tendsto_zero.eventually (gt_mem_nhds hthresh_pos))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨max N 63, by omega, fun d hd => ?_⟩
    have hd63 : 63 ≤ d := le_trans (le_max_right N 63) hd
    have hdec : (4 : ℝ) / 5 * Real.exp (-((529 : ℝ) / 3200 * ((d : ℝ) - 63))) < lam / (1 - lam) :=
      hN d (le_trans (le_max_left N 63) hd)
    let pts : Fin (d / 2 + 1) → ℝ := fun k => trigPoint d k.1
    have hpts0 : pts 0 ≤ 0 := by dsimp [pts, trigPoint, trigRatio]; simp
    have hpts_ge : ∀ k : Fin (d / 2 + 1), -1 ≤ pts k := fun k => by
      dsimp [pts, trigPoint]
      rcases Nat.eq_zero_or_pos k.1 with h0 | hpos
      · rw [h0]; unfold trigRatio; simp
      · have ⟨hr0, hr1⟩ := trigRatio_bounds hpos (Nat.lt_succ_iff.mp k.2)
        have hpow : (trigRatio d k.1) ^ (d + 1) ≤ 1 := by simpa using pow_le_pow_left₀ hr0.le hr1 (d + 1)
        linarith
    have hpts_anti : StrictAnti pts := fun a b hab => by
      dsimp [pts, trigPoint]
      have hlt := trigRatio_strictMono (d := d) hab (Nat.lt_succ_iff.mp b.2)
      have ha_nn : 0 ≤ trigRatio d a.1 := by
        rcases Nat.eq_zero_or_pos a.1 with h0 | hpos
        · rw [h0]; unfold trigRatio; simp
        · exact (trigRatio_bounds hpos (Nat.lt_succ_iff.mp a.2)).1.le
      have hpow : (trigRatio d a.1) ^ (d + 1) < (trigRatio d b.1) ^ (d + 1) :=
        pow_lt_pow_left₀ hlt ha_nn (Nat.succ_ne_zero d)
      linarith
    refine real_rooted_and_gamma_pos_of_palindromic_IVT (by omega)
      (hStar_pencil_palindromic d lam) ?_ pts hpts0 hpts_ge hpts_anti ?_
    · rw [← Polynomial.coeff_zero_eq_eval_zero, hStar_pencil_coeff_zero]; norm_num
    · intro k
      rcases Nat.eq_zero_or_pos k.1 with h0 | hpos
      · have hk0 : pts k = 0 := by dsimp [pts, trigPoint, trigRatio]; rw [h0]; simp
        rw [h0, hk0, pow_zero, one_mul, ← Polynomial.coeff_zero_eq_eval_zero, hStar_pencil_coeff_zero]
        norm_num
      · have ⟨hT_pos, hQ_le⟩ := lemmaB_exponential_decay hd63 hpos (Nat.lt_succ_iff.mp k.2)
        have hT_abs : |(hStar_T d).eval (pts k)| = (-1 : ℝ) ^ k.1 * (hStar_T d).eval (pts k) := by
          rw [← abs_of_pos hT_pos, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have hQ_lt : |(hStar_Q d).eval (pts k)| <
            (lam / (1 - lam)) * ((-1 : ℝ) ^ k.1 * (hStar_T d).eval (pts k)) := by
          calc |(hStar_Q d).eval (pts k)|
              ≤ (4 : ℝ) / 5 * Real.exp (-((529 : ℝ) / 3200 * ((d : ℝ) - 63))) *
                  |(hStar_T d).eval (pts k)| := hQ_le
            _ = (4 : ℝ) / 5 * Real.exp (-((529 : ℝ) / 3200 * ((d : ℝ) - 63))) *
                  ((-1 : ℝ) ^ k.1 * (hStar_T d).eval (pts k)) := by rw [hT_abs]
            _ < (lam / (1 - lam)) * ((-1 : ℝ) ^ k.1 * (hStar_T d).eval (pts k)) :=
                mul_lt_mul_of_pos_right hdec hT_pos
        have hQ_bound : -((1 - lam) * |(hStar_Q d).eval (pts k)|) ≤
            (1 - lam) * ((-1 : ℝ) ^ k.1 * (hStar_Q d).eval (pts k)) := by
          have habs : -|(hStar_Q d).eval (pts k)| ≤ (-1 : ℝ) ^ k.1 * (hStar_Q d).eval (pts k) := by
            have := neg_abs_le ((-1 : ℝ) ^ k.1 * (hStar_Q d).eval (pts k))
            rwa [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at this
          have := mul_le_mul_of_nonneg_left habs (by linarith : 0 ≤ 1 - lam)
          linarith
        have hmul1 : (1 - lam) * |(hStar_Q d).eval (pts k)| <
            lam * ((-1 : ℝ) ^ k.1 * (hStar_T d).eval (pts k)) := by
          have h := mul_lt_mul_of_pos_left hQ_lt (by linarith : 0 < 1 - lam)
          rwa [← mul_assoc, mul_div_cancel₀ _ (by linarith : 1 - lam ≠ 0)] at h
        have heval_p : (-1 : ℝ) ^ k.1 * (hStar_pencil d lam).eval (pts k) =
            (1 - lam) * ((-1 : ℝ) ^ k.1 * (hStar_Q d).eval (pts k)) +
            lam * ((-1 : ℝ) ^ k.1 * (hStar_T d).eval (pts k)) := by
          unfold hStar_pencil
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; ring
        rw [heval_p]; linarith

/-- **Negative Branch (`∀ λ < 0`):** For EVERY fixed `λ < 0`, there exists `d₁ ≥ 2` such that
for ALL `d ≥ d₁`, `hStar_pencil d λ` has `d` distinct real roots with mixed signature
`(d - 2, 2, 0)` (`d - 2` negative + 2 positive reciprocal roots) and strictly negative top
`γ`-coefficient `γ_{⌊d/2⌋} < 0`. -/
theorem negative_lambda_asymptotic {lam : ℝ} (hlam : lam < 0) :
    ∃ d₁ : ℕ, 2 ≤ d₁ ∧ ∀ d : ℕ, d₁ ≤ d →
      HasMixedRootSignature d (hStar_pencil d lam) ∧
      HasNegativeTopGamma d (hStar_pencil d lam) := by
  let a : ℝ := -lam
  have ha : 0 < a := neg_pos.mpr hlam
  have hthresh_pos : 0 < a / (1 + a) := div_pos ha (by linarith)
  have hev_eps := lemmaB_decay_tendsto_zero.eventually (gt_mem_nhds hthresh_pos)
  have hev_rho := volume_ratio_tendsto_zero.eventually (gt_mem_nhds hthresh_pos)
  rw [Filter.eventually_atTop] at hev_eps hev_rho
  obtain ⟨N₁, hN₁⟩ := hev_eps
  obtain ⟨N₂, hN₂⟩ := hev_rho
  refine ⟨max (max N₁ N₂) 63, by omega, fun d hd => ?_⟩
  have hd63 : 63 ≤ d := le_trans (le_max_right _ 63) hd
  have hdN₁ : N₁ ≤ d := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ 63)) hd
  have hdN₂ : N₂ ≤ d := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ 63)) hd
  have hdec := hN₁ d hdN₁
  have hrho := hN₂ d hdN₂
  have hP0 : 0 < (hStar_pencil d lam).eval 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, hStar_pencil_coeff_zero]; norm_num
  have hP1 : (hStar_pencil d lam).eval 1 < 0 := by
    have hT1_pos : 0 < (hStar_T d).eval 1 := by rw [hStar_T_eval_one]; positivity
    have hQ1_lt : (hStar_Q d).eval 1 < (a / (1 + a)) * (hStar_T d).eval 1 := by
      rwa [div_lt_iff₀ hT1_pos] at hrho
    have hmul : (1 + a) * (hStar_Q d).eval 1 < a * (hStar_T d).eval 1 := by
      have h := mul_lt_mul_of_pos_left hQ1_lt (by linarith : 0 < 1 + a)
      rwa [← mul_assoc, mul_div_cancel₀ _ (by linarith : 1 + a ≠ 0)] at h
    have hev1 : (hStar_pencil d lam).eval 1 =
        (1 + a) * (hStar_Q d).eval 1 - a * (hStar_T d).eval 1 := by
      unfold hStar_pencil; dsimp [a]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; ring
    rw [hev1]; linarith
  -- Use strictly negative test points pts j = trigPoint d (j + 1) (deliberately NOT z_0 = 0!)
  let pts : Fin (d / 2) → ℝ := fun j => trigPoint d (j.1 + 1)
  have hpts_neg : ∀ j : Fin (d / 2), pts j < 0 := fun j => by
    dsimp [pts, trigPoint]
    have ⟨hr0, _⟩ := trigRatio_bounds (d := d) (k := j.1 + 1) (by omega) (by have := j.2; omega)
    have := pow_pos hr0 (d + 1)
    linarith
  have hpts_ge : ∀ j : Fin (d / 2), -1 ≤ pts j := fun j => by
    dsimp [pts, trigPoint]
    have ⟨hr0, hr1⟩ := trigRatio_bounds (d := d) (k := j.1 + 1) (by omega) (by have := j.2; omega)
    have hpow : (trigRatio d (j.1 + 1)) ^ (d + 1) ≤ 1 := by simpa using pow_le_pow_left₀ hr0.le hr1 (d + 1)
    linarith
  have hpts_anti : StrictAnti pts := fun x y hxy => by
    dsimp [pts, trigPoint]
    have hlt := trigRatio_strictMono (d := d) (Nat.add_lt_add_right hxy 1) (by have := y.2; omega)
    have hx_nn : 0 ≤ trigRatio d (x.1 + 1) :=
      (trigRatio_bounds (d := d) (k := x.1 + 1) (by omega) (by have := x.2; omega)).1.le
    have hpow : (trigRatio d (x.1 + 1)) ^ (d + 1) < (trigRatio d (y.1 + 1)) ^ (d + 1) :=
      pow_lt_pow_left₀ hlt hx_nn (Nat.succ_ne_zero d)
    linarith
  refine mixed_signature_and_neg_top_gamma_of_palindromic_IVT (by omega)
    (hStar_pencil_palindromic d lam) hP0 hP1 pts hpts_neg hpts_ge hpts_anti ?_
  intro j
  have ⟨hT_pos, hQ_le⟩ := lemmaB_exponential_decay hd63 (k := j.1 + 1) (by omega) (by have := j.2; omega)
  have hT_abs : |(hStar_T d).eval (pts j)| = (-1 : ℝ) ^ (j.1 + 1) * (hStar_T d).eval (pts j) := by
    rw [← abs_of_pos hT_pos, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hQ_lt : |(hStar_Q d).eval (pts j)| <
      (a / (1 + a)) * ((-1 : ℝ) ^ (j.1 + 1) * (hStar_T d).eval (pts j)) := by
    calc |(hStar_Q d).eval (pts j)|
        ≤ (4 : ℝ) / 5 * Real.exp (-((529 : ℝ) / 3200 * ((d : ℝ) - 63))) *
            |(hStar_T d).eval (pts j)| := hQ_le
      _ = (4 : ℝ) / 5 * Real.exp (-((529 : ℝ) / 3200 * ((d : ℝ) - 63))) *
            ((-1 : ℝ) ^ (j.1 + 1) * (hStar_T d).eval (pts j)) := by rw [hT_abs]
      _ < (a / (1 + a)) * ((-1 : ℝ) ^ (j.1 + 1) * (hStar_T d).eval (pts j)) :=
          mul_lt_mul_of_pos_right hdec hT_pos
  have hmul : (1 + a) * |(hStar_Q d).eval (pts j)| <
      a * ((-1 : ℝ) ^ (j.1 + 1) * (hStar_T d).eval (pts j)) := by
    have h := mul_lt_mul_of_pos_left hQ_lt (by linarith : 0 < 1 + a)
    rwa [← mul_assoc, mul_div_cancel₀ _ (by linarith : 1 + a ≠ 0)] at h
  have hQ_ub : (-1 : ℝ) ^ (j.1 + 1) * (hStar_Q d).eval (pts j) ≤ |(hStar_Q d).eval (pts j)| := by
    have := le_abs_self ((-1 : ℝ) ^ (j.1 + 1) * (hStar_Q d).eval (pts j))
    rwa [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at this
  have hQ_scaled : (1 + a) * ((-1 : ℝ) ^ (j.1 + 1) * (hStar_Q d).eval (pts j)) ≤
      (1 + a) * |(hStar_Q d).eval (pts j)| := mul_le_mul_of_nonneg_left hQ_ub (by linarith)
  have heval_p : (-1 : ℝ) ^ j.1 * (hStar_pencil d lam).eval (pts j) =
      a * ((-1 : ℝ) ^ (j.1 + 1) * (hStar_T d).eval (pts j)) -
      (1 + a) * ((-1 : ℝ) ^ (j.1 + 1) * (hStar_Q d).eval (pts j)) := by
    unfold hStar_pencil; dsimp [a]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, pow_succ]
    ring
  rw [heval_p]; linarith

/-- **Flagship ADOMAH v3.1 Theorem: Two-Sided Asymptotic Real-Rootedness & Root-Signature Phase Transition.**
1. For EVERY fixed `λ > 0`, `∃ d₀ ≥ 1, ∀ d ≥ d₀`: `h*_λ` has `d` distinct strictly negative real roots
   (signature `(d, 0, 0)`) and is strictly `γ`-positive.
2. For EVERY fixed `λ < 0`, `∃ d₁ ≥ 2, ∀ d ≥ d₁`: `h*_λ` has `d` distinct real roots with mixed signature
   `(d - 2, 2, 0)` (`d - 2` negative + 2 positive reciprocal roots) and strictly negative top `γ`-coefficient. -/
theorem two_sided_asymptotic_phase_transition :
    (∀ lam : ℝ, 0 < lam →
      ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
        HasDistinctNegRealRoots d (hStar_pencil d lam) ∧
        IsStrictlyGammaPositive d (hStar_pencil d lam)) ∧
    (∀ lam : ℝ, lam < 0 →
      ∃ d₁ : ℕ, 2 ≤ d₁ ∧ ∀ d : ℕ, d₁ ≤ d →
        HasMixedRootSignature d (hStar_pencil d lam) ∧
        HasNegativeTopGamma d (hStar_pencil d lam)) :=
  ⟨fun _ h => positive_lambda_asymptotic h, fun _ h => negative_lambda_asymptotic h⟩

end StellatedTower.Ehrhart
