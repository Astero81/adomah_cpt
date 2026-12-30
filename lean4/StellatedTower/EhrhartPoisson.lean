import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# StellatedTower.EhrhartPoisson — Exact Cotangent-Poisson Bound on `altHalfSum j α`

Using Mathlib's already-proved `pi_mul_cot_pi_q_exp` and
`iteratedDerivWithin_cot_pi_mul_eq_mul_tsum_zpow` from
`Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent`, we prove with ZERO
Fourier-transform or contour-integration boilerplate:

For every `α > 0`, let `R = √(π² + α²)` and
  `altHalfSum j α = ∑' t : ℕ, (-1)^t * (t + 1/2)^j * exp(-α * (t + 1/2))`.
Then:
  * `|altHalfSum 0 α| ≤ 1 / 2`
  * For all `j ≥ 1`: `|altHalfSum j α| ≤ 2 * j! * (1 + R / 4) / R^(j + 1)`.
-/

namespace StellatedTower.Ehrhart

open Real Complex Filter Topology
open scoped UpperHalfPlane BigOperators Nat

local notation "ℍₒ" => UpperHalfPlane.upperHalfPlaneSet

/-- Alternating half-integer moment series
`∑' t : ℕ, (-1)^t * (t + 1/2)^j * exp(-α * (t + 1/2))`. -/
noncomputable def altHalfSum (j : ℕ) (α : ℝ) : ℝ :=
  ∑' t : ℕ, (-1 : ℝ) ^ t * ((t : ℝ) + 1 / 2) ^ j * Real.exp (-α * ((t : ℝ) + 1 / 2))

/-! ## 1. Elementary `j = 0` Bound and Summability -/

lemma summable_altHalfSum_norm (j : ℕ) {α : ℝ} (hα : 0 < α) :
    Summable (fun t : ℕ => ((t : ℝ) + 1 / 2) ^ j * Real.exp (-α * ((t : ℝ) + 1 / 2))) := by
  -- Compare with geometric series via exp(u) ≥ u^(j+2) / (j+2)!
  have h1 : ∀ t : ℕ, ((t : ℝ) + 1 / 2) ^ j * Real.exp (-α * ((t : ℝ) + 1 / 2)) ≤
      ((Nat.factorial (j + 2) : ℝ) / α ^ (j + 2)) * ((t : ℝ) + 1 / 2)⁻¹ ^ 2 := by
    intro t
    have ht : 0 < (t : ℝ) + 1 / 2 := by positivity
    have hu : 0 ≤ α * ((t : ℝ) + 1 / 2) := by positivity
    have hexp := Real.pow_div_factorial_le_exp (α * ((t : ℝ) + 1 / 2)) hu (j + 2)
    have hexp_pos : 0 < Real.exp (α * ((t : ℝ) + 1 / 2)) := Real.exp_pos _
    rw [show -α * ((t : ℝ) + 1 / 2) = -(α * ((t : ℝ) + 1 / 2)) by ring, Real.exp_neg]
    rw [mul_inv_le_iff₀ hexp_pos]
    calc ((t : ℝ) + 1 / 2) ^ j
        = ((Nat.factorial (j + 2) : ℝ) / α ^ (j + 2)) * ((t : ℝ) + 1 / 2)⁻¹ ^ 2 *
          ((α * ((t : ℝ) + 1 / 2)) ^ (j + 2) / (Nat.factorial (j + 2) : ℝ)) := by
            have hfac : (Nat.factorial (j + 2) : ℝ) ≠ 0 := by positivity
            have ha : α ^ (j + 2) ≠ 0 := by positivity
            have htn : ((t : ℝ) + 1 / 2) ≠ 0 := ht.ne'
            rw [mul_pow]
            field_simp [hfac, ha, htn]
            ring
      _ ≤ ((Nat.factorial (j + 2) : ℝ) / α ^ (j + 2)) * ((t : ℝ) + 1 / 2)⁻¹ ^ 2 *
          Real.exp (α * ((t : ℝ) + 1 / 2)) := by
            gcongr
  have hsum_inv : Summable (fun t : ℕ => ((t : ℝ) + 1 / 2)⁻¹ ^ 2) := by
    have hbase : Summable (fun t : ℕ => ((t + 1 : ℕ) : ℝ)⁻¹ ^ 2) := by
      have := (Real.summable_nat_pow_inv.mpr (show 1 < 2 by omega))
      rw [← summable_nat_add_iff 1] at this
      simpa [inv_pow] using this
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun t => ?_) (hbase.mul_left 4)
    have hle : ((t + 1 : ℕ) : ℝ) ≤ 2 * ((t : ℝ) + 1 / 2) := by push_cast; linarith
    have ht : 0 < (t : ℝ) + 1 / 2 := by positivity
    have ht1 : 0 < ((t + 1 : ℕ) : ℝ) := by positivity
    have hinv : ((t : ℝ) + 1 / 2)⁻¹ ≤ 2 * ((t + 1 : ℕ) : ℝ)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ ht]
      calc (1 : ℝ) = ((t + 1 : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ)⁻¹ := (mul_inv_cancel₀ ht1.ne').symm
        _ ≤ (2 * ((t : ℝ) + 1 / 2)) * ((t + 1 : ℕ) : ℝ)⁻¹ := by gcongr
        _ = 2 * ((t + 1 : ℕ) : ℝ)⁻¹ * ((t : ℝ) + 1 / 2) := by ring
    calc ((t : ℝ) + 1 / 2)⁻¹ ^ 2 ≤ (2 * ((t + 1 : ℕ) : ℝ)⁻¹) ^ 2 := by gcongr
      _ = 4 * ((t + 1 : ℕ) : ℝ)⁻¹ ^ 2 := by ring
  refine Summable.of_nonneg_of_le (fun _ => by positivity) h1 ?_
  exact hsum_inv.mul_left _

lemma summable_altHalfSum (j : ℕ) {α : ℝ} (hα : 0 < α) :
    Summable (fun t : ℕ => (-1 : ℝ) ^ t * ((t : ℝ) + 1 / 2) ^ j * Real.exp (-α * ((t : ℝ) + 1 / 2))) := by
  refine Summable.of_norm ?_
  refine (summable_altHalfSum_norm j hα).congr (fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)]

/-- Bound for `j = 0`: `|altHalfSum 0 α| ≤ 1 / 2` for all `α > 0`. -/
theorem altHalfSum_zero_bound {α : ℝ} (hα : 0 < α) :
    |altHalfSum 0 α| ≤ 1 / 2 := by
  have heq : altHalfSum 0 α = Real.exp (-α / 2) * (1 + Real.exp (-α))⁻¹ := by
    unfold altHalfSum
    have hterm : ∀ t : ℕ, (-1 : ℝ) ^ t * ((t : ℝ) + 1 / 2) ^ 0 * Real.exp (-α * ((t : ℝ) + 1 / 2)) =
        Real.exp (-α / 2) * (-Real.exp (-α)) ^ t := by
      intro t
      rw [pow_zero, mul_one, show (-Real.exp (-α)) = (-1 : ℝ) * Real.exp (-α) by ring,
        mul_pow, ← Real.exp_natCast_mul]
      rw [show -α * ((t : ℝ) + 1 / 2) = -α / 2 + (t : ℝ) * (-α) by ring, Real.exp_add]
      ring
    simp_rw [hterm, tsum_mul_left]
    have hlt1 : ‖-Real.exp (-α)‖ < 1 := by
      rw [norm_neg, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
      linarith
    rw [tsum_geometric_of_norm_lt_one hlt1, sub_neg_eq_add]
  rw [heq, abs_of_pos (by positivity)]
  rw [mul_inv_le_iff₀ (by positivity)]
  have hsq : 0 ≤ (Real.exp (-α / 2) - 1) ^ 2 := sq_nonneg _
  have h2 : Real.exp (-α) = Real.exp (-α / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  nlinarith

/-! ## 2. Cotangent–Odd-Exponential Identity on the Upper Half-Plane -/

/-- `F_cot z = π cot(π z / 2) - π cot(π z)`. -/
private noncomputable def F_cot (z : ℂ) : ℂ :=
  (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (z / 2)) - (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z)

/-- Odd-frequency exponential series `-2πi ∑_{k=0}^∞ exp(πi(2k+1)z)`. -/
private noncomputable def G_odd (z : ℂ) : ℂ :=
  -2 * (Real.pi : ℂ) * I * ∑' k : ℕ, Complex.exp ((Real.pi : ℂ) * I * ((2 * k + 1 : ℕ) : ℂ) * z)

private lemma norm_exp_pi_I_lt_one {z : ℂ} (hz : z ∈ ℍₒ) :
    ‖Complex.exp ((Real.pi : ℂ) * I * z)‖ < 1 := by
  have him : 0 < z.im := hz
  rw [Complex.norm_exp]
  have hre : ((Real.pi : ℂ) * I * z).re = -Real.pi * z.im := by
    simp [mul_assoc, Complex.mul_re, Complex.I_re, Complex.I_im]
  rw [hre, Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos]

private lemma F_cot_eq_G_odd {z : ℂ} (hz : z ∈ ℍₒ) : F_cot z = G_odd z := by
  let zH : ℍ := ⟨z, hz⟩
  have hzh : 0 < (z / 2).im := by
    have : (z / 2).im = z.im / 2 := by simp
    rw [this]; exact half_pos hz
  let zhH : ℍ := ⟨z / 2, hzh⟩
  have h1 := pi_mul_cot_pi_q_exp zhH
  have h2 := pi_mul_cot_pi_q_exp zH
  let q : ℂ := Complex.exp ((Real.pi : ℂ) * I * z)
  have hq_norm : ‖q‖ < 1 := norm_exp_pi_I_lt_one hz
  have hq1 : Complex.exp (2 * (Real.pi : ℂ) * I * (zhH : ℂ)) = q := by
    dsimp [q, zhH]; congr 1; ring
  have hq2 : Complex.exp (2 * (Real.pi : ℂ) * I * (zH : ℂ)) = q ^ 2 := by
    dsimp [q, zH]; rw [sq, ← Complex.exp_add]; congr 1; ring
  rw [hq1] at h1
  rw [hq2] at h2
  have hsum_q : Summable (fun n : ℕ => q ^ n) := summable_geometric_of_norm_lt_one hq_norm
  have hsum_even : Summable (fun k : ℕ => q ^ (2 * k)) := by
    have : (fun k : ℕ => q ^ (2 * k)) = fun k : ℕ => (q ^ 2) ^ k := funext (fun k => pow_mul q 2 k)
    rw [this]
    exact summable_geometric_of_norm_lt_one (by rw [norm_pow]; nlinarith [norm_nonneg q])
  have hsum_odd : Summable (fun k : ℕ => q ^ (2 * k + 1)) := by
    have : (fun k : ℕ => q ^ (2 * k + 1)) = fun k : ℕ => q * (q ^ 2) ^ k :=
      funext (fun k => by rw [pow_succ, pow_mul]; ring)
    rw [this]
    exact (summable_geometric_of_norm_lt_one (by rw [norm_pow]; nlinarith [norm_nonneg q])).mul_left q
  have hsplit : (∑' n : ℕ, q ^ n) = (∑' k : ℕ, q ^ (2 * k)) + ∑' k : ℕ, q ^ (2 * k + 1) :=
    (tsum_even_add_odd hsum_even hsum_odd).symm
  have hpow2 : (∑' n : ℕ, (q ^ 2) ^ n) = ∑' k : ℕ, q ^ (2 * k) := by
    congr 1; ext k; rw [← pow_mul]
  have hodd_exp : ∀ k : ℕ, q ^ (2 * k + 1) =
      Complex.exp ((Real.pi : ℂ) * I * ((2 * k + 1 : ℕ) : ℂ) * z) := by
    intro k
    dsimp [q]
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  unfold F_cot G_odd
  change (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (zhH : ℂ)) -
      (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (zH : ℂ)) = _
  rw [h1, h2, hpow2, hsplit]
  simp_rw [← hodd_exp]
  ring

/-! ## 3. `j`-th Derivative of `F_cot` and `G_odd` on `ℍₒ` -/

private lemma tsum_sum_eq {α β M : Type*} [AddCommGroup M] [TopologicalSpace M]
    [T2Space M] [IsTopologicalAddGroup M] {f : α ⊕ β → M}
    (hl : Summable (fun a => f (Sum.inl a))) (hr : Summable (fun b => f (Sum.inr b))) :
    (∑' s : α ⊕ β, f s) = (∑' a : α, f (Sum.inl a)) + (∑' b : β, f (Sum.inr b)) := by
  let fl : α ⊕ β → M := fun s => match s with | Sum.inl a => f (Sum.inl a) | Sum.inr _ => 0
  let fr : α ⊕ β → M := fun s => match s with | Sum.inl _ => 0 | Sum.inr b => f (Sum.inr b)
  have hfl : HasSum fl (∑' a, f (Sum.inl a)) :=
    (Function.Injective.hasSum_iff Sum.inl_injective (fun s hs => by
      cases s with
      | inl a => exact absurd ⟨a, rfl⟩ hs
      | inr _ => rfl)).mp hl.hasSum
  have hfr : HasSum fr (∑' b, f (Sum.inr b)) :=
    (Function.Injective.hasSum_iff Sum.inr_injective (fun s hs => by
      cases s with
      | inl _ => rfl
      | inr b => exact absurd ⟨b, rfl⟩ hs)).mp hr.hasSum
  have hsum : HasSum f ((∑' a, f (Sum.inl a)) + (∑' b, f (Sum.inr b))) := by
    refine (hfl.add hfr).congr_fun (fun s => ?_)
    cases s <;> simp [fl, fr]
  exact hsum.tsum_eq

private def equivNatSumNatInt : ℕ ⊕ ℕ ≃ ℤ where
  toFun s := match s with | Sum.inl r => (r : ℤ) | Sum.inr r => -((r : ℤ) + 1)
  invFun n := if 0 ≤ n then Sum.inl n.toNat else Sum.inr (-n - 1).toNat
  left_inv s := by
    cases s with
    | inl r => simp
    | inr r =>
      have hneg : ¬ (0 ≤ -((r : ℤ) + 1)) := by omega
      simp only [hneg, ↓reduceIte]
      congr 1; omega
  right_inv n := by
    dsimp; split_ifs with h <;> (dsimp; omega)

private lemma tsum_int_even_symm {g : ℤ → ℝ} {f : ℕ → ℝ}
    (hf : Summable f) (hpos : ∀ r : ℕ, g r = f r) (hneg : ∀ r : ℕ, g (-((r : ℤ) + 1)) = f r) :
    (∑' n : ℤ, g n) = 2 * ∑' r : ℕ, f r := by
  have hl : Summable (fun r : ℕ => g (equivNatSumNatInt (Sum.inl r))) :=
    hf.congr (fun r => (hpos r).symm)
  have hr : Summable (fun r : ℕ => g (equivNatSumNatInt (Sum.inr r))) :=
    hf.congr (fun r => (hneg r).symm)
  rw [← equivNatSumNatInt.tsum_eq g, tsum_sum_eq (f := fun s => g (equivNatSumNatInt s)) hl hr]
  have h1 : (∑' r : ℕ, g (equivNatSumNatInt (Sum.inl r))) = ∑' r : ℕ, f r :=
    tsum_congr (fun r => hpos r)
  have h2 : (∑' r : ℕ, g (equivNatSumNatInt (Sum.inr r))) = ∑' r : ℕ, f r :=
    tsum_congr (fun r => hneg r)
  rw [h1, h2]; ring

private lemma iteratedDerivWithin_exp_mul (c : ℂ) (k : ℕ) :
    Set.EqOn (iteratedDerivWithin k (fun z : ℂ => Complex.exp (c * z)) ℍₒ)
      (fun z => c ^ k * Complex.exp (c * z)) ℍₒ := by
  intro z hz
  rw [iteratedDerivWithin_of_isOpen UpperHalfPlane.isOpen_upperHalfPlaneSet hz]
  have h := congrFun (iteratedDeriv_comp_const_mul (n := k) (Complex.contDiff_exp.of_le le_top) c) z
  simpa using h

private lemma summable_pow_mul_geom_real (l : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ => ((2 * k + 1 : ℕ) : ℝ) ^ l * r ^ (2 * k + 1)) := by
  by_cases hr_zero : r = 0
  · subst hr_zero
    refine (summable_zero : Summable (fun _ : ℕ => (0 : ℝ))).congr (fun k => ?_)
    simp [zero_pow (Nat.succ_ne_zero (2 * k))]
  have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
  have hlog : 0 < -Real.log r := by
    rw [neg_pos]; exact Real.log_neg hr_pos hr1
  have h := summable_altHalfSum_norm l (α := -2 * Real.log r) (by linarith)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) (h.mul_left ((2 : ℝ) ^ l))
  have hexp : r ^ (2 * k + 1) = Real.exp (-(-2 * Real.log r) * ((k : ℝ) + 1 / 2)) := by
    rw [show -(-2 * Real.log r) * ((k : ℝ) + 1 / 2) = ((2 * k + 1 : ℕ) : ℝ) * Real.log r by
      push_cast; ring]
    rw [Real.exp_nat_mul, Real.exp_log hr_pos]
  rw [hexp]
  have h2 : ((2 * k + 1 : ℕ) : ℝ) ^ l = (2 : ℝ) ^ l * ((k : ℝ) + 1 / 2) ^ l := by
    rw [← mul_pow]; congr 1; push_cast; ring
  rw [h2]; ring_nf; exact le_rfl

private lemma iteratedDerivWithin_G_odd {j : ℕ} {z : ℂ} (hz : z ∈ ℍₒ) :
    iteratedDerivWithin j G_odd ℍₒ z =
      -2 * (Real.pi : ℂ) * I *
        ∑' k : ℕ, ((Real.pi : ℂ) * I * ((2 * k + 1 : ℕ) : ℂ)) ^ j *
          Complex.exp ((Real.pi : ℂ) * I * ((2 * k + 1 : ℕ) : ℂ) * z) := by
  let f : ℕ → ℂ → ℂ := fun k w => Complex.exp ((Real.pi : ℂ) * I * ((2 * k + 1 : ℕ) : ℂ) * w)
  have hG : G_odd = fun w => (-2 * (Real.pi : ℂ) * I) * (∑' k : ℕ, f k w) := rfl
  rw [hG, iteratedDerivWithin_of_isOpen UpperHalfPlane.isOpen_upperHalfPlaneSet hz,
    iteratedDeriv_const_mul_field,
    ← iteratedDerivWithin_of_isOpen UpperHalfPlane.isOpen_upperHalfPlaneSet hz]
  congr 1
  have hsum : ∀ t ∈ ℍₒ, Summable (fun k : ℕ => f k t) := by
    intro t ht
    refine Summable.of_norm ?_
    have hnorm : ∀ k : ℕ, ‖f k t‖ = (Real.exp (-Real.pi * t.im)) ^ (2 * k + 1) := by
      intro k
      dsimp [f]
      rw [Complex.norm_exp, ← Real.exp_nat_mul]
      congr 1
      have hre : ((Real.pi : ℂ) * I * ((2 * k + 1 : ℕ) : ℂ) * t).re =
          -((2 * k + 1 : ℕ) : ℝ) * Real.pi * t.im := by
        simp [mul_assoc, Complex.mul_re, Complex.I_re, Complex.I_im]
        ring
      rw [hre]; ring
    simp_rw [hnorm]
    have hr : Real.exp (-Real.pi * t.im) < 1 := by
      rw [Real.exp_lt_one_iff]; nlinarith [Real.pi_pos, show 0 < t.im from ht]
    simpa using summable_pow_mul_geom_real 0 (Real.exp_nonneg _) hr
  have hlu : ∀ l, 1 ≤ l → l ≤ j →
      SummableLocallyUniformlyOn (fun k => iteratedDerivWithin l (f k) ℍₒ) ℍₒ := by
    intro l _ _
    refine SummableLocallyUniformlyOn_of_locally_bounded UpperHalfPlane.isOpen_upperHalfPlaneSet (fun K hK hKc => ?_)
    by_cases hKemp : K = ∅
    · subst hKemp
      exact ⟨fun _ => 0, summable_zero, fun _ _ h => False.elim h⟩
    have hKne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hKemp
    obtain ⟨w₀, hw₀K, hw₀min⟩ := hKc.exists_isMinOn hKne Complex.continuous_im.continuousOn
    have hB : 0 < w₀.im := hK hw₀K
    let r : ℝ := Real.exp (-Real.pi * w₀.im)
    have hr0 : 0 ≤ r := Real.exp_nonneg _
    have hr1 : r < 1 := by rw [Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
    refine ⟨fun k => Real.pi ^ l * (((2 * k + 1 : ℕ) : ℝ) ^ l * r ^ (2 * k + 1)),
      (summable_pow_mul_geom_real l hr0 hr1).mul_left _, fun k w hwK => ?_⟩
    rw [iteratedDerivWithin_exp_mul _ l (hK hwK)]
    rw [norm_mul, norm_pow, Complex.norm_mul, Complex.norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
      Complex.norm_natCast, mul_pow, Complex.norm_exp]
    have him : w₀.im ≤ w.im := hw₀min hwK
    have hre : ((Real.pi : ℂ) * I * ((2 * k + 1 : ℕ) : ℂ) * w).re =
        -((2 * k + 1 : ℕ) : ℝ) * Real.pi * w.im := by
      simp [mul_assoc, Complex.mul_re, Complex.I_re, Complex.I_im]; ring
    rw [hre, mul_assoc]
    dsimp only
    gcongr
    dsimp [r]
    rw [← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    have hkpi : 0 ≤ ((2 * k + 1 : ℕ) : ℝ) * Real.pi := by positivity
    nlinarith [him, hkpi]
  have hdiff : ∀ k l w, l ≤ j → w ∈ ℍₒ → DifferentiableAt ℂ (iteratedDerivWithin l (f k) ℍₒ) w := by
    intro k l w _ hw
    have heq : (iteratedDerivWithin l (f k) ℍₒ) =ᶠ[𝓝 w]
        (fun u => ((Real.pi : ℂ) * I * ((2 * k + 1 : ℕ) : ℂ)) ^ l *
          Complex.exp ((Real.pi : ℂ) * I * ((2 * k + 1 : ℕ) : ℂ) * u)) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨ℍₒ, UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hw, iteratedDerivWithin_exp_mul _ l⟩
    exact (DifferentiableAt.const_mul (by fun_prop) _).congr_of_eventuallyEq heq
  rw [iteratedDerivWithin_tsum j UpperHalfPlane.isOpen_upperHalfPlaneSet hz hsum hlu hdiff]
  congr 1; ext k
  exact iteratedDerivWithin_exp_mul _ j hz

private lemma norm_iteratedDerivWithin_F_cot_le {j : ℕ} (hj : 1 ≤ j) {z : ℂ} (hz : z ∈ ℍₒ) :
    ‖iteratedDerivWithin j F_cot ℍₒ z‖ ≤
      (Nat.factorial j : ℝ) * ∑' n : ℤ, ‖z + (n : ℂ)‖⁻¹ ^ (j + 1) := by
  have hzh : z / 2 ∈ ℍₒ := by
    change 0 < (z / 2).im
    rw [show (z / 2).im = z.im / 2 by simp]; exact half_pos hz
  -- Rewrite F_cot = g1 - g2 on open set ℍₒ
  let g2 : ℂ → ℂ := fun w => (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * w)
  let g1 : ℂ → ℂ := fun w => g2 ((2 : ℂ)⁻¹ * w)
  have hF : F_cot = fun w => g1 w - g2 w := by
    ext w; simp [F_cot, g1, g2, div_eq_inv_mul]
  have hg2_cd : ContDiffAt ℂ j g2 z :=
    (ContDiffWithinAt.mul (by fun_prop) (cot_pi_mul_contDiffWithinAt j
      (UpperHalfPlane.coe_mem_integerComplement ⟨z, hz⟩))).contDiffAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)
  have hg1_cd : ContDiffAt ℂ j g1 z := by
    have hcd2 : ContDiffAt ℂ j g2 ((2 : ℂ)⁻¹ * z) := by
      have hz2 : (2 : ℂ)⁻¹ * z ∈ ℍₒ := by simpa [div_eq_inv_mul] using hzh
      exact (ContDiffWithinAt.mul (by fun_prop) (cot_pi_mul_contDiffWithinAt j
        (UpperHalfPlane.coe_mem_integerComplement ⟨(2 : ℂ)⁻¹ * z, hz2⟩))).contDiffAt
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz2)
    exact hcd2.comp z (by fun_prop)
  have hsub : iteratedDerivWithin j F_cot ℍₒ z =
      iteratedDeriv j g1 z - iteratedDeriv j g2 z := by
    rw [iteratedDerivWithin_of_isOpen UpperHalfPlane.isOpen_upperHalfPlaneSet hz, hF]
    exact iteratedDeriv_sub hg1_cd hg2_cd
  have hg2_eq : iteratedDeriv j g2 z =
      (-1 : ℂ) ^ j * (Nat.factorial j : ℂ) * ∑' n : ℤ, (z + (n : ℂ)) ^ (-1 - (j : ℤ)) := by
    rw [← iteratedDerivWithin_of_isOpen UpperHalfPlane.isOpen_upperHalfPlaneSet hz]
    exact iteratedDerivWithin_cot_pi_mul_eq_mul_tsum_zpow hj hz
  have hg1_eq : iteratedDeriv j g1 z =
      (-1 : ℂ) ^ j * (Nat.factorial j : ℂ) * (2 : ℂ) *
        ∑' n : ℤ, (z + 2 * (n : ℂ)) ^ (-1 - (j : ℤ)) := by
    have hg2_cdOn : ContDiffOn ℂ j g2 ℍₒ := fun w hw =>
      ((ContDiffWithinAt.mul (by fun_prop) (cot_pi_mul_contDiffWithinAt j
        (UpperHalfPlane.coe_mem_integerComplement ⟨w, hw⟩))).contDiffAt
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hw)).contDiffWithinAt
    have hmaps : Set.MapsTo (fun w : ℂ => (2 : ℂ)⁻¹ * w) ℍₒ ℍₒ := fun w hw => by
      change 0 < ((2 : ℂ)⁻¹ * w).im
      have : ((2 : ℂ)⁻¹ * w).im = w.im / 2 := by
        rw [show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num]; simp; ring
      rw [this]; exact half_pos hw
    have hcomp : iteratedDeriv j g1 z = ((2 : ℂ)⁻¹) ^ j * iteratedDeriv j g2 ((2 : ℂ)⁻¹ * z) := by
      rw [← iteratedDerivWithin_of_isOpen UpperHalfPlane.isOpen_upperHalfPlaneSet hz,
        ← iteratedDerivWithin_of_isOpen UpperHalfPlane.isOpen_upperHalfPlaneSet (hmaps hz)]
      simpa [g1, smul_eq_mul] using
        iteratedDerivWithin_comp_const_smul hz UpperHalfPlane.isOpen_upperHalfPlaneSet.uniqueDiffOn
          hg2_cdOn (2 : ℂ)⁻¹ hmaps
    have hz2 : (2 : ℂ)⁻¹ * z ∈ ℍₒ := hmaps hz
    rw [hcomp, ← iteratedDerivWithin_of_isOpen UpperHalfPlane.isOpen_upperHalfPlaneSet hz2,
      iteratedDerivWithin_cot_pi_mul_eq_mul_tsum_zpow hj hz2]
    have hterm : ∀ n : ℤ, ((2 : ℂ)⁻¹ * z + (n : ℂ)) ^ (-1 - (j : ℤ)) =
        (2 : ℂ) ^ (j + 1) * (z + 2 * (n : ℂ)) ^ (-1 - (j : ℤ)) := by
      intro n
      have harg : (2 : ℂ)⁻¹ * z + (n : ℂ) = (2 : ℂ)⁻¹ * (z + 2 * (n : ℂ)) := by ring
      rw [harg, mul_zpow]
      have h2pow : ((2 : ℂ)⁻¹) ^ (-1 - (j : ℤ)) = (2 : ℂ) ^ (j + 1) := by
        rw [inv_zpow, ← zpow_neg, show -(-1 - (j : ℤ)) = ((j + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      rw [h2pow]
    simp_rw [hterm, tsum_mul_left]
    have hcancel : ((2 : ℂ)⁻¹) ^ j * (2 : ℂ) ^ (j + 1) = (2 : ℂ) := by
      rw [pow_succ, inv_pow]; field_simp
    calc ((2 : ℂ)⁻¹) ^ j * ((-1 : ℂ) ^ j * (Nat.factorial j : ℂ) *
          ((2 : ℂ) ^ (j + 1) * ∑' n : ℤ, (z + 2 * (n : ℂ)) ^ (-1 - (j : ℤ))))
        = (-1 : ℂ) ^ j * (Nat.factorial j : ℂ) * (((2 : ℂ)⁻¹) ^ j * (2 : ℂ) ^ (j + 1)) *
          ∑' n : ℤ, (z + 2 * (n : ℂ)) ^ (-1 - (j : ℤ)) := by ring
      _ = _ := by rw [hcancel]
  -- Summability of ‖(z + n)^(-1-j)‖ over n : ℤ
  have hsum_norm : Summable (fun n : ℤ => ‖(z + (n : ℂ)) ^ (-1 - (j : ℤ))‖) := by
    have h1 := EisensteinSeries.linear_right_summable z 1 (k := j + 1) (by omega)
    refine h1.norm.congr (fun n => ?_)
    have hneg : (-1 - (j : ℤ)) = -((j + 1 : ℕ) : ℤ) := by push_cast; ring
    have hpos : ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hneg, zpow_neg, zpow_natCast, hpos, zpow_natCast, Int.cast_one, one_mul, norm_inv]
  have hsum_all : Summable (fun n : ℤ => (z + (n : ℂ)) ^ (-1 - (j : ℤ))) := hsum_norm.of_norm
  -- Split ∑_{n : ℤ} into even 2m and odd 2m + 1 via equiv ℤ ⊕ ℤ ≃ ℤ
  let eo : ℤ ⊕ ℤ ≃ ℤ :=
    { toFun := fun s => match s with | Sum.inl m => 2 * m | Sum.inr m => 2 * m + 1
      invFun := fun n => if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)
      left_inv := fun s => by
        cases s with
        | inl m => simp [Int.mul_ediv_cancel_left m (by norm_num : (2 : ℤ) ≠ 0)]
        | inr m =>
          have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
          have hdiv : (2 * m + 1) / 2 = m := by omega
          simp [hmod, hdiv]
      right_inv := fun n => by
        dsimp; split_ifs with h <;> (dsimp; omega) }
  have hsum_even : Summable (fun m : ℤ => (z + 2 * (m : ℂ)) ^ (-1 - (j : ℤ))) := by
    have := hsum_all.comp_injective (eo.injective.comp Sum.inl_injective)
    refine this.congr (fun m => ?_)
    change (z + ((2 * m : ℤ) : ℂ)) ^ (-1 - (j : ℤ)) = _
    push_cast; rfl
  have hsum_odd : Summable (fun m : ℤ => (z + (2 * (m : ℂ) + 1)) ^ (-1 - (j : ℤ))) := by
    have := hsum_all.comp_injective (eo.injective.comp Sum.inr_injective)
    refine this.congr (fun m => ?_)
    change (z + ((2 * m + 1 : ℤ) : ℂ)) ^ (-1 - (j : ℤ)) = _
    push_cast; rfl
  have hsplit_all : ∑' n : ℤ, (z + (n : ℂ)) ^ (-1 - (j : ℤ)) =
      (∑' m : ℤ, (z + 2 * (m : ℂ)) ^ (-1 - (j : ℤ))) +
      (∑' m : ℤ, (z + (2 * (m : ℂ) + 1)) ^ (-1 - (j : ℤ))) := by
    rw [← eo.tsum_eq, tsum_sum_eq]
    · congr 1
      · congr 1; ext m; dsimp [eo]; push_cast; rfl
      · congr 1; ext m; dsimp [eo]; push_cast; rfl
    · exact hsum_even.congr (fun m => by dsimp [eo]; push_cast; rfl)
    · exact hsum_odd.congr (fun m => by dsimp [eo]; push_cast; rfl)
  have hsplit_norm : ∑' n : ℤ, ‖(z + (n : ℂ)) ^ (-1 - (j : ℤ))‖ =
      (∑' m : ℤ, ‖(z + 2 * (m : ℂ)) ^ (-1 - (j : ℤ))‖) +
      (∑' m : ℤ, ‖(z + (2 * (m : ℂ) + 1)) ^ (-1 - (j : ℤ))‖) := by
    rw [← eo.tsum_eq, tsum_sum_eq]
    · congr 1
      · congr 1; ext m; dsimp [eo]; push_cast; rfl
      · congr 1; ext m; dsimp [eo]; push_cast; rfl
    · exact hsum_even.norm.congr (fun m => by dsimp [eo]; push_cast; rfl)
    · exact hsum_odd.norm.congr (fun m => by dsimp [eo]; push_cast; rfl)
  rw [hsub, hg1_eq, hg2_eq, hsplit_all]
  have hdiff : (-1 : ℂ) ^ j * (Nat.factorial j : ℂ) * 2 *
      (∑' m : ℤ, (z + 2 * (m : ℂ)) ^ (-1 - (j : ℤ))) -
      (-1 : ℂ) ^ j * (Nat.factorial j : ℂ) *
        ((∑' m : ℤ, (z + 2 * (m : ℂ)) ^ (-1 - (j : ℤ))) +
         (∑' m : ℤ, (z + (2 * (m : ℂ) + 1)) ^ (-1 - (j : ℤ)))) =
      (-1 : ℂ) ^ j * (Nat.factorial j : ℂ) *
        ((∑' m : ℤ, (z + 2 * (m : ℂ)) ^ (-1 - (j : ℤ))) -
         (∑' m : ℤ, (z + (2 * (m : ℂ) + 1)) ^ (-1 - (j : ℤ)))) := by ring
  rw [hdiff, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast]
  gcongr
  calc ‖(∑' m : ℤ, (z + 2 * (m : ℂ)) ^ (-1 - (j : ℤ))) -
        (∑' m : ℤ, (z + (2 * (m : ℂ) + 1)) ^ (-1 - (j : ℤ)))‖
      ≤ ‖∑' m : ℤ, (z + 2 * (m : ℂ)) ^ (-1 - (j : ℤ))‖ +
        ‖∑' m : ℤ, (z + (2 * (m : ℂ) + 1)) ^ (-1 - (j : ℤ))‖ := norm_sub_le _ _
    _ ≤ (∑' m : ℤ, ‖(z + 2 * (m : ℂ)) ^ (-1 - (j : ℤ))‖) +
        (∑' m : ℤ, ‖(z + (2 * (m : ℂ) + 1)) ^ (-1 - (j : ℤ))‖) :=
        add_le_add (norm_tsum_le_tsum_norm hsum_even.norm) (norm_tsum_le_tsum_norm hsum_odd.norm)
    _ = ∑' n : ℤ, ‖(z + (n : ℂ)) ^ (-1 - (j : ℤ))‖ := hsplit_norm.symm
    _ = ∑' n : ℤ, ‖z + (n : ℂ)‖⁻¹ ^ (j + 1) := by
        congr 1; ext n
        have hneg : (-1 - (j : ℤ)) = -((j + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hneg, zpow_neg, zpow_natCast, norm_inv, norm_pow, inv_pow]

/-! ## 4. Elementary Integral Bound on the Poisson Series & Final Theorem -/

private lemma tsum_odd_sq_add_le {j : ℕ} (hj : 1 ≤ j) (α : ℝ) :
    let R : ℝ := Real.sqrt (Real.pi ^ 2 + α ^ 2)
    ∑' r : ℕ, (Real.sqrt ((((2 * r + 1 : ℕ) : ℝ) * Real.pi) ^ 2 + α ^ 2))⁻¹ ^ (j + 1) ≤
      (1 + R / 4) / R ^ (j + 1) := by
  intro R
  have hRpos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  let f : ℝ → ℝ := fun u => (Real.sqrt (u ^ 2 + α ^ 2))⁻¹ ^ (j + 1)
  have hf_nonneg : ∀ u : ℝ, 0 ≤ f u := fun _ => by positivity
  have hf_anti : ∀ u v : ℝ, 0 < u → u ≤ v → f v ≤ f u := by
    intro u v hu huv
    dsimp [f]
    have hpos : 0 < Real.sqrt (u ^ 2 + α ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    have hle : Real.sqrt (u ^ 2 + α ^ 2) ≤ Real.sqrt (v ^ 2 + α ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    exact pow_le_pow_left₀ (by positivity) ((inv_le_inv₀ (lt_of_lt_of_le hpos hle) hpos).mpr hle) _
  -- Integrability of f on Ioi π (compare with u⁻¹ ^ 2)
  have hf_le_inv : ∀ u : ℝ, Real.pi ≤ u → f u ≤ (R ^ (j - 1))⁻¹ * (u ^ 2 + α ^ 2)⁻¹ := by
    intro u hu
    dsimp [f]
    have hu2 : 0 < u ^ 2 + α ^ 2 := by nlinarith [Real.pi_pos]
    have hRle : R ≤ Real.sqrt (u ^ 2 + α ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
    have hsq : (Real.sqrt (u ^ 2 + α ^ 2))⁻¹ ^ 2 = (u ^ 2 + α ^ 2)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hu2.le]
    have hpow : j + 1 = (j - 1) + 2 := by omega
    rw [hpow, pow_add, hsq]
    have hinv_le : (Real.sqrt (u ^ 2 + α ^ 2))⁻¹ ≤ R⁻¹ :=
      (inv_le_inv₀ (lt_of_lt_of_le hRpos hRle) hRpos).mpr hRle
    rw [inv_pow]
    gcongr
  have hint_full : MeasureTheory.Integrable (fun y : ℝ => ((y ^ 2 + R ^ 2)⁻¹ : ℝ)) := by
    have h1 := integrable_inv_one_add_mul_sq (b := R⁻¹) (inv_ne_zero hRpos.ne')
    refine (h1.const_mul (R ^ 2)⁻¹).congr (Filter.Eventually.of_forall (fun y => ?_))
    dsimp only
    have hR2 : R ^ 2 ≠ 0 := by positivity
    rw [mul_pow]; field_simp [hR2]; ring
  have hint_shift : MeasureTheory.IntegrableOn (fun y : ℝ => ((y ^ 2 + R ^ 2)⁻¹ : ℝ)) (Set.Ioi 0) :=
    hint_full.integrableOn
  have hcomp_int : MeasureTheory.IntegrableOn
      (fun u : ℝ => ((u - Real.pi) ^ 2 + R ^ 2)⁻¹) (Set.Ioi Real.pi) :=
    (hint_full.comp_sub_right Real.pi).integrableOn
  have hint_u : MeasureTheory.IntegrableOn (fun u : ℝ => (u ^ 2 + α ^ 2)⁻¹) (Set.Ioi Real.pi) := by
    refine hcomp_int.mono' (by fun_prop) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
    have hpi : Real.pi < u := hu
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by nlinarith [Real.pi_pos]))]
    have hge : (u - Real.pi) ^ 2 + R ^ 2 ≤ u ^ 2 + α ^ 2 := by
      have hRsq : R ^ 2 = Real.pi ^ 2 + α ^ 2 := Real.sq_sqrt (by positivity)
      rw [hRsq]; nlinarith [Real.pi_pos]
    exact (inv_le_inv₀ (by nlinarith [Real.pi_pos]) (by positivity)).mpr hge
  have hint_f : MeasureTheory.IntegrableOn f (Set.Ioi Real.pi) := by
    refine (hint_u.const_mul (R ^ (j - 1))⁻¹).mono' (by fun_prop) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg u)]
    exact hf_le_inv u (le_of_lt hu)
  -- Compare each r ≥ 1 term with (1/(2π)) * ∫_{(2r-1)π}^{(2r+1)π} f(u) du
  have hterm_le : ∀ r : ℕ,
      f (((2 * (r + 1) + 1 : ℕ) : ℝ) * Real.pi) ≤
      (2 * Real.pi)⁻¹ * ∫ u in Set.Ioc (((2 * r + 1 : ℕ) : ℝ) * Real.pi)
          (((2 * (r + 1) + 1 : ℕ) : ℝ) * Real.pi), f u := by
    intro r
    let a : ℝ := ((2 * r + 1 : ℕ) : ℝ) * Real.pi
    let b : ℝ := ((2 * (r + 1) + 1 : ℕ) : ℝ) * Real.pi
    have hab : a ≤ b := by dsimp [a, b]; push_cast; nlinarith [Real.pi_pos]
    have hba : b - a = 2 * Real.pi := by dsimp [a, b]; push_cast; ring
    have ha_pi : Real.pi ≤ a := by
      dsimp [a]; push_cast; nlinarith [Real.pi_pos]
    have hf_int_Ioc : MeasureTheory.IntegrableOn f (Set.Ioc a b) :=
      hint_f.mono_set (fun u hu => lt_of_le_of_lt ha_pi hu.1)
    have hconst_int : MeasureTheory.IntegrableOn (fun _ : ℝ => f b) (Set.Ioc a b) :=
      MeasureTheory.integrableOn_const (by simp)
    have hle_int : ∫ _u in Set.Ioc a b, f b ≤ ∫ u in Set.Ioc a b, f u := by
      refine MeasureTheory.setIntegral_mono_on hconst_int hf_int_Ioc measurableSet_Ioc (fun u hu => ?_)
      exact hf_anti u b (lt_of_lt_of_le Real.pi_pos (le_trans ha_pi hu.1.le)) hu.2
    rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul, hba] at hle_int
    have h2pi : 0 < 2 * Real.pi := by positivity
    rw [le_inv_mul_iff₀ h2pi]
    exact hle_int
  -- Sum over r : ℕ for tail (r + 1), bounded by (2π)⁻¹ * ∫_{Ioi π} f(u) du
  have hsum_tail_bound : ∀ N : ℕ,
      ∑ r ∈ Finset.range N, f (((2 * (r + 1) + 1 : ℕ) : ℝ) * Real.pi) ≤
      (2 * Real.pi)⁻¹ * ∫ u in Set.Ioi Real.pi, f u := by
    intro N
    calc ∑ r ∈ Finset.range N, f (((2 * (r + 1) + 1 : ℕ) : ℝ) * Real.pi)
        ≤ ∑ r ∈ Finset.range N, (2 * Real.pi)⁻¹ *
            ∫ u in Set.Ioc (((2 * r + 1 : ℕ) : ℝ) * Real.pi)
              (((2 * (r + 1) + 1 : ℕ) : ℝ) * Real.pi), f u :=
          Finset.sum_le_sum (fun r _ => hterm_le r)
      _ = (2 * Real.pi)⁻¹ * ∑ r ∈ Finset.range N,
            ∫ u in Set.Ioc (((2 * r + 1 : ℕ) : ℝ) * Real.pi)
              (((2 * (r + 1) + 1 : ℕ) : ℝ) * Real.pi), f u := by rw [← Finset.mul_sum]
      _ = (2 * Real.pi)⁻¹ * ∫ u in Set.Ioc Real.pi (((2 * N + 1 : ℕ) : ℝ) * Real.pi), f u := by
          congr 1
          induction N with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, ih]
            have h1 : Real.pi ≤ ((2 * m + 1 : ℕ) : ℝ) * Real.pi := by
              push_cast; nlinarith [Real.pi_pos]
            have h2 : ((2 * m + 1 : ℕ) : ℝ) * Real.pi ≤ ((2 * (m + 1) + 1 : ℕ) : ℝ) * Real.pi := by
              push_cast; nlinarith [Real.pi_pos]
            rw [← intervalIntegral.integral_of_le h1, ← intervalIntegral.integral_of_le h2,
              intervalIntegral.integral_add_adjacent_intervals,
              intervalIntegral.integral_of_le (le_trans h1 h2)]
            · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h1).mpr
                (hint_f.mono_set (fun u (hu : u ∈ Set.Ioc _ _) => hu.1))
            · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h2).mpr
                (hint_f.mono_set (fun u (hu : u ∈ Set.Ioc _ _) => lt_of_le_of_lt h1 hu.1))
      _ ≤ (2 * Real.pi)⁻¹ * ∫ u in Set.Ioi Real.pi, f u := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine MeasureTheory.setIntegral_mono_set hint_f ?_ ?_
          · exact Filter.Eventually.of_forall (fun u => hf_nonneg u)
          · exact Filter.Eventually.of_forall (fun u (hu : u ∈ Set.Ioc _ _) => hu.1)
  have hsum_tail : Summable (fun r : ℕ => f (((2 * (r + 1) + 1 : ℕ) : ℝ) * Real.pi)) :=
    summable_of_sum_range_le (fun _ => hf_nonneg _) hsum_tail_bound
  have hsum_all : Summable (fun r : ℕ => f (((2 * r + 1 : ℕ) : ℝ) * Real.pi)) :=
    (summable_nat_add_iff 1).mp hsum_tail
  have htsum_split : (∑' r : ℕ, f (((2 * r + 1 : ℕ) : ℝ) * Real.pi)) =
      f Real.pi + ∑' r : ℕ, f (((2 * (r + 1) + 1 : ℕ) : ℝ) * Real.pi) := by
    simpa using hsum_all.tsum_eq_zero_add
  have htail_le : (∑' r : ℕ, f (((2 * (r + 1) + 1 : ℕ) : ℝ) * Real.pi)) ≤
      (2 * Real.pi)⁻¹ * ∫ u in Set.Ioi Real.pi, f u :=
    hsum_tail.tsum_le_of_sum_range_le hsum_tail_bound
  -- Evaluate the integral bound: ∫_{Ioi π} f(u) du ≤ (R^{j-1})⁻¹ * (π / (2 * R))
  have hint_eval : ∫ u in Set.Ioi Real.pi, f u ≤ (R ^ (j - 1))⁻¹ * (Real.pi / (2 * R)) := by
    calc ∫ u in Set.Ioi Real.pi, f u
        ≤ ∫ u in Set.Ioi Real.pi, (R ^ (j - 1))⁻¹ * (u ^ 2 + α ^ 2)⁻¹ := by
          refine MeasureTheory.setIntegral_mono_on hint_f (hint_u.const_mul _) measurableSet_Ioi
            (fun u hu => hf_le_inv u (le_of_lt hu))
      _ = (R ^ (j - 1))⁻¹ * ∫ u in Set.Ioi Real.pi, (u ^ 2 + α ^ 2)⁻¹ :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ (R ^ (j - 1))⁻¹ * ∫ u in Set.Ioi Real.pi, ((u - Real.pi) ^ 2 + R ^ 2)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine MeasureTheory.setIntegral_mono_on hint_u hcomp_int measurableSet_Ioi (fun u hu => ?_)
          have hge : (u - Real.pi) ^ 2 + R ^ 2 ≤ u ^ 2 + α ^ 2 := by
            have hRsq : R ^ 2 = Real.pi ^ 2 + α ^ 2 := Real.sq_sqrt (by positivity)
            rw [hRsq]; nlinarith [Real.pi_pos, show Real.pi < u from hu]
          exact (inv_le_inv₀ (by nlinarith [Real.pi_pos, show Real.pi < u from hu])
            (by positivity)).mpr hge
      _ = (R ^ (j - 1))⁻¹ * ∫ y in Set.Ioi (0 : ℝ), (y ^ 2 + R ^ 2)⁻¹ := by
          congr 1
          rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
            ← MeasureTheory.integral_indicator measurableSet_Ioi]
          have hind : (fun u : ℝ => (Set.Ioi Real.pi).indicator (fun u => ((u - Real.pi) ^ 2 + R ^ 2)⁻¹) u) =
              fun u => (Set.Ioi (0 : ℝ)).indicator (fun y => (y ^ 2 + R ^ 2)⁻¹) (u - Real.pi) := by
            ext u
            by_cases h : Real.pi < u
            · have h0 : (0 : ℝ) < u - Real.pi := by linarith
              simp [Set.indicator_of_mem (show u ∈ Set.Ioi Real.pi from h),
                Set.indicator_of_mem (show u - Real.pi ∈ Set.Ioi (0 : ℝ) from h0)]
            · have h0 : ¬ (0 : ℝ) < u - Real.pi := by linarith
              simp [Set.indicator_of_notMem (show u ∉ Set.Ioi Real.pi from h),
                Set.indicator_of_notMem (show u - Real.pi ∉ Set.Ioi (0 : ℝ) from h0)]
          rw [hind]
          exact MeasureTheory.integral_sub_right_eq_self
            (fun y => (Set.Ioi (0 : ℝ)).indicator (fun y => (y ^ 2 + R ^ 2)⁻¹) y) Real.pi
      _ = (R ^ (j - 1))⁻¹ * (Real.pi / (2 * R)) := by
          congr 1
          -- Change of variable y = R * s: ∫_0^∞ (y^2 + R^2)⁻¹ dy = R⁻¹ * ∫_0^∞ (1 + s^2)⁻¹ ds = π / (2R)
          have hsub : ∫ y in Set.Ioi (0 : ℝ), (y ^ 2 + R ^ 2)⁻¹ =
              R⁻¹ * ∫ s in Set.Ioi (0 : ℝ), (1 + s ^ 2)⁻¹ := by
            have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
              (fun y : ℝ => (y ^ 2 + R ^ 2)⁻¹) (0 : ℝ) hRpos
            simp only [mul_zero, smul_eq_mul] at hcomp
            have heq : (fun s : ℝ => ((R * s) ^ 2 + R ^ 2)⁻¹) =
                fun s : ℝ => (R ^ 2)⁻¹ * (1 + s ^ 2)⁻¹ := by
              ext s
              have hR2 : R ^ 2 ≠ 0 := by positivity
              rw [mul_pow]; field_simp [hR2]; ring
            rw [heq, MeasureTheory.integral_const_mul] at hcomp
            have hmul : R * ((R ^ 2)⁻¹ * ∫ s in Set.Ioi (0 : ℝ), (1 + s ^ 2)⁻¹) =
                ∫ y in Set.Ioi (0 : ℝ), (y ^ 2 + R ^ 2)⁻¹ := by
              rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hRpos.ne', one_mul]
            rw [← hmul]; field_simp [hRpos.ne']
          rw [hsub, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]
          ring
  change ∑' r : ℕ, f (((2 * r + 1 : ℕ) : ℝ) * Real.pi) ≤ (1 + R / 4) / R ^ (j + 1)
  rw [htsum_split]
  have hfpi : f Real.pi = 1 / R ^ (j + 1) := by
    dsimp [f, R]; rw [inv_pow, one_div]
  calc f Real.pi + ∑' r : ℕ, f (((2 * (r + 1) + 1 : ℕ) : ℝ) * Real.pi)
      ≤ 1 / R ^ (j + 1) + (2 * Real.pi)⁻¹ * ((R ^ (j - 1))⁻¹ * (Real.pi / (2 * R))) := by
        rw [hfpi]
        exact add_le_add le_rfl (le_trans htail_le (by gcongr))
    _ = (1 + R / 4) / R ^ (j + 1) := by
        have hpow : R ^ (j + 1) = R ^ (j - 1) * R ^ 2 := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]
        have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
        have hR_ne : R ≠ 0 := hRpos.ne'
        have hRj_ne : R ^ (j - 1) ≠ 0 := by positivity
        field_simp [hpi_ne, hR_ne, hRj_ne]
        ring

/-- **Main Cotangent-Poisson Bound:** For all `j ≥ 1` and `α > 0`, with `R = √(π² + α²)`,
  `|altHalfSum j α| ≤ 2 * j! * (1 + R / 4) / R^(j + 1)`. -/
theorem altHalfSum_poisson_bound {j : ℕ} (hj : 1 ≤ j) {α : ℝ} (hα : 0 < α) :
    let R : ℝ := Real.sqrt (Real.pi ^ 2 + α ^ 2)
    |altHalfSum j α| ≤ 2 * (Nat.factorial j : ℝ) * (1 + R / 4) / R ^ (j + 1) := by
  intro R
  let z : ℂ := (1 / 2 : ℂ) + ((α / (2 * Real.pi) : ℝ) : ℂ) * I
  have hz_re : z.re = 1 / 2 := by
    dsimp [z]
    rw [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    norm_num
  have hz_im : z.im = α / (2 * Real.pi) := by
    dsimp [z]
    rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    norm_num
  have hz : z ∈ ℍₒ := by
    change 0 < z.im
    rw [hz_im]; positivity
  -- Equality of j-th derivatives of F_cot and G_odd on the open set ℍₒ
  have heq_deriv : iteratedDerivWithin j F_cot ℍₒ z = iteratedDerivWithin j G_odd ℍₒ z :=
    iteratedDerivWithin_congr (fun w hw => F_cot_eq_G_odd hw) hz
  -- Evaluate norm of iteratedDerivWithin j G_odd at z: equals (2π)^(j+1) * |altHalfSum j α|
  have hG_norm : ‖iteratedDerivWithin j G_odd ℍₒ z‖ = (2 * Real.pi) ^ (j + 1) * |altHalfSum j α| := by
    rw [iteratedDerivWithin_G_odd hz]
    have hterm : ∀ k : ℕ,
        ((Real.pi : ℂ) * I * ((2 * k + 1 : ℕ) : ℂ)) ^ j *
          Complex.exp ((Real.pi : ℂ) * I * ((2 * k + 1 : ℕ) : ℂ) * z) =
        (2 * (Real.pi : ℂ) * I) ^ j * I *
          (((-1 : ℝ) ^ k * ((k : ℝ) + 1 / 2) ^ j * Real.exp (-α * ((k : ℝ) + 1 / 2)) : ℝ) : ℂ) := by
      intro k
      have harg : (Real.pi : ℂ) * I * ((2 * k + 1 : ℕ) : ℂ) * z =
          (((2 * k + 1 : ℕ) : ℂ) * (Real.pi / 2 : ℂ) * I) +
          (((-α * ((k : ℝ) + 1 / 2) : ℝ) : ℂ)) := by
        dsimp [z]
        have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        push_cast; field_simp [hpi_ne]; ring_nf; rw [Complex.I_sq]; ring
      rw [harg, Complex.exp_add, ← Complex.ofReal_exp]
      have hexp_odd : Complex.exp (((2 * k + 1 : ℕ) : ℂ) * (Real.pi / 2 : ℂ) * I) =
          I * ((-1 : ℝ) ^ k : ℂ) := by
        rw [show ((2 * k + 1 : ℕ) : ℂ) * (Real.pi / 2 : ℂ) * I =
            ((Real.pi / 2 : ℂ) * I) + (k : ℂ) * ((Real.pi : ℂ) * I) by push_cast; ring]
        rw [Complex.exp_add, Complex.exp_pi_div_two_mul_I, Complex.exp_nat_mul,
          Complex.exp_pi_mul_I]
        push_cast; rfl
      rw [hexp_odd]
      have hcoeff : ((Real.pi : ℂ) * I * ((2 * k + 1 : ℕ) : ℂ)) ^ j =
          (2 * (Real.pi : ℂ) * I) ^ j * ((((k : ℝ) + 1 / 2) ^ j : ℝ) : ℂ) := by
        rw [show ((2 * k + 1 : ℕ) : ℂ) = 2 * ((((k : ℝ) + 1 / 2 : ℝ) : ℂ)) by push_cast; ring]
        rw [show (Real.pi : ℂ) * I * (2 * ((((k : ℝ) + 1 / 2 : ℝ) : ℂ))) =
            (2 * (Real.pi : ℂ) * I) * ((((k : ℝ) + 1 / 2 : ℝ) : ℂ)) by ring]
        rw [mul_pow]; push_cast; rfl
      rw [hcoeff]; push_cast; ring
    simp_rw [hterm, tsum_mul_left]
    have hcoe : (∑' k : ℕ, (((-1 : ℝ) ^ k * ((k : ℝ) + 1 / 2) ^ j *
        Real.exp (-α * ((k : ℝ) + 1 / 2)) : ℝ) : ℂ)) = (altHalfSum j α : ℂ) :=
      (Complex.ofReal_tsum _).symm
    rw [hcoe]
    have hprod : -2 * (Real.pi : ℂ) * I * ((2 * (Real.pi : ℂ) * I) ^ j * I * (altHalfSum j α : ℂ)) =
        (2 * (Real.pi : ℂ)) * (2 * (Real.pi : ℂ) * I) ^ j * (altHalfSum j α : ℂ) := by
      calc -2 * (Real.pi : ℂ) * I * ((2 * (Real.pi : ℂ) * I) ^ j * I * (altHalfSum j α : ℂ))
          = -(I * I) * (2 * (Real.pi : ℂ)) * (2 * (Real.pi : ℂ) * I) ^ j * (altHalfSum j α : ℂ) := by ring
        _ = (2 * (Real.pi : ℂ)) * (2 * (Real.pi : ℂ) * I) ^ j * (altHalfSum j α : ℂ) := by
            rw [Complex.I_mul_I]; ring
    have h2pi : ‖(2 : ℂ) * (Real.pi : ℂ)‖ = 2 * Real.pi := by
      rw [show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h2piI : ‖(2 : ℂ) * (Real.pi : ℂ) * I‖ = 2 * Real.pi := by
      rw [norm_mul, Complex.norm_I, mul_one, h2pi]
    rw [hprod, norm_mul, norm_mul, norm_pow, h2pi, h2piI,
      Complex.norm_real, Real.norm_eq_abs, ← pow_succ']
  -- Evaluate norm sum of F_cot at z
  have hF_bound := norm_iteratedDerivWithin_F_cot_le hj hz
  have hznorm : ∀ n : ℤ,
      ‖z + (n : ℂ)‖⁻¹ ^ (j + 1) =
      (2 * Real.pi) ^ (j + 1) *
        (Real.sqrt (((2 * (n : ℝ) + 1) * Real.pi) ^ 2 + α ^ 2))⁻¹ ^ (j + 1) := by
    intro n
    rw [← mul_pow]
    congr 1
    have hre : (z + (n : ℂ)).re = (2 * (n : ℝ) + 1) / 2 := by
      rw [Complex.add_re, hz_re, Complex.intCast_re]; ring
    have him : (z + (n : ℂ)).im = α / (2 * Real.pi) := by
      rw [Complex.add_im, hz_im, Complex.intCast_im, add_zero]
    have hnorm : ‖z + (n : ℂ)‖ =
        Real.sqrt (((2 * (n : ℝ) + 1) * Real.pi) ^ 2 + α ^ 2) / (2 * Real.pi) := by
      have h2pi : 0 < 2 * Real.pi := by positivity
      rw [eq_div_iff h2pi.ne']
      have hlhs : 0 ≤ ‖z + (n : ℂ)‖ * (2 * Real.pi) := by positivity
      rw [← Real.sqrt_sq hlhs]
      congr 1
      rw [mul_pow, Complex.sq_norm, Complex.normSq_apply, hre, him]
      field_simp [h2pi.ne']
    rw [hnorm, inv_div, div_eq_mul_inv]
  -- Split ℤ into nonnegative (n = r) and negative (n = -(r + 1))
  have hZ_split : ∑' n : ℤ, ‖z + (n : ℂ)‖⁻¹ ^ (j + 1) =
      2 * (2 * Real.pi) ^ (j + 1) *
        ∑' r : ℕ, (Real.sqrt ((((2 * r + 1 : ℕ) : ℝ) * Real.pi) ^ 2 + α ^ 2))⁻¹ ^ (j + 1) := by
    simp_rw [hznorm, tsum_mul_left]
    have hsum_nat : Summable (fun r : ℕ =>
        (Real.sqrt ((((2 * r + 1 : ℕ) : ℝ) * Real.pi) ^ 2 + α ^ 2))⁻¹ ^ (j + 1)) := by
      have h1 : ∀ r : ℕ,
          (Real.sqrt ((((2 * r + 1 : ℕ) : ℝ) * Real.pi) ^ 2 + α ^ 2))⁻¹ ^ (j + 1) ≤
          ((Real.pi : ℝ)⁻¹ ^ (j + 1)) * (((r + 1 : ℕ) : ℝ)⁻¹ ^ 2) := by
        intro r
        have hbase : ((r + 1 : ℕ) : ℝ) * Real.pi ≤
            Real.sqrt ((((2 * r + 1 : ℕ) : ℝ) * Real.pi) ^ 2 + α ^ 2) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ ((r + 1 : ℕ) : ℝ) * Real.pi)]
          apply Real.sqrt_le_sqrt
          have h12 : ((r + 1 : ℕ) : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) := by push_cast; linarith
          have h12pi : ((r + 1 : ℕ) : ℝ) * Real.pi ≤ ((2 * r + 1 : ℕ) : ℝ) * Real.pi :=
            mul_le_mul_of_nonneg_right h12 Real.pi_pos.le
          have hrpi : 0 ≤ ((r + 1 : ℕ) : ℝ) * Real.pi := by positivity
          nlinarith [sq_nonneg α, h12pi, hrpi]
        have hinv := (inv_le_inv₀ (lt_of_lt_of_le (by positivity) hbase) (by positivity)).mpr hbase
        have hpow := pow_le_pow_left₀ (by positivity) hinv (j + 1)
        conv_rhs at hpow => rw [mul_inv, mul_pow]
        have hle2 : ((r + 1 : ℕ) : ℝ)⁻¹ ^ (j + 1) ≤ ((r + 1 : ℕ) : ℝ)⁻¹ ^ 2 := by
          have hle1 : ((r + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by push_cast; linarith)
          exact pow_le_pow_of_le_one (by positivity) hle1 (by omega)
        calc _ ≤ ((r + 1 : ℕ) : ℝ)⁻¹ ^ (j + 1) * Real.pi⁻¹ ^ (j + 1) := hpow
          _ ≤ ((r + 1 : ℕ) : ℝ)⁻¹ ^ 2 * Real.pi⁻¹ ^ (j + 1) := by gcongr
          _ = Real.pi⁻¹ ^ (j + 1) * ((r + 1 : ℕ) : ℝ)⁻¹ ^ 2 := by ring
      have hbase_sum : Summable (fun r : ℕ => ((r + 1 : ℕ) : ℝ)⁻¹ ^ 2) := by
        have := Real.summable_nat_pow_inv.mpr (show 1 < 2 by omega)
        rw [← summable_nat_add_iff 1] at this
        simpa [inv_pow] using this
      exact Summable.of_nonneg_of_le (fun _ => by positivity) h1 (hbase_sum.mul_left _)
    have hEqInl : ∀ r : ℕ,
        (Real.sqrt (((2 * ((r : ℤ) : ℝ) + 1) * Real.pi) ^ 2 + α ^ 2))⁻¹ ^ (j + 1) =
        (Real.sqrt ((((2 * r + 1 : ℕ) : ℝ) * Real.pi) ^ 2 + α ^ 2))⁻¹ ^ (j + 1) := by
      intro r; push_cast; rfl
    have hEqInr : ∀ r : ℕ,
        (Real.sqrt (((2 * ((-((r : ℤ) + 1) : ℤ) : ℝ) + 1) * Real.pi) ^ 2 + α ^ 2))⁻¹ ^ (j + 1) =
        (Real.sqrt ((((2 * r + 1 : ℕ) : ℝ) * Real.pi) ^ 2 + α ^ 2))⁻¹ ^ (j + 1) := by
      intro r
      have hsq : ((2 * ((-((r : ℤ) + 1) : ℤ) : ℝ) + 1) * Real.pi) ^ 2 =
          ((((2 * r + 1 : ℕ) : ℝ) * Real.pi) ^ 2) := by push_cast; ring
      rw [hsq]
    rw [tsum_int_even_symm hsum_nat hEqInl hEqInr]
    ring
  rw [heq_deriv, hG_norm] at hF_bound
  rw [hZ_split] at hF_bound
  have h2pi_pos : 0 < (2 * Real.pi) ^ (j + 1) := by positivity
  have hcancel : |altHalfSum j α| ≤
      2 * (Nat.factorial j : ℝ) *
        ∑' r : ℕ, (Real.sqrt ((((2 * r + 1 : ℕ) : ℝ) * Real.pi) ^ 2 + α ^ 2))⁻¹ ^ (j + 1) := by
    have hmul : (2 * Real.pi) ^ (j + 1) * |altHalfSum j α| ≤
        (2 * Real.pi) ^ (j + 1) * (2 * (Nat.factorial j : ℝ) *
          ∑' r : ℕ, (Real.sqrt ((((2 * r + 1 : ℕ) : ℝ) * Real.pi) ^ 2 + α ^ 2))⁻¹ ^ (j + 1)) := by
      linarith
    exact le_of_mul_le_mul_left hmul h2pi_pos
  calc |altHalfSum j α|
      ≤ 2 * (Nat.factorial j : ℝ) *
          ∑' r : ℕ, (Real.sqrt ((((2 * r + 1 : ℕ) : ℝ) * Real.pi) ^ 2 + α ^ 2))⁻¹ ^ (j + 1) := hcancel
    _ ≤ 2 * (Nat.factorial j : ℝ) * ((1 + R / 4) / R ^ (j + 1)) := by
        gcongr; exact tsum_odd_sq_add_le hj α
    _ = 2 * (Nat.factorial j : ℝ) * (1 + R / 4) / R ^ (j + 1) := by ring

end StellatedTower.Ehrhart
