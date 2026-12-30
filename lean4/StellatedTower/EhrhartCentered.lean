import StellatedTower.EhrhartDefs
import StellatedTower.EhrhartGeometry
import StellatedTower.EhrhartPoisson
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# StellatedTower.EhrhartCentered — Theorem 2 (Centered Positivity) & Generating-Function Bridges

This module establishes:
1. **Centered Expansion of `L_{Q_d}`:**
   `L_{Q_d}(s - 1/2) = ∑_{m=0}^{⌊d/2⌋} q_{d,m} s^{d - 2m}`,
   with `q_{d,m} = ((-1)^m e_m(a_1^2, ...) / d!) · M(d + 1, d - 2m)`.
2. **Exact Evaluation & Positivity of `M(n, n - 1 - 2m)` (Theorem 2):**
   - At `k = 0` (`n = 2m + 1`): Pascal telescoping `M(2m + 1, 0) = (-1)^m C(2m, m)`.
   - At `k ≥ 1` (`p = k + 1 = n - 2m ≥ 2`): Laplace-damping identity
     `∫_0^∞ (sin^n ξ / ξ^p) dξ = (-1)^m (π / (2^n (p-1)!)) M(n, p-1)`,
     together with `0 < ∫_0^∞ (sin^n ξ / ξ^p) dξ ≤ 2`.
   - Consequences for ALL `d ≥ 1` and `m ≤ d / 2`:
     `0 < q_{d,m} ≤ (4 · 2^d · (d - 2m)! / (π · d!)) e_m(d)`
     and elementary Ehrhart positivity `0 < (ehrhartPoly_Q d).coeff k` for all `k ≤ d`.
3. **Analytic Bridges for Lemmas A & B:**
   - Ehrhart generating-function bridge:
     `e^{-α/2} h*(Q_d; -e^{-α}) / (1 + e^{-α})^{d+1} = ∑_{m=0}^{⌊d/2⌋} q_{d,m} altHalfSum (d - 2m) α`.
   - Multisection identity for `h*(T_+^(d); -r^{d+1})` valid on ALL `r ∈ [0, 1]`.
-/

namespace StellatedTower.Ehrhart

open Real Complex Filter Topology
open scoped BigOperators Nat

/-! ## 1. Centered Expansion of `ehrhartPoly_Q` -/

/-- Symmetric shifts `a_i = (d - 1)/2 - i` for `i < ⌊d/2⌋`. -/
noncomputable def symShift (d i : ℕ) : ℝ :=
  ((d : ℝ) - 1) / 2 - (i : ℝ)

/-- Elementary symmetric polynomial `e_m(a_0^2, ..., a_{⌊d/2⌋-1}^2)`. -/
noncomputable def elemSymSq (d m : ℕ) : ℝ :=
  ∑ S ∈ (Finset.range (d / 2)).powersetCard m, ∏ i ∈ S, (symShift d i) ^ 2

/-- Alternating binomial moment `M(n, k) = ∑_{j=0}^{⌊(n-1)/2⌋} (-1)^j C(n, j) (n - 2j)^k`. -/
noncomputable def altBinomMoment (n k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range ((n - 1) / 2 + 1),
    ((-1 : ℝ) ^ j) * (Nat.choose n j : ℝ) * (((n - 2 * j : ℕ) : ℝ) ^ k)

/-- Centered Ehrhart coefficient `q_{d, m}` in `L_{Q_d}(s - 1/2) = ∑_m q_{d,m} s^{d - 2m}`. -/
noncomputable def qCoeff (d m : ℕ) : ℝ :=
  ((-1 : ℝ) ^ m * elemSymSq d m / (Nat.factorial d : ℝ)) * altBinomMoment (d + 1) (d - 2 * m)

lemma symShift_pos {d i : ℕ} (hi : i < d / 2) : 0 < symShift d i := by
  unfold symShift
  have h2 : 2 * i + 1 < d := by omega
  have h2r : (2 : ℝ) * (i : ℝ) + 1 < (d : ℝ) := by exact_mod_cast h2
  linarith

lemma elemSymSq_zero (d : ℕ) : elemSymSq d 0 = 1 := by
  simp [elemSymSq]

lemma elemSymSq_pos {d m : ℕ} (hm : m ≤ d / 2) : 0 < elemSymSq d m := by
  unfold elemSymSq
  have hne : ((Finset.range (d / 2)).powersetCard m).Nonempty := by
    refine ⟨Finset.range m, Finset.mem_powersetCard.mpr ⟨Finset.range_mono hm, Finset.card_range m⟩⟩
  refine Finset.sum_pos (fun S hS => ?_) hne
  refine Finset.prod_pos (fun i hi => ?_)
  have hir : i ∈ Finset.range (d / 2) := (Finset.mem_powersetCard.mp hS).1 hi
  exact sq_pos_of_pos (symShift_pos (Finset.mem_range.mp hir))

/-- Symmetric pairing of `∏_{r=0}^{d-1} (w + r + 1 - (d + 1)/2)`. -/
private lemma prod_centered_factors (d : ℕ) (w : ℝ) :
    ∏ r ∈ Finset.range d, (w + ((r + 1 : ℕ) : ℝ) - ((d + 1 : ℕ) : ℝ) / 2) =
      w ^ (d % 2) * ∏ i ∈ Finset.range (d / 2), (w ^ 2 - (symShift d i) ^ 2) := by
  let M : ℕ := d / 2
  have hpair : ∀ i : ℕ, i < M →
      (w + ((i + 1 : ℕ) : ℝ) - ((d + 1 : ℕ) : ℝ) / 2) *
      (w + (((d - 1 - i) + 1 : ℕ) : ℝ) - ((d + 1 : ℕ) : ℝ) / 2) =
      w ^ 2 - (symShift d i) ^ 2 := by
    intro i hi
    have h1 : d - 1 - i + 1 = d - i := by omega
    have h2 : i ≤ d := by omega
    rw [h1, Nat.cast_sub h2]
    unfold symShift
    push_cast
    ring
  rcases Nat.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hd2 : d = 2 * k := by omega
    have hM : M = k := by dsimp [M]; omega
    have hmod : d % 2 = 0 := by omega
    rw [hmod, pow_zero, one_mul]
    have hsplit : Finset.range d = Finset.range k ∪ (Finset.range k).image (fun i => d - 1 - i) := by
      ext r
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hr
        by_cases hlt : r < k
        · exact Or.inl hlt
        · exact Or.inr ⟨d - 1 - r, by omega, by omega⟩
      · rintro (hr | ⟨i, hi, rfl⟩) <;> omega
    have hdisj : Disjoint (Finset.range k) ((Finset.range k).image (fun i => d - 1 - i)) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [Finset.mem_range, Finset.mem_image] at hr1 hr2
      rcases hr2 with ⟨i, hi, rfl⟩
      omega
    have hinj : Set.InjOn (fun i : ℕ => d - 1 - i) (Finset.range k : Set ℕ) := by
      intro a ha b hb hab
      dsimp only at hab
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      omega
    rw [hsplit, Finset.prod_union hdisj, Finset.prod_image (fun a ha b hb hab => hinj ha hb hab),
      ← Finset.prod_mul_distrib, show d / 2 = k from hM]
    refine Finset.prod_congr rfl (fun i hi => hpair i (by rw [hM]; exact Finset.mem_range.mp hi))
  · have hd2 : d = 2 * k + 1 := hk
    have hM : M = k := by dsimp [M]; omega
    have hmod : d % 2 = 1 := by omega
    rw [hmod, pow_one]
    have hsplit : Finset.range d =
        insert k (Finset.range k ∪ (Finset.range k).image (fun i => d - 1 - i)) := by
      ext r
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hr
        by_cases hEq : r = k
        · exact Or.inl hEq
        · by_cases hlt : r < k
          · exact Or.inr (Or.inl hlt)
          · exact Or.inr (Or.inr ⟨d - 1 - r, by omega, by omega⟩)
      · rintro (rfl | hr | ⟨i, hi, rfl⟩) <;> omega
    have hnotmem : k ∉ Finset.range k ∪ (Finset.range k).image (fun i => d - 1 - i) := by
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image, not_or, not_exists, not_and]
      exact ⟨by omega, fun i hi => by omega⟩
    have hdisj : Disjoint (Finset.range k) ((Finset.range k).image (fun i => d - 1 - i)) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [Finset.mem_range, Finset.mem_image] at hr1 hr2
      rcases hr2 with ⟨i, hi, rfl⟩
      omega
    have hinj : Set.InjOn (fun i : ℕ => d - 1 - i) (Finset.range k : Set ℕ) := by
      intro a ha b hb hab
      dsimp only at hab
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      omega
    rw [hsplit, Finset.prod_insert hnotmem, Finset.prod_union hdisj,
      Finset.prod_image (fun a ha b hb hab => hinj ha hb hab),
      ← Finset.prod_mul_distrib, show d / 2 = k from hM]
    have hmid : w + ((k + 1 : ℕ) : ℝ) - ((d + 1 : ℕ) : ℝ) / 2 = w := by
      rw [hd2]; push_cast; ring
    rw [hmid]
    congr 1
    refine Finset.prod_congr rfl (fun i hi => hpair i (by rw [hM]; exact Finset.mem_range.mp hi))

/-- Vieta expansion of `∏_{i=0}^{M-1} (w^2 - a_i^2)`. -/
private lemma prod_sub_sq_expand (d : ℕ) (w : ℝ) :
    ∏ i ∈ Finset.range (d / 2), (w ^ 2 - (symShift d i) ^ 2) =
      ∑ m ∈ Finset.range (d / 2 + 1),
        (-1 : ℝ) ^ m * elemSymSq d m * (w ^ 2) ^ (d / 2 - m) := by
  have h1 : ∀ i : ℕ, w ^ 2 - (symShift d i) ^ 2 = (-(symShift d i) ^ 2) + w ^ 2 := fun _ => by ring
  simp_rw [h1]
  rw [Finset.prod_add]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := Finset.card)
    (t := Finset.range (d / 2 + 1))
    (fun S hS => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
      have := Finset.card_le_card (Finset.mem_powerset.mp hS)
      simpa using this)))]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have hfilt : (Finset.range (d / 2)).powerset.filter (fun S => S.card = m) =
      (Finset.range (d / 2)).powersetCard m := by
    ext S; simp [Finset.mem_powersetCard]
  rw [hfilt, elemSymSq, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  have ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS
  have hprod_neg : ∏ i ∈ S, (-(symShift d i) ^ 2) = (-1 : ℝ) ^ m * ∏ i ∈ S, (symShift d i) ^ 2 := by
    rw [← hcard]
    simp_rw [show ∀ i : ℕ, -(symShift d i) ^ 2 = (-1 : ℝ) * (symShift d i) ^ 2 by intro; ring]
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hprod_w : ∏ _i ∈ Finset.range (d / 2) \ S, w ^ 2 = (w ^ 2) ^ (d / 2 - m) := by
    rw [Finset.prod_const, Finset.card_sdiff_of_subset hsub, Finset.card_range, hcard]
  rw [hprod_neg, hprod_w]

/-- Centered expansion of `risingBinomPoly d` around `-(d + 1)/2`. -/
lemma risingBinomPoly_centered (d : ℕ) (w : ℝ) :
    (risingBinomPoly d).eval (w - ((d + 1 : ℕ) : ℝ) / 2) =
      (Nat.factorial d : ℝ)⁻¹ *
        ∑ m ∈ Finset.range (d / 2 + 1), (-1 : ℝ) ^ m * elemSymSq d m * w ^ (d - 2 * m) := by
  rw [risingBinomPoly_eval]
  congr 1
  have harg : ∀ r : ℕ, w - ((d + 1 : ℕ) : ℝ) / 2 + ((r + 1 : ℕ) : ℝ) =
      w + ((r + 1 : ℕ) : ℝ) - ((d + 1 : ℕ) : ℝ) / 2 := fun _ => by ring
  simp_rw [harg]
  rw [prod_centered_factors, prod_sub_sq_expand, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hmle : m ≤ d / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hexp : d % 2 + 2 * (d / 2 - m) = d - 2 * m := by omega
  calc w ^ (d % 2) * ((-1 : ℝ) ^ m * elemSymSq d m * (w ^ 2) ^ (d / 2 - m))
      = (-1 : ℝ) ^ m * elemSymSq d m * (w ^ (d % 2) * w ^ (2 * (d / 2 - m))) := by
        rw [← pow_mul]; ring
    _ = (-1 : ℝ) ^ m * elemSymSq d m * w ^ (d - 2 * m) := by
        rw [← pow_add, hexp]

/-- **Centered Expansion of `ehrhartPoly_Q`:**
`L_{Q_d}(s - 1/2) = ∑_{m=0}^{⌊d/2⌋} q_{d,m} s^{d - 2m}`. -/
theorem ehrhartPoly_Q_centered (d : ℕ) (s : ℝ) :
    (ehrhartPoly_Q d).eval (s - 1 / 2) =
      ∑ m ∈ Finset.range (d / 2 + 1), qCoeff d m * s ^ (d - 2 * m) := by
  unfold ehrhartPoly_Q
  simp only [← Polynomial.coe_evalRingHom, map_sum, map_mul]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
  have harg : ∀ j ∈ Finset.range (d / 2 + 1),
      ((d + 1 - 2 * j : ℕ) : ℝ) * (s - 1 / 2) - (j : ℝ) =
      ((d + 1 - 2 * j : ℕ) : ℝ) * s - ((d + 1 : ℕ) : ℝ) / 2 := by
    intro j hj
    have hjle : 2 * j ≤ d + 1 := by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega
    rw [Nat.cast_sub hjle]
    push_cast; ring
  have hstep : ∑ j ∈ Finset.range (d / 2 + 1),
      ((-1 : ℝ) ^ j * (Nat.choose (d + 1) j : ℝ)) *
        (risingBinomPoly d).eval (((d + 1 - 2 * j : ℕ) : ℝ) * (s - 1 / 2) - (j : ℝ)) =
      ∑ j ∈ Finset.range (d / 2 + 1),
        ∑ m ∈ Finset.range (d / 2 + 1),
          (((-1 : ℝ) ^ j * (Nat.choose (d + 1) j : ℝ)) *
            ((Nat.factorial d : ℝ)⁻¹ * ((-1 : ℝ) ^ m * elemSymSq d m *
              (((d + 1 - 2 * j : ℕ) : ℝ) ^ (d - 2 * m) * s ^ (d - 2 * m))))) := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [harg j hj, risingBinomPoly_centered, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [mul_pow]
  rw [hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  unfold qCoeff altBinomMoment
  have hrange : (d + 1 - 1) / 2 + 1 = d / 2 + 1 := by omega
  rw [hrange, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [div_eq_mul_inv]; ring

/-! ## 2. Exact Evaluation of `altBinomMoment` via Pascal Telescoping & Laplace Damping -/

/-- Pascal telescoping: `∑_{j=0}^M (-1)^j C(N, j) = (-1)^M C(N - 1, M)` for `N ≥ 1`. -/
private lemma alt_sum_choose (N M : ℕ) (hN : 1 ≤ N) :
    ∑ j ∈ Finset.range (M + 1), ((-1 : ℝ) ^ j) * (Nat.choose N j : ℝ) =
      (-1 : ℝ) ^ M * (Nat.choose (N - 1) M : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hN' : N = (N - 1) + 1 := by omega
    conv_lhs => rw [hN', Nat.choose_succ_succ]
    push_cast
    rw [pow_succ]
    ring

/-- Case `k = 0` (`n = 2m + 1`): `M(2m + 1, 0) = (-1)^m C(2m, m)`. -/
theorem altBinomMoment_zero (m : ℕ) :
    altBinomMoment (2 * m + 1) 0 = (-1 : ℝ) ^ m * (Nat.choose (2 * m) m : ℝ) := by
  unfold altBinomMoment
  have hrange : (2 * m + 1 - 1) / 2 + 1 = m + 1 := by omega
  rw [hrange]
  simp only [pow_zero, mul_one]
  simpa using alt_sum_choose (2 * m + 1) m (by omega)

/-- Complex `n`-th alternating binomial difference of `(j + c)^r` vanishes for `r < n`. -/
private lemma alt_binom_sum_pow_zero : ∀ (n r : ℕ), r < n → ∀ c : ℂ,
    ∑ j ∈ Finset.range (n + 1), ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) * ((j : ℂ) + c) ^ r = 0
  | 0, _, hr, _ => absurd hr (Nat.not_lt_zero _)
  | n + 1, r, hr, c => by
    -- Split C(n + 1, j) = C(n, j) + C(n, j - 1)
    have hsplit : ∑ j ∈ Finset.range (n + 2),
        ((-1 : ℂ) ^ j) * (Nat.choose (n + 1) j : ℂ) * ((j : ℂ) + c) ^ r =
        ∑ j ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) *
            (((j : ℂ) + c) ^ r - (((j : ℂ) + c) + 1) ^ r) := by
      have h1 : ∑ j ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) * (((j : ℂ) + c) + 1) ^ r =
          ∑ j ∈ Finset.range (n + 1),
            ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) * (((j + 1 : ℕ) : ℂ) + c) ^ r := by
        refine Finset.sum_congr rfl (fun j _ => by push_cast; ring)
      simp_rw [mul_sub, Finset.sum_sub_distrib, h1]
      rw [Finset.sum_range_succ' (f := fun j => ((-1 : ℂ) ^ j) * (Nat.choose (n + 1) j : ℂ) * ((j : ℂ) + c) ^ r)]
      rw [Finset.sum_range_succ (f := fun j => ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) * (((j + 1 : ℕ) : ℂ) + c) ^ r)]
      rw [Finset.sum_range_succ' (f := fun j => ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) * ((j : ℂ) + c) ^ r)]
      -- Combine using C(n + 1, j + 1) = C(n, j) + C(n, j + 1)
      have htail : ∑ j ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ (j + 1)) * (Nat.choose (n + 1) (j + 1) : ℂ) * (((j + 1 : ℕ) : ℂ) + c) ^ r =
          (∑ j ∈ Finset.range n,
            ((-1 : ℂ) ^ (j + 1)) * (Nat.choose n (j + 1) : ℂ) * (((j + 1 : ℕ) : ℂ) + c) ^ r) -
          (∑ j ∈ Finset.range n,
            ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) * (((j + 1 : ℕ) : ℂ) + c) ^ r) -
          ((-1 : ℂ) ^ n) * (Nat.choose n n : ℂ) * (((n + 1 : ℕ) : ℂ) + c) ^ r := by
        rw [Finset.sum_range_succ, Nat.choose_self, Nat.choose_self]
        have hsum_n : ∑ j ∈ Finset.range n,
            ((-1 : ℂ) ^ (j + 1)) * (Nat.choose (n + 1) (j + 1) : ℂ) * (((j + 1 : ℕ) : ℂ) + c) ^ r =
            (∑ j ∈ Finset.range n,
              ((-1 : ℂ) ^ (j + 1)) * (Nat.choose n (j + 1) : ℂ) * (((j + 1 : ℕ) : ℂ) + c) ^ r) -
            (∑ j ∈ Finset.range n,
              ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) * (((j + 1 : ℕ) : ℂ) + c) ^ r) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
          ring
        rw [hsum_n, pow_succ]; ring
      rw [htail]
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
      ring
    rw [hsplit]
    have hdiff : ∀ j : ℕ, ((j : ℂ) + c) ^ r - (((j : ℂ) + c) + 1) ^ r =
        -∑ s ∈ Finset.range r, (Nat.choose r s : ℂ) * ((j : ℂ) + c) ^ s := by
      intro j
      rw [add_pow ((j : ℂ) + c) 1 r, Finset.sum_range_succ]
      simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one]
      have hcomm : ∑ s ∈ Finset.range r, ((j : ℂ) + c) ^ s * (Nat.choose r s : ℂ) =
          ∑ s ∈ Finset.range r, (Nat.choose r s : ℂ) * ((j : ℂ) + c) ^ s :=
        Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
      rw [hcomm]; ring
    simp_rw [hdiff, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [neg_eq_zero]
    refine Finset.sum_eq_zero (fun s hs => ?_)
    have hslt : s < n := by have := Finset.mem_range.mp hs; omega
    have hpull : ∑ j ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) * ((Nat.choose r s : ℂ) * ((j : ℂ) + c) ^ s) =
        (Nat.choose r s : ℂ) * ∑ j ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) * ((j : ℂ) + c) ^ s := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hpull, alt_binom_sum_pow_zero n s hslt c, mul_zero]

/-- Complex `n`-th alternating binomial difference of `(a + b * j)^r` vanishes for `r < n`. -/
private lemma alt_binom_sum_linear_pow_zero {n r : ℕ} (hr : r < n) (a b : ℂ) :
    ∑ j ∈ Finset.range (n + 1),
      ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) * (a + b * (j : ℂ)) ^ r = 0 := by
  by_cases hb : b = 0
  · subst hb
    simp only [zero_mul, add_zero, ← Finset.sum_mul]
    have h0 := alt_binom_sum_pow_zero n 0 (by omega) 0
    simp only [pow_zero, mul_one] at h0
    rw [h0, zero_mul]
  · have hfac : ∀ j : ℕ, (a + b * (j : ℂ)) ^ r = b ^ r * ((j : ℂ) + a / b) ^ r := by
      intro j; rw [← mul_pow]; congr 1; field_simp [hb]; ring
    simp_rw [hfac]
    have hpull : ∑ j ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) * (b ^ r * ((j : ℂ) + a / b) ^ r) =
        b ^ r * ∑ j ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) * ((j : ℂ) + a / b) ^ r := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hpull, alt_binom_sum_pow_zero n r hr (a / b), mul_zero]

/-- Complex exponential expansion of `sin^n ξ`:
`(sin ξ)^n = (2i)^{-n} ∑_{j=0}^n (-1)^j C(n, j) exp(i (n - 2j) ξ)`. -/
private lemma complex_sin_pow_eq (n : ℕ) (ξ : ℝ) :
    (((Real.sin ξ) ^ n : ℝ) : ℂ) =
      ((2 * I : ℂ)⁻¹ ^ n) *
        ∑ j ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) *
            Complex.exp (I * (((n : ℂ) - 2 * (j : ℂ)) * (ξ : ℂ))) := by
  have hsin : ((Real.sin ξ : ℝ) : ℂ) =
      (2 * I : ℂ)⁻¹ * ((-Complex.exp (-I * (ξ : ℂ))) + Complex.exp (I * (ξ : ℂ))) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have h1 : (ξ : ℂ) * I = I * (ξ : ℂ) := mul_comm _ _
    have h2 : (-(ξ : ℂ)) * I = -I * (ξ : ℂ) := by ring
    rw [h1, h2]
    have h2I : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    rw [eq_inv_mul_iff_mul_eq₀ h2I]
    linear_combination (Complex.exp (-I * (ξ : ℂ)) - Complex.exp (I * (ξ : ℂ))) * Complex.I_sq
  rw [Complex.ofReal_pow, hsin, mul_pow, add_pow]
  congr 1
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hexp1 : (-Complex.exp (-I * (ξ : ℂ))) ^ j =
      (-1 : ℂ) ^ j * Complex.exp ((j : ℂ) * (-I * (ξ : ℂ))) := by
    rw [show -Complex.exp (-I * (ξ : ℂ)) = (-1 : ℂ) * Complex.exp (-I * (ξ : ℂ)) by ring,
      mul_pow, ← Complex.exp_natCast_mul]
  have hexp2 : Complex.exp (I * (ξ : ℂ)) ^ (n - j) =
      Complex.exp (((n - j : ℕ) : ℂ) * (I * (ξ : ℂ))) := (Complex.exp_natCast_mul _ _).symm
  rw [hexp1, hexp2]
  have hcomb : Complex.exp ((j : ℂ) * (-I * (ξ : ℂ))) *
      Complex.exp (((n - j : ℕ) : ℂ) * (I * (ξ : ℂ))) =
      Complex.exp (I * (((n : ℂ) - 2 * (j : ℂ)) * (ξ : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    rw [Nat.cast_sub hjle]
    ring
  calc (-1 : ℂ) ^ j * Complex.exp ((j : ℂ) * (-I * (ξ : ℂ))) *
        Complex.exp (((n - j : ℕ) : ℂ) * (I * (ξ : ℂ))) * (Nat.choose n j : ℂ)
      = (-1 : ℂ) ^ j * (Nat.choose n j : ℂ) *
        (Complex.exp ((j : ℂ) * (-I * (ξ : ℂ))) *
          Complex.exp (((n - j : ℕ) : ℂ) * (I * (ξ : ℂ)))) := by ring
    _ = (-1 : ℂ) ^ j * (Nat.choose n j : ℂ) *
        Complex.exp (I * (((n : ℂ) - 2 * (j : ℂ)) * (ξ : ℂ))) := by rw [hcomb]

/-- Integrability bound `|(sin ξ)^n / ξ^r| ≤ 1` for `r ≤ n` and `ξ > 0`. -/
private lemma abs_sin_pow_div_pow_le_one {n r : ℕ} (hrn : r ≤ n) {ξ : ℝ} (hξ : 0 < ξ) :
    |(Real.sin ξ) ^ n / ξ ^ r| ≤ 1 := by
  rw [abs_div, abs_pow, abs_pow, abs_of_pos hξ]
  by_cases h1 : ξ ≤ 1
  · have hsin : |Real.sin ξ| ≤ ξ := by
      simpa [abs_of_pos hξ] using Real.abs_sin_le_abs (x := ξ)
    calc |Real.sin ξ| ^ n / ξ ^ r
        ≤ ξ ^ n / ξ ^ r := by gcongr
      _ = ξ ^ (n - r) := by
          rw [div_eq_mul_inv, ← pow_sub₀ ξ hξ.ne' hrn]
      _ ≤ 1 ^ (n - r) := pow_le_pow_left₀ hξ.le h1 _
      _ = 1 := one_pow _
  · have hgt : 1 < ξ := lt_of_not_ge h1
    have hsin : |Real.sin ξ| ≤ 1 := Real.abs_sin_le_one ξ
    have hpow1 : |Real.sin ξ| ^ n ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hsin n
    have hpow2 : 1 ≤ ξ ^ r := one_le_pow₀ hgt.le
    rw [div_le_one (by positivity)]
    exact le_trans hpow1 hpow2

/-- Uniform L¹ dominating function on `(0, ∞)` for `r ≥ 2, r ≤ n`: `1` on `(0, 1]`, `ξ^{-2}` on `(1, ∞)`. -/
private noncomputable def sinDivDom (ξ : ℝ) : ℝ :=
  if ξ ≤ 1 then 1 else ξ ^ (-2 : ℝ)

private lemma integrableOn_sinDivDom :
    MeasureTheory.IntegrableOn sinDivDom (Set.Ioi (0 : ℝ)) := by
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hx; by_cases h : x ≤ 1
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr (lt_of_not_ge h)
    · rintro (⟨hx, _⟩ | hx) <;> linarith
  rw [hsplit]
  refine MeasureTheory.IntegrableOn.union ?_ ?_
  · have hc : MeasureTheory.IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc (0 : ℝ) 1) :=
      MeasureTheory.integrableOn_const (by simp)
    refine hc.congr_fun (fun x hx => ?_) measurableSet_Ioc
    simp [sinDivDom, hx.2]
  · have hr : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    refine hr.congr_fun (fun x hx => ?_) measurableSet_Ioi
    have hnot : ¬ x ≤ 1 := not_le.mpr hx
    simp [sinDivDom, hnot]

private lemma abs_sin_pow_div_pow_le_dom {n r : ℕ} (hr2 : 2 ≤ r) (hrn : r ≤ n) {ξ : ℝ} (hξ : 0 < ξ) :
    |(Real.sin ξ) ^ n / ξ ^ r| ≤ sinDivDom ξ := by
  unfold sinDivDom
  split_ifs with h1
  · exact abs_sin_pow_div_pow_le_one hrn hξ
  · have hgt : 1 < ξ := lt_of_not_ge h1
    rw [abs_div, abs_pow, abs_pow, abs_of_pos hξ]
    have hsin : |Real.sin ξ| ^ n ≤ 1 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one ξ) n
    have hpow : ξ ^ (2 : ℕ) ≤ ξ ^ r := pow_le_pow_right₀ hgt.le hr2
    have hrpow : ξ ^ (-2 : ℝ) = (ξ ^ (2 : ℕ))⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hξ.le, Real.rpow_natCast]
    rw [hrpow]
    calc |Real.sin ξ| ^ n / ξ ^ r
        ≤ 1 / ξ ^ r := by gcongr
      _ = (ξ ^ r)⁻¹ := one_div _
      _ ≤ (ξ ^ (2 : ℕ))⁻¹ := (inv_le_inv₀ (by positivity) (by positivity)).mpr hpow

/-- Laplace-damped integral `G_r(ε) = ∫_0^∞ e^{-ε ξ} (sin^n ξ / ξ^r) dξ` in `ℂ`. -/
private noncomputable def G_laplace (n r : ℕ) (ε : ℝ) : ℂ :=
  ∫ ξ in Set.Ioi (0 : ℝ), Complex.exp (-(ε : ℂ) * (ξ : ℂ)) * (((Real.sin ξ) ^ n / ξ ^ r : ℝ) : ℂ)

/-- Closed-form Laplace antiderivative `H_r(ε)` in `ℂ`. -/
private noncomputable def H_laplace (n r : ℕ) (ε : ℝ) : ℂ :=
  match r with
  | 0 => ((2 * I : ℂ)⁻¹ ^ n) *
      ∑ j ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) *
          ((ε : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ)))⁻¹
  | r' + 1 =>
      ((-1 : ℂ) ^ (r' + 1)) * ((2 * I : ℂ)⁻¹ ^ n) * ((Nat.factorial r' : ℂ)⁻¹) *
        ∑ j ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) *
            ((ε : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ))) ^ r' *
              Complex.log ((ε : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ)))

private lemma integrable_finset_sum_aux {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : MeasureTheory.Measure ℝ} {s : Finset ι} {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    MeasureTheory.Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma integral_finset_sum_aux {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : MeasureTheory.Measure ℝ} {s : Finset ι} {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_finset_sum_aux (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma summable_finset_sum_aux {ι α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {s : Finset ι} {f : ι → α → M}
    (hf : ∀ i ∈ s, Summable (f i)) :
    Summable (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma tendsto_finset_sum_aux {ι α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} {s : Finset ι} {f : ι → α → M} {L : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (L i))) :
    Tendsto (fun a => ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma integrableOn_G_integrand (n r : ℕ) (hrn : r ≤ n) {ε : ℝ} (hε : 0 < ε) :
    MeasureTheory.IntegrableOn
      (fun ξ : ℝ => Complex.exp (-(ε : ℂ) * (ξ : ℂ)) * (((Real.sin ξ) ^ n / ξ ^ r : ℝ) : ℂ))
      (Set.Ioi (0 : ℝ)) := by
  have hexp : MeasureTheory.IntegrableOn (fun ξ : ℝ => Real.exp (-ε * ξ)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) 0
  refine hexp.mono' ?_ ?_
  · refine MeasureTheory.AEStronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact Complex.continuous_ofReal.continuousOn.comp
      (ContinuousOn.div (Real.continuous_sin.pow n).continuousOn (continuous_id.pow r).continuousOn
        (fun x hx => pow_ne_zero r (ne_of_gt hx)))
      (fun _ _ => Set.mem_univ _)
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with ξ hξ
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    have hre : (-(ε : ℂ) * (ξ : ℂ)).re = -ε * ξ := by simp
    rw [hre]
    calc Real.exp (-ε * ξ) * |(Real.sin ξ) ^ n / ξ ^ r|
        ≤ Real.exp (-ε * ξ) * 1 := by gcongr; exact abs_sin_pow_div_pow_le_one hrn hξ
      _ = Real.exp (-ε * ξ) := mul_one _

/-- Base case `r = 0`: `G_laplace n 0 ε = H_laplace n 0 ε` for all `ε > 0`. -/
private lemma G_laplace_zero_eq (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    G_laplace n 0 ε = H_laplace n 0 ε := by
  unfold G_laplace H_laplace
  have hfun : ∀ ξ : ℝ,
      Complex.exp (-(ε : ℂ) * (ξ : ℂ)) * (((Real.sin ξ) ^ n / ξ ^ 0 : ℝ) : ℂ) =
      ((2 * I : ℂ)⁻¹ ^ n) *
        ∑ j ∈ Finset.range (n + 1),
          (((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ)) *
            Complex.exp ((-(ε : ℂ) + I * ((n : ℂ) - 2 * (j : ℂ))) * (ξ : ℂ)) := by
    intro ξ
    rw [pow_zero, div_one, complex_sin_pow_eq]
    have hpull : Complex.exp (-(ε : ℂ) * (ξ : ℂ)) *
        (((2 * I : ℂ)⁻¹ ^ n) * ∑ j ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) *
            Complex.exp (I * (((n : ℂ) - 2 * (j : ℂ)) * (ξ : ℂ)))) =
        ((2 * I : ℂ)⁻¹ ^ n) * ∑ j ∈ Finset.range (n + 1),
          (((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ)) *
            (Complex.exp (-(ε : ℂ) * (ξ : ℂ)) *
              Complex.exp (I * (((n : ℂ) - 2 * (j : ℂ)) * (ξ : ℂ)))) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hpull]
    congr 1; refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1; rw [← Complex.exp_add]; congr 1; ring
  simp_rw [hfun, MeasureTheory.integral_const_mul]
  congr 1
  have hint_j : ∀ j ∈ Finset.range (n + 1),
      MeasureTheory.IntegrableOn
        (fun ξ : ℝ => (((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ)) *
          Complex.exp ((-(ε : ℂ) + I * ((n : ℂ) - 2 * (j : ℂ))) * (ξ : ℂ)))
        (Set.Ioi (0 : ℝ)) := by
    intro j _
    have hre : (-(ε : ℂ) + I * ((n : ℂ) - 2 * (j : ℂ))).re < 0 := by
      have : (-(ε : ℂ) + I * ((n : ℂ) - 2 * (j : ℂ))).re = -ε := by
        simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im]
      linarith
    exact (integrableOn_exp_mul_complex_Ioi hre 0).const_mul _
  rw [integral_finset_sum_aux hint_j]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [MeasureTheory.integral_const_mul]
  have hre : (-(ε : ℂ) + I * ((n : ℂ) - 2 * (j : ℂ))).re < 0 := by
    have : (-(ε : ℂ) + I * ((n : ℂ) - 2 * (j : ℂ))).re = -ε := by
      simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im]
    linarith
  rw [integral_exp_mul_complex_Ioi hre 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hneg : -(ε : ℂ) + I * ((n : ℂ) - 2 * (j : ℂ)) =
      -((ε : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ))) := by ring
  rw [hneg, neg_div_neg_eq, one_div]

/-- Differentiation under the integral sign: `d/dε G_r(ε) = -G_{r-1}(ε)` for `1 ≤ r ≤ n, ε > 0`. -/
private lemma hasDerivAt_G_laplace (n r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n) {ε : ℝ} (hε : 0 < ε) :
    HasDerivAt (G_laplace n r) (-G_laplace n (r - 1) ε) ε := by
  let F : ℝ → ℝ → ℂ := fun e ξ =>
    Complex.exp (-(e : ℂ) * (ξ : ℂ)) * (((Real.sin ξ) ^ n / ξ ^ r : ℝ) : ℂ)
  let F' : ℝ → ℝ → ℂ := fun e ξ =>
    -(Complex.exp (-(e : ℂ) * (ξ : ℂ)) * (((Real.sin ξ) ^ n / ξ ^ (r - 1) : ℝ) : ℂ))
  let s : Set ℝ := Set.Ioi (ε / 2)
  have hs : s ∈ 𝓝 ε := isOpen_Ioi.mem_nhds (show ε / 2 < ε by linarith)
  have hF_meas : ∀ᶠ e in 𝓝 ε,
      MeasureTheory.AEStronglyMeasurable (F e) (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    filter_upwards [hs] with e he
    exact (integrableOn_G_integrand n r hrn (by linarith [show ε / 2 < e from he])).1
  have hF_int : MeasureTheory.Integrable (F ε) (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) :=
    integrableOn_G_integrand n r hrn hε
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' ε)
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) :=
    (integrableOn_G_integrand n (r - 1) (by omega) hε).neg.1
  have hbound_int : MeasureTheory.Integrable (fun ξ : ℝ => Real.exp (-(ε / 2) * ξ))
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have h_bound : ∀ᵐ ξ ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ e ∈ s, ‖F' e ξ‖ ≤ Real.exp (-(ε / 2) * ξ) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with ξ hξ e he
    dsimp [F']
    rw [norm_neg, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    have hre : (-(e : ℂ) * (ξ : ℂ)).re = -e * ξ := by simp
    rw [hre]
    have hexp_le : Real.exp (-e * ξ) ≤ Real.exp (-(ε / 2) * ξ) :=
      Real.exp_le_exp.mpr (by nlinarith [show ε / 2 < e from he, show (0 : ℝ) < ξ from hξ])
    calc Real.exp (-e * ξ) * |(Real.sin ξ) ^ n / ξ ^ (r - 1)|
        ≤ Real.exp (-(ε / 2) * ξ) * 1 := by
          gcongr; exact abs_sin_pow_div_pow_le_one (by omega) hξ
      _ = Real.exp (-(ε / 2) * ξ) := mul_one _
  have h_diff : ∀ᵐ ξ ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ e ∈ s, HasDerivAt (F · ξ) (F' e ξ) e := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with ξ hξ e _
    have hξ0 : ξ ≠ 0 := ne_of_gt hξ
    have hlin : HasDerivAt (fun x : ℝ => -(x : ℂ) * (ξ : ℂ)) (-(ξ : ℂ)) e := by
      have hc : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) e := Complex.ofRealCLM.hasDerivAt
      simpa using (hc.neg.mul_const (ξ : ℂ))
    have hexp : HasDerivAt (fun x : ℝ => Complex.exp (-(x : ℂ) * (ξ : ℂ)))
        (Complex.exp (-(e : ℂ) * (ξ : ℂ)) * (-(ξ : ℂ))) e :=
      (Complex.hasDerivAt_exp _).comp e hlin
    have hmul := hexp.mul_const (((Real.sin ξ) ^ n / ξ ^ r : ℝ) : ℂ)
    convert hmul using 1
    dsimp [F']
    have hpow : ξ ^ r = ξ * ξ ^ (r - 1) := by
      rw [← pow_succ', show r - 1 + 1 = r by omega]
    have hdiv : (-(ξ : ℂ)) * (((Real.sin ξ) ^ n / ξ ^ r : ℝ) : ℂ) =
        -(((Real.sin ξ) ^ n / ξ ^ (r - 1) : ℝ) : ℂ) := by
      have hreal : (-ξ) * ((Real.sin ξ) ^ n / ξ ^ r) = -((Real.sin ξ) ^ n / ξ ^ (r - 1)) := by
        rw [hpow]; field_simp [hξ0]
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, hreal, Complex.ofReal_neg]
    calc -(Complex.exp (-(e : ℂ) * (ξ : ℂ)) * (((Real.sin ξ) ^ n / ξ ^ (r - 1) : ℝ) : ℂ))
        = Complex.exp (-(e : ℂ) * (ξ : ℂ)) * (-(((Real.sin ξ) ^ n / ξ ^ (r - 1) : ℝ) : ℂ)) := by ring
      _ = Complex.exp (-(e : ℂ) * (ξ : ℂ)) * (-(ξ : ℂ)) *
          (((Real.sin ξ) ^ n / ξ ^ r : ℝ) : ℂ) := by rw [← hdiv]; ring
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  have hneg_int : (∫ ξ in Set.Ioi (0 : ℝ), F' ε ξ) = -G_laplace n (r - 1) ε := by
    dsimp [F', G_laplace]; exact MeasureTheory.integral_neg _
  rw [hneg_int] at hmain
  exact hmain

/-- Algebraic derivative of `H_r(ε)`: `d/dε H_r(ε) = -H_{r-1}(ε)` for `1 ≤ r ≤ n, ε > 0`. -/
private lemma hasDerivAt_H_laplace (n r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n) {ε : ℝ} (hε : 0 < ε) :
    HasDerivAt (H_laplace n r) (-H_laplace n (r - 1) ε) ε := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hslit : ∀ j : ℕ, (ε : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ)) ∈ Complex.slitPlane := by
    intro j
    apply Or.inl
    have : ((ε : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ))).re = ε := by
      simp [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im]
    linarith
  have hlin : ∀ j : ℕ, HasDerivAt (fun x : ℝ => (x : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ))) (1 : ℂ) ε := by
    intro j
    have hc : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) ε := Complex.ofRealCLM.hasDerivAt
    simpa using hc.sub_const (I * ((n : ℂ) - 2 * (j : ℂ)))
  cases r' with
  | zero =>
    change HasDerivAt (H_laplace n 1) (-H_laplace n 0 ε) ε
    unfold H_laplace
    simp only [zero_add, Nat.factorial_zero, Nat.cast_one, inv_one, mul_one, pow_zero, pow_one]
    have hsum : HasDerivAt
        (fun x : ℝ => ∑ j ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) *
            Complex.log ((x : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ))))
        (∑ j ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) *
            ((ε : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ)))⁻¹) ε := by
      refine HasDerivAt.fun_sum (fun j _ => ?_)
      have hlog := (hlin j).clog_real (hslit j)
      simpa [one_div] using hlog.const_mul (((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ))
    have hcm := hsum.const_mul ((-1 : ℂ) * ((2 * I : ℂ)⁻¹ ^ n))
    convert hcm using 1
    rw [neg_one_mul, neg_mul]
  | succ m =>
    have hterm : ∀ j : ℕ,
        HasDerivAt
          (fun x : ℝ => ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) *
            ((x : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ))) ^ (m + 1) *
              Complex.log ((x : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ))))
          (((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) *
            (((m + 1 : ℕ) : ℂ) * ((ε : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ))) ^ m *
              Complex.log ((ε : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ))) +
              ((ε : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ))) ^ m)) ε := by
      intro j
      have hpow : HasDerivAt
          (fun x : ℝ => ((x : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ))) ^ (m + 1))
          (((m + 1 : ℕ) : ℂ) * ((ε : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ))) ^ m * 1) ε :=
        (hlin j).pow (m + 1)
      have hlog := (hlin j).clog_real (hslit j)
      have hmul := (hpow.mul hlog).const_mul (((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ))
      have hne : (ε : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ)) ≠ 0 := Complex.slitPlane_ne_zero (hslit j)
      have hsimp : ((ε : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ))) ^ (m + 1) *
          (1 / ((ε : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ)))) =
          ((ε : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ))) ^ m := by
        rw [pow_succ, one_div, mul_assoc, mul_inv_cancel₀ hne, mul_one]
      have hfun_eq : (fun x : ℝ => ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) *
          ((x : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ))) ^ (m + 1) *
            Complex.log ((x : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ)))) =
          (fun x : ℝ => (((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ)) *
            (((x : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ))) ^ (m + 1) *
              Complex.log ((x : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ))))) := by
        ext x; ring
      rw [hfun_eq]
      convert hmul using 1
      rw [mul_one, hsimp]
    have hsum := HasDerivAt.fun_sum (u := Finset.range (n + 1)) (fun j _ => hterm j)
    -- The extra polynomial sum ∑ (-1)^j C(n, j) (ε - i(n - 2j))^m vanishes since m < n!
    have hpoly_zero : ∑ j ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) *
          ((ε : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ))) ^ m = 0 := by
      have heq : ∀ j : ℕ, ((ε : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ))) ^ m =
          (((ε : ℂ) - I * (n : ℂ)) + (2 * I) * (j : ℂ)) ^ m := fun _ => by ring_nf
      simp_rw [heq]
      exact alt_binom_sum_linear_pow_zero (by omega) _ _
    have hderiv_sum : ∑ j ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) *
          (((m + 1 : ℕ) : ℂ) * ((ε : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ))) ^ m *
            Complex.log ((ε : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ))) +
            ((ε : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ))) ^ m) =
        ((m + 1 : ℕ) : ℂ) * ∑ j ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) *
            ((ε : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ))) ^ m *
              Complex.log ((ε : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ))) := by
      simp_rw [mul_add, Finset.sum_add_distrib, hpoly_zero, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun _ _ => by ring)
    have hcm := hsum.const_mul
      (((-1 : ℂ) ^ (m + 1 + 1)) * ((2 * I : ℂ)⁻¹ ^ n) * ((Nat.factorial (m + 1) : ℂ)⁻¹))
    change HasDerivAt (fun x => (((-1 : ℂ) ^ (m + 1 + 1)) * ((2 * I : ℂ)⁻¹ ^ n) *
        ((Nat.factorial (m + 1) : ℂ)⁻¹)) * _) _ ε
    convert hcm using 1
    rw [hderiv_sum]
    change -(((-1 : ℂ) ^ (m + 1)) * ((2 * I : ℂ)⁻¹ ^ n) * ((Nat.factorial m : ℂ)⁻¹) * _) = _
    have hfac : (Nat.factorial (m + 1) : ℂ) = ((m + 1 : ℕ) : ℂ) * (Nat.factorial m : ℂ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hm1_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := by positivity
    have hfm_ne : (Nat.factorial m : ℂ) ≠ 0 := by positivity
    rw [hfac, mul_inv, pow_succ]
    field_simp [hm1_ne, hfm_ne]
    ring

/-- Decay at infinity: `G_laplace n r ε → 0` as `ε → +∞` (`r ≤ n`). -/
private lemma tendsto_G_laplace_atTop (n r : ℕ) (hrn : r ≤ n) :
    Tendsto (G_laplace n r) atTop (𝓝 0) := by
  have hnorm : ∀ ε : ℝ, 0 < ε → ‖G_laplace n r ε‖ ≤ ε⁻¹ := by
    intro ε hε
    unfold G_laplace
    calc ‖∫ ξ in Set.Ioi (0 : ℝ), Complex.exp (-(ε : ℂ) * (ξ : ℂ)) *
            (((Real.sin ξ) ^ n / ξ ^ r : ℝ) : ℂ)‖
        ≤ ∫ ξ in Set.Ioi (0 : ℝ), ‖Complex.exp (-(ε : ℂ) * (ξ : ℂ)) *
            (((Real.sin ξ) ^ n / ξ ^ r : ℝ) : ℂ)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-ε * ξ) := by
          refine MeasureTheory.setIntegral_mono_on (integrableOn_G_integrand n r hrn hε).norm
            (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) 0) measurableSet_Ioi (fun ξ hξ => ?_)
          rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
          have hre : (-(ε : ℂ) * (ξ : ℂ)).re = -ε * ξ := by simp
          rw [hre]
          calc Real.exp (-ε * ξ) * |(Real.sin ξ) ^ n / ξ ^ r|
              ≤ Real.exp (-ε * ξ) * 1 := by gcongr; exact abs_sin_pow_div_pow_le_one hrn hξ
            _ = Real.exp (-ε * ξ) := mul_one _
      _ = ε⁻¹ := by
          rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hε) 0]
          simp [one_div]
  refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ε hε
  exact hnorm ε hε

/-- Elementary Taylor remainder for `log (1 - w)` on `‖w‖ ≤ 1 / 2`:
`‖log (1 - w) + ∑_{s=1}^m w^s / s‖ ≤ 2 * ‖w‖^(m + 1)`. -/
private lemma complex_log_one_sub_taylor_bound (m : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.log (1 - w) + ∑ s ∈ Finset.range m, w ^ (s + 1) / ((s + 1 : ℕ) : ℂ)‖ ≤
      2 * ‖w‖ ^ (m + 1) := by
  let g : ℝ → ℂ := fun t =>
    Complex.log (1 - (t : ℂ) * w) + ∑ s ∈ Finset.range m, ((t : ℂ) * w) ^ (s + 1) / ((s + 1 : ℕ) : ℂ)
  let g' : ℝ → ℂ := fun t => -(((t : ℂ) * w) ^ m * w) / (1 - (t : ℂ) * w)
  have h1sub_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 / 2 ≤ ‖1 - (t : ℂ) * w‖ := by
    intro t ht
    have htw : ‖(t : ℂ) * w‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      nlinarith [ht.2, norm_nonneg w]
    have htri := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * w)
    rw [norm_one] at htri
    linarith
  have hslit : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - (t : ℂ) * w ∈ Complex.slitPlane := by
    intro t ht
    apply Or.inl
    have htw : ‖(t : ℂ) * w‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      nlinarith [ht.2, norm_nonneg w]
    have hre : ((t : ℂ) * w).re ≤ ‖(t : ℂ) * w‖ := Complex.re_le_norm _
    rw [Complex.sub_re, Complex.one_re]
    linarith
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Set.Icc (0 : ℝ) 1) t := by
    intro t ht
    have hlin : HasDerivAt (fun x : ℝ => 1 - (x : ℂ) * w) (-w) t := by
      have hc : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
      simpa using (hc.mul_const w).const_sub (1 : ℂ)
    have hlog := hlin.clog_real (hslit t ht)
    have hpoly : HasDerivAt
        (fun x : ℝ => ∑ s ∈ Finset.range m, ((x : ℂ) * w) ^ (s + 1) / ((s + 1 : ℕ) : ℂ))
        (∑ s ∈ Finset.range m, ((t : ℂ) * w) ^ s * w) t := by
      refine HasDerivAt.fun_sum (fun s _ => ?_)
      have hc : HasDerivAt (fun x : ℝ => (x : ℂ) * w) w t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
      have hp := (hc.pow (s + 1)).div_const ((s + 1 : ℕ) : ℂ)
      convert hp using 1
      have hsne : ((s + 1 : ℕ) : ℂ) ≠ 0 := by positivity
      rw [Nat.add_sub_cancel]; field_simp [hsne]
    have hgeom : (1 - (t : ℂ) * w) * (∑ s ∈ Finset.range m, ((t : ℂ) * w) ^ s) =
        1 - ((t : ℂ) * w) ^ m := by
      have h := geom_sum_mul ((t : ℂ) * w) m
      linear_combination -h
    have hne : 1 - (t : ℂ) * w ≠ 0 := Complex.slitPlane_ne_zero (hslit t ht)
    have htot := (hlog.add hpoly).hasDerivWithinAt (s := Set.Icc (0 : ℝ) 1)
    convert htot using 1
    dsimp [g']
    rw [← Finset.sum_mul]
    rw [div_add' _ _ _ hne]
    congr 1
    calc -(((t : ℂ) * w) ^ m * w)
        = -w + (1 - ((t : ℂ) * w) ^ m) * w := by ring
      _ = -w + ((1 - (t : ℂ) * w) * ∑ s ∈ Finset.range m, ((t : ℂ) * w) ^ s) * w := by rw [hgeom]
      _ = -w + (∑ s ∈ Finset.range m, ((t : ℂ) * w) ^ s) * w * (1 - (t : ℂ) * w) := by ring
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g' t‖ ≤ 2 * ‖w‖ ^ (m + 1) := by
    intro t ht
    dsimp [g']
    rw [norm_div, norm_neg, norm_mul, norm_pow, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg ht.1]
    have hden : 1 / 2 ≤ ‖1 - (t : ℂ) * w‖ := h1sub_norm t ht
    have ht1 : t ^ m ≤ 1 := by simpa using pow_le_pow_left₀ ht.1 ht.2 m
    calc (t * ‖w‖) ^ m * ‖w‖ / ‖1 - (t : ℂ) * w‖
        ≤ (t * ‖w‖) ^ m * ‖w‖ / (1 / 2) := by
          exact div_le_div_of_nonneg_left
            (mul_nonneg (pow_nonneg (mul_nonneg ht.1 (norm_nonneg w)) m) (norm_nonneg w))
            (by norm_num) hden
      _ = 2 * (t ^ m * ‖w‖ ^ (m + 1)) := by rw [mul_pow, pow_succ]; ring
      _ ≤ 2 * (1 * ‖w‖ ^ (m + 1)) := by gcongr
      _ = 2 * ‖w‖ ^ (m + 1) := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc 0 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = Complex.log (1 - w) + ∑ s ∈ Finset.range m, w ^ (s + 1) / ((s + 1 : ℕ) : ℂ) := by
    simp [g]
  rw [hg1, hg0, sub_zero, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt
  exact hmvt

/-- Decay at infinity: `H_laplace n r ε → 0` as `ε → +∞` (`1 ≤ r ≤ n`). -/
private lemma tendsto_H_laplace_atTop (n r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n) :
    Tendsto (H_laplace n r) atTop (𝓝 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  -- For ε ≥ 2 * n + 1, split log(ε - i c_j) = log ε + log(1 - i c_j / ε)
  -- and separate Taylor terms of degree ≤ m (vanish by alt_binom_sum_linear_pow_zero)
  -- from O(ε⁻¹) terms.
  let c : ℕ → ℂ := fun j => I * ((n : ℂ) - 2 * (j : ℂ))
  have hc_norm : ∀ j ∈ Finset.range (n + 1), ‖c j‖ ≤ (n : ℝ) := by
    intro j hj
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    dsimp [c]
    have heq : ((n : ℂ) - 2 * (j : ℂ)) = ((((n : ℝ) - 2 * (j : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
    rw [norm_mul, Complex.norm_I, one_mul, heq, Complex.norm_real, Real.norm_eq_abs]
    have hjr : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hjle
    rw [abs_le]; constructor <;> linarith
  let S : ℝ → ℂ := fun ε =>
    ∑ j ∈ Finset.range (n + 1),
      ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) * ((ε : ℂ) - c j) ^ m * Complex.log ((ε : ℂ) - c j)
  suffices hS : Tendsto S atTop (𝓝 0) by
    have hHeq : H_laplace n (m + 1) =
        fun ε => (((-1 : ℂ) ^ (m + 1)) * ((2 * I : ℂ)⁻¹ ^ n) * ((Nat.factorial m : ℂ)⁻¹)) * S ε := by
      ext ε; rfl
    rw [hHeq]
    simpa using hS.const_mul (((-1 : ℂ) ^ (m + 1)) * ((2 * I : ℂ)⁻¹ ^ n) * ((Nat.factorial m : ℂ)⁻¹))
  -- For ε ≥ 2 * (n : ℝ) + 1, bound ‖S ε‖ ≤ C * ε⁻¹
  let C1 : ℝ := ∑ j ∈ Finset.range (n + 1),
    (Nat.choose n j : ℝ) * (2 ^ m * (2 * (n : ℝ) ^ (m + 1)))
  let C2 : ℝ := ∑ a ∈ Finset.range (m + 1), ∑ s ∈ Finset.range m,
    if m < a + (s + 1) then
      ∑ j ∈ Finset.range (n + 1),
        (Nat.choose n j : ℝ) * (Nat.choose m a : ℝ) * ((n : ℝ) ^ (a + (s + 1)) / ((s + 1 : ℕ) : ℝ))
    else 0
  have hbound : ∀ ε : ℝ, 2 * (n : ℝ) + 1 ≤ ε → ‖S ε‖ ≤ (C1 + C2) * ε⁻¹ := by
    intro ε hε_ge
    have hε : 0 < ε := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hε1 : 1 ≤ ε := by linarith
    have hε_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    have hw_le : ∀ j ∈ Finset.range (n + 1), ‖c j / (ε : ℂ)‖ ≤ 1 / 2 := by
      intro j hj
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
      rw [div_le_iff₀ hε]
      have := hc_norm j hj
      linarith
    -- Rewrite each log(ε - c j) = Real.log ε + log(1 - c j / ε)
    have hlog_split : ∀ j ∈ Finset.range (n + 1),
        Complex.log ((ε : ℂ) - c j) = (Real.log ε : ℂ) + Complex.log (1 - c j / (ε : ℂ)) := by
      intro j hj
      have hfac : (ε : ℂ) - c j = (ε : ℂ) * (1 - c j / (ε : ℂ)) := by field_simp [hε_ne]
      have hne1 : 1 - c j / (ε : ℂ) ≠ 0 := by
        intro h0
        have : c j / (ε : ℂ) = 1 := sub_eq_zero.mp h0 |>.symm
        have h1 : ‖c j / (ε : ℂ)‖ = 1 := by rw [this, norm_one]
        linarith [hw_le j hj]
      rw [hfac, Complex.log_ofReal_mul hε hne1]
    -- Vanishing of the log ε term
    have hlog_vanish : ∑ j ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) * ((ε : ℂ) - c j) ^ m * (Real.log ε : ℂ) = 0 := by
      rw [← Finset.sum_mul]
      have h0 : ∑ j ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) * ((ε : ℂ) - c j) ^ m = 0 := by
        have heq : ∀ j : ℕ, ((ε : ℂ) - c j) ^ m = (((ε : ℂ) - I * (n : ℂ)) + (2 * I) * (j : ℂ)) ^ m := by
          intro j; dsimp [c]; ring_nf
        simp_rw [heq]
        exact alt_binom_sum_linear_pow_zero (by omega) _ _
      rw [h0, zero_mul]
    -- Define remainder rem j := log(1 - w_j) + ∑_{s<m} w_j^(s+1)/(s+1)
    let rem : ℕ → ℂ := fun j =>
      Complex.log (1 - c j / (ε : ℂ)) +
        ∑ s ∈ Finset.range m, (c j / (ε : ℂ)) ^ (s + 1) / ((s + 1 : ℕ) : ℂ)
    let poly : ℕ → ℂ := fun j =>
      ∑ s ∈ Finset.range m, (c j / (ε : ℂ)) ^ (s + 1) / ((s + 1 : ℕ) : ℂ)
    have hS_split : S ε =
        (∑ j ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) * ((ε : ℂ) - c j) ^ m * rem j) -
        (∑ j ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) * ((ε : ℂ) - c j) ^ m * poly j) := by
      dsimp [S]
      have hstep : ∑ j ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) * ((ε : ℂ) - c j) ^ m * Complex.log ((ε : ℂ) - c j) =
          (∑ j ∈ Finset.range (n + 1),
            ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) * ((ε : ℂ) - c j) ^ m * (Real.log ε : ℂ)) +
          (∑ j ∈ Finset.range (n + 1),
            ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) * ((ε : ℂ) - c j) ^ m *
              Complex.log (1 - c j / (ε : ℂ))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j hj => by rw [hlog_split j hj, mul_add])
      rw [hstep, hlog_vanish, zero_add, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => by dsimp [rem, poly]; ring)
    -- Bound part 1 (remainder)
    have hpart1 : ‖∑ j ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) * ((ε : ℂ) - c j) ^ m * rem j‖ ≤ C1 * ε⁻¹ := by
      refine le_trans (norm_sum_le _ _) ?_
      dsimp [C1]; rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun j hj => ?_)
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_natCast, norm_pow]
      have hbase : ‖(ε : ℂ) - c j‖ ≤ 2 * ε := by
        calc ‖(ε : ℂ) - c j‖ ≤ ‖(ε : ℂ)‖ + ‖c j‖ := norm_sub_le _ _
          _ ≤ ε + (n : ℝ) := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
              linarith [hc_norm j hj]
          _ ≤ 2 * ε := by linarith
      have hrem : ‖rem j‖ ≤ 2 * ((n : ℝ) / ε) ^ (m + 1) := by
        refine le_trans (complex_log_one_sub_taylor_bound m (hw_le j hj)) ?_
        gcongr
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
        exact div_le_div_of_nonneg_right (hc_norm j hj) hε.le
      calc (Nat.choose n j : ℝ) * ‖(ε : ℂ) - c j‖ ^ m * ‖rem j‖
          ≤ (Nat.choose n j : ℝ) * (2 * ε) ^ m * (2 * ((n : ℝ) / ε) ^ (m + 1)) := by
            gcongr
        _ = (Nat.choose n j : ℝ) * (2 ^ m * (2 * (n : ℝ) ^ (m + 1))) * ε⁻¹ := by
            rw [mul_pow, div_pow, pow_succ]
            field_simp [hε.ne']; ring
    -- Bound part 2 (polynomial expansion, degree ≤ m terms vanish!)
    have hpart2 : ‖∑ j ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) * ((ε : ℂ) - c j) ^ m * poly j‖ ≤ C2 * ε⁻¹ := by
      have hexp : ∑ j ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) * ((ε : ℂ) - c j) ^ m * poly j =
          ∑ a ∈ Finset.range (m + 1), ∑ s ∈ Finset.range m,
            ((-1 : ℂ) ^ a * (Nat.choose m a : ℂ) * (ε : ℂ) ^ (m - a) /
              ((ε : ℂ) ^ (s + 1) * ((s + 1 : ℕ) : ℂ))) *
            (∑ j ∈ Finset.range (n + 1),
              ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) * (c j) ^ (a + (s + 1))) := by
        have hinner : ∀ j : ℕ,
            ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) * ((ε : ℂ) - c j) ^ m * poly j =
            ∑ a ∈ Finset.range (m + 1), ∑ s ∈ Finset.range m,
              ((-1 : ℂ) ^ a * (Nat.choose m a : ℂ) * (ε : ℂ) ^ (m - a) /
                ((ε : ℂ) ^ (s + 1) * ((s + 1 : ℕ) : ℂ))) *
              (((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) * (c j) ^ (a + (s + 1))) := by
          intro j
          have hbin : ((ε : ℂ) - c j) ^ m =
              ∑ a ∈ Finset.range (m + 1),
                (-1 : ℂ) ^ a * (c j) ^ a * (ε : ℂ) ^ (m - a) * (Nat.choose m a : ℂ) := by
            rw [show (ε : ℂ) - c j = (-c j) + (ε : ℂ) by ring, add_pow]
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [show -c j = (-1 : ℂ) * c j by ring, mul_pow]
          calc ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) * ((ε : ℂ) - c j) ^ m * poly j
              = (((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) *
                  ∑ a ∈ Finset.range (m + 1),
                    (-1 : ℂ) ^ a * (c j) ^ a * (ε : ℂ) ^ (m - a) * (Nat.choose m a : ℂ)) * poly j := by
                  rw [hbin]
            _ = (∑ a ∈ Finset.range (m + 1),
                  ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) *
                    ((-1 : ℂ) ^ a * (c j) ^ a * (ε : ℂ) ^ (m - a) * (Nat.choose m a : ℂ))) * poly j := by
                  congr 1; exact Finset.mul_sum _ _ _
            _ = ∑ a ∈ Finset.range (m + 1),
                  (((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) *
                    ((-1 : ℂ) ^ a * (c j) ^ a * (ε : ℂ) ^ (m - a) * (Nat.choose m a : ℂ))) * poly j := by
                  rw [Finset.sum_mul]
            _ = _ := by
                  refine Finset.sum_congr rfl (fun a _ => ?_)
                  dsimp [poly]; rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun s _ => ?_)
                  rw [div_pow, pow_add]; ring
        simp_rw [hinner]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [Finset.mul_sum]
      rw [hexp]
      have hvanish : ∀ a ∈ Finset.range (m + 1), ∀ s ∈ Finset.range m,
          ¬ m < a + (s + 1) →
          ∑ j ∈ Finset.range (n + 1),
            ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) * (c j) ^ (a + (s + 1)) = 0 := by
        intro a _ s _ hle
        have hlt : a + (s + 1) < n := by omega
        have heq : ∀ j : ℕ, (c j) ^ (a + (s + 1)) = ((I * (n : ℂ)) + (-2 * I) * (j : ℂ)) ^ (a + (s + 1)) := by
          intro j; dsimp [c]; ring_nf
        simp_rw [heq]
        exact alt_binom_sum_linear_pow_zero hlt _ _
      refine le_trans (norm_sum_le _ _) ?_
      dsimp [C2]; rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun a ha => ?_)
      refine le_trans (norm_sum_le _ _) ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun s hs => ?_)
      by_cases hgt : m < a + (s + 1)
      · simp only [hgt, ↓reduceIte]
        rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
          one_mul, Complex.norm_natCast, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hε, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε,
          Complex.norm_natCast]
        have hinner_le : ‖∑ j ∈ Finset.range (n + 1),
            ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) * (c j) ^ (a + (s + 1))‖ ≤
            ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * (n : ℝ) ^ (a + (s + 1)) := by
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun j hj => ?_))
          rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
            Complex.norm_natCast, norm_pow]
          gcongr; exact hc_norm j hj
        have hpow_le : ε ^ (m - a) / ε ^ (s + 1) ≤ ε⁻¹ := by
          have ha_le : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          have hgap : m - a + 1 ≤ s + 1 := by omega
          have hεpow : ε ^ (m - a + 1) ≤ ε ^ (s + 1) := pow_le_pow_right₀ hε1 hgap
          rw [div_le_iff₀ (by positivity)]
          calc ε ^ (m - a) = ε⁻¹ * ε ^ (m - a + 1) := by
                rw [pow_succ]; field_simp [hε.ne']
            _ ≤ ε⁻¹ * ε ^ (s + 1) := by gcongr
        calc (Nat.choose m a : ℝ) * ε ^ (m - a) / (ε ^ (s + 1) * ((s + 1 : ℕ) : ℝ)) *
              ‖∑ j ∈ Finset.range (n + 1),
                ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) * (c j) ^ (a + (s + 1))‖
            ≤ ((Nat.choose m a : ℝ) / ((s + 1 : ℕ) : ℝ)) * (ε ^ (m - a) / ε ^ (s + 1)) *
              (∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * (n : ℝ) ^ (a + (s + 1))) := by
              rw [show (Nat.choose m a : ℝ) * ε ^ (m - a) / (ε ^ (s + 1) * ((s + 1 : ℕ) : ℝ)) =
                ((Nat.choose m a : ℝ) / ((s + 1 : ℕ) : ℝ)) * (ε ^ (m - a) / ε ^ (s + 1)) by ring]
              gcongr
          _ ≤ ((Nat.choose m a : ℝ) / ((s + 1 : ℕ) : ℝ)) * ε⁻¹ *
              (∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * (n : ℝ) ^ (a + (s + 1))) := by
              gcongr
          _ = (∑ j ∈ Finset.range (n + 1),
                (Nat.choose n j : ℝ) * (Nat.choose m a : ℝ) * ((n : ℝ) ^ (a + (s + 1)) / ((s + 1 : ℕ) : ℝ))) * ε⁻¹ := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun _ _ => by ring)
      · simp only [hgt, ↓reduceIte, zero_mul]
        rw [hvanish a ha s hs hgt, mul_zero, norm_zero]
    rw [hS_split]
    calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ C1 * ε⁻¹ + C2 * ε⁻¹ := add_le_add hpart1 hpart2
      _ = (C1 + C2) * ε⁻¹ := by ring
  refine squeeze_zero_norm' ?_ (by simpa using tendsto_inv_atTop_zero.const_mul (C1 + C2))
  filter_upwards [eventually_ge_atTop (2 * (n : ℝ) + 1)] with ε hε
  exact hbound ε hε

/-- **Laplace-Damping Exact Identity:** `G_laplace n r ε = H_laplace n r ε` for all `r ≤ n` and `ε > 0`. -/
private lemma G_laplace_eq_H_laplace (n r : ℕ) (hrn : r ≤ n) {ε : ℝ} (hε : 0 < ε) :
    G_laplace n r ε = H_laplace n r ε := by
  induction r generalizing ε with
  | zero => exact G_laplace_zero_eq n hε
  | succ r' ih =>
    let D : ℝ → ℂ := fun e => G_laplace n (r' + 1) e - H_laplace n (r' + 1) e
    have hD_deriv : ∀ e ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt D 0 (Set.Ioi (0 : ℝ)) e := by
      intro e he
      have hG := hasDerivAt_G_laplace n (r' + 1) (Nat.succ_pos r') hrn he
      have hH := hasDerivAt_H_laplace n (r' + 1) (Nat.succ_pos r') hrn he
      have hsub := hG.sub hH
      simp only [Nat.add_sub_cancel] at hsub
      have h0 : -G_laplace n r' e - -H_laplace n r' e = 0 := by
        rw [ih (by omega) he]; ring
      rw [h0] at hsub
      exact hsub.hasDerivWithinAt
    have hD_const : ∀ e : ℝ, 0 < e → D e = D ε := by
      intro e he
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := (0 : ℝ))
        hD_deriv (fun _ _ => by simp) (convex_Ioi (0 : ℝ)) hε he
      rw [zero_mul] at hmvt
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hmvt)
    have hD_tendsto : Tendsto D atTop (𝓝 0) := by
      have h1 := tendsto_G_laplace_atTop n (r' + 1) hrn
      have h2 := tendsto_H_laplace_atTop n (r' + 1) (Nat.succ_pos r') hrn
      simpa using h1.sub h2
    have hD_const_tendsto : Tendsto D atTop (𝓝 (D ε)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with e he
      exact (hD_const e he).symm
    have hD0 : D ε = 0 := tendsto_nhds_unique hD_const_tendsto hD_tendsto
    exact sub_eq_zero.mp hD0

/-- **Main Exact Fourier-Laplace Identity (Theorem 2 Core):**
For all `n ≥ 2` and `m` with `2m + 2 ≤ n` (so `p = n - 2m ≥ 2`, `k = p - 1 ≥ 1`):
`∫_0^∞ (sin^n ξ / ξ^{n - 2m}) dξ = (-1)^m (π / (2^n (n - 1 - 2m)!)) M(n, n - 1 - 2m)`. -/
theorem sinPowDiv_integral_eq (n m : ℕ) (hm : 2 * m + 2 ≤ n) :
    ∫ ξ in Set.Ioi (0 : ℝ), (Real.sin ξ) ^ n / ξ ^ (n - 2 * m) =
      (-1 : ℝ) ^ m * (Real.pi / ((2 : ℝ) ^ n * (Nat.factorial (n - 1 - 2 * m) : ℝ))) *
        altBinomMoment n (n - 1 - 2 * m) := by
  let p : ℕ := n - 2 * m
  let k : ℕ := n - 1 - 2 * m
  have hp_eq : p = k + 1 := by dsimp [p, k]; omega
  have hp2 : 2 ≤ p := by dsimp [p]; omega
  have hpn : p ≤ n := by dsimp [p]; omega
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  -- Limit 1: G_laplace n p ε → ↑(∫_0^∞ sin^n ξ / ξ^p dξ) as ε → 0⁺
  have hG_lim : Tendsto (G_laplace n p) (𝓝[>] 0)
      (𝓝 (((∫ ξ in Set.Ioi (0 : ℝ), (Real.sin ξ) ^ n / ξ ^ p : ℝ) : ℂ))) := by
    have hrhs : (((∫ ξ in Set.Ioi (0 : ℝ), (Real.sin ξ) ^ n / ξ ^ p : ℝ) : ℂ)) =
        ∫ ξ in Set.Ioi (0 : ℝ), (((Real.sin ξ) ^ n / ξ ^ p : ℝ) : ℂ) :=
      (Complex.ofRealCLM.integral_comp_comm ?_).symm
    · rw [hrhs]
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence sinDivDom ?_ ?_
        integrableOn_sinDivDom ?_
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        exact (integrableOn_G_integrand n p hpn hε).1
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with ξ hξ
        rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
        have hre : (-(ε : ℂ) * (ξ : ℂ)).re = -ε * ξ := by simp
        rw [hre]
        have hexp1 : Real.exp (-ε * ξ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) < ξ from hξ])
        calc Real.exp (-ε * ξ) * |(Real.sin ξ) ^ n / ξ ^ p|
            ≤ 1 * sinDivDom ξ := mul_le_mul hexp1 (abs_sin_pow_div_pow_le_dom hp2 hpn hξ)
              (abs_nonneg _) zero_le_one
          _ = sinDivDom ξ := one_mul _
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with ξ _
        have h1 : Tendsto (fun ε : ℝ => Complex.exp (-(ε : ℂ) * (ξ : ℂ))) (𝓝[>] 0) (𝓝 1) := by
          have hc : Continuous (fun ε : ℝ => Complex.exp (-(ε : ℂ) * (ξ : ℂ))) := by fun_prop
          have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
          simpa using ht
        simpa using h1.mul_const (((Real.sin ξ) ^ n / ξ ^ p : ℝ) : ℂ)
    · refine integrableOn_sinDivDom.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        exact ContinuousOn.div (Real.continuous_sin.pow n).continuousOn (continuous_id.pow p).continuousOn
          (fun x hx => pow_ne_zero p (ne_of_gt hx))
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with ξ hξ
        rw [Real.norm_eq_abs]
        exact abs_sin_pow_div_pow_le_dom hp2 hpn hξ
  -- Limit 2: H_laplace n p ε → exact complex expression as ε → 0⁺
  let L_term : ℕ → ℂ := fun j =>
    if 2 * j = n then 0
    else if 2 * j < n then
      ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) * (-I * ((n - 2 * j : ℕ) : ℂ)) ^ k *
        ((Real.log ((n - 2 * j : ℕ) : ℝ) : ℂ) - ((Real.pi / 2 : ℝ) : ℂ) * I)
    else
      ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) * (I * ((2 * j - n : ℕ) : ℂ)) ^ k *
        ((Real.log ((2 * j - n : ℕ) : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I)
  have hterm_lim : ∀ j ∈ Finset.range (n + 1),
      Tendsto (fun ε : ℝ =>
        ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) *
          ((ε : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ))) ^ k *
            Complex.log ((ε : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ))))
        (𝓝[>] 0) (𝓝 (L_term j)) := by
    intro j _
    dsimp [L_term]
    by_cases heq : 2 * j = n
    · simp only [heq, ↓reduceIte]
      have h0 : (n : ℂ) - 2 * (j : ℂ) = 0 := by
        have : (n : ℝ) = 2 * (j : ℝ) := by exact_mod_cast heq.symm
        exact_mod_cast sub_eq_zero.mpr this
      simp only [h0, mul_zero, sub_zero]
      -- ε^k * log ε → 0 as ε → 0⁺ since k ≥ 1
      have hreal : Tendsto (fun ε : ℝ => ε ^ k * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
        have h1 := tendsto_log_mul_rpow_nhdsGT_zero (r := (k : ℝ)) (by exact_mod_cast hk1)
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        rw [Real.rpow_natCast, mul_comm]
      have hcx : Tendsto (fun ε : ℝ => ((ε : ℂ) ^ k * Complex.log (ε : ℂ))) (𝓝[>] 0) (𝓝 0) := by
        have hof := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
        rw [Complex.ofReal_zero] at hof
        refine hof.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        simp only [Function.comp_apply, Complex.ofReal_mul, Complex.ofReal_pow,
          Complex.ofReal_log hε.le]
      simpa [mul_assoc] using hcx.const_mul (((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ))
    · simp only [heq, ↓reduceIte]
      by_cases hlt : 2 * j < n
      · simp only [hlt, ↓reduceIte]
        let c : ℝ := ((n - 2 * j : ℕ) : ℝ)
        have hcpos : 0 < c := by dsimp [c]; exact_mod_cast (by omega : 0 < n - 2 * j)
        have hlim_arg : Tendsto (fun ε : ℝ => (ε : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ)))
            (𝓝[>] 0) (𝓝 (-I * (c : ℂ))) := by
          have hc_eq : -I * (c : ℂ) = (0 : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ)) := by
            dsimp [c]; rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [hc_eq]
          have hc_cont : Continuous (fun ε : ℝ => (ε : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ))) := by fun_prop
          have ht := (hc_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
          simpa using ht
        have hslit : -I * (c : ℂ) ∈ Complex.slitPlane := by
          apply Or.inr
          have : (-I * (c : ℂ)).im = -c := by
            simp [Complex.mul_im, Complex.I_re, Complex.I_im]
          linarith
        have hlog_val : Complex.log (-I * (c : ℂ)) =
            (Real.log c : ℂ) - ((Real.pi / 2 : ℝ) : ℂ) * I := by
          rw [mul_comm, Complex.log_ofReal_mul hcpos (neg_ne_zero.mpr Complex.I_ne_zero),
            Complex.log_neg_I]
          push_cast; ring
        have hlog_lim : Tendsto (fun ε : ℝ => Complex.log ((ε : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ))))
            (𝓝[>] 0) (𝓝 ((Real.log c : ℂ) - ((Real.pi / 2 : ℝ) : ℂ) * I)) := by
          rw [← hlog_val]
          exact (Complex.hasDerivAt_log hslit).continuousAt.tendsto.comp hlim_arg
        have hpow_lim := hlim_arg.pow k
        have hprod := (hpow_lim.mul hlog_lim).const_mul (((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ))
        dsimp [c] at hprod
        simpa only [mul_assoc] using hprod
      · simp only [hlt, ↓reduceIte]
        have hgt : n < 2 * j := by omega
        let c : ℝ := ((2 * j - n : ℕ) : ℝ)
        have hcpos : 0 < c := by dsimp [c]; exact_mod_cast (by omega : 0 < 2 * j - n)
        have hlim_arg : Tendsto (fun ε : ℝ => (ε : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ)))
            (𝓝[>] 0) (𝓝 (I * (c : ℂ))) := by
          have hc_eq : I * (c : ℂ) = (0 : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ)) := by
            dsimp [c]; rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [hc_eq]
          have hc_cont : Continuous (fun ε : ℝ => (ε : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ))) := by fun_prop
          have ht := (hc_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
          simpa using ht
        have hslit : I * (c : ℂ) ∈ Complex.slitPlane := by
          apply Or.inr
          have : (I * (c : ℂ)).im = c := by
            simp [Complex.mul_im, Complex.I_re, Complex.I_im]
          linarith
        have hlog_val : Complex.log (I * (c : ℂ)) =
            (Real.log c : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I := by
          rw [mul_comm, Complex.log_ofReal_mul hcpos Complex.I_ne_zero, Complex.log_I]
          push_cast; ring
        have hlog_lim : Tendsto (fun ε : ℝ => Complex.log ((ε : ℂ) - I * ((n : ℂ) - 2 * (j : ℂ))))
            (𝓝[>] 0) (𝓝 ((Real.log c : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I)) := by
          rw [← hlog_val]
          exact (Complex.hasDerivAt_log hslit).continuousAt.tendsto.comp hlim_arg
        have hpow_lim := hlim_arg.pow k
        have hprod := (hpow_lim.mul hlog_lim).const_mul (((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ))
        dsimp [c] at hprod
        simpa only [mul_assoc] using hprod
  have hH_lim : Tendsto (H_laplace n p) (𝓝[>] 0)
      (𝓝 ((((-1 : ℂ) ^ (k + 1)) * ((2 * I : ℂ)⁻¹ ^ n) * ((Nat.factorial k : ℂ)⁻¹)) *
        ∑ j ∈ Finset.range (n + 1), L_term j)) := by
    rw [hp_eq]
    unfold H_laplace
    exact (tendsto_finset_sum_aux (fun j hj => hterm_lim j hj)).const_mul _
  -- Pair j with n - j in ∑_{j=0}^n L_term j
  have hpair_sum : ∑ j ∈ Finset.range (n + 1), L_term j =
      (-I) ^ k * (-(Real.pi : ℂ) * I) * (altBinomMoment n k : ℂ) := by
    let M : ℕ := (n - 1) / 2 + 1
    have hsplit : ∑ j ∈ Finset.range (n + 1), L_term j =
        ∑ j ∈ Finset.range M, (L_term j + L_term (n - j)) := by
      have hdisj : Disjoint (Finset.range M) ((Finset.range M).image (fun j => n - j)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_range, Finset.mem_image] at hx1 hx2
        rcases hx2 with ⟨j, hj, rfl⟩
        dsimp [M] at hx1 hj; omega
      have hinj : Set.InjOn (fun j : ℕ => n - j) (Finset.range M : Set ℕ) := by
        intro a ha b hb hab
        dsimp only at hab
        simp only [Finset.coe_range, Set.mem_Iio] at ha hb
        dsimp [M] at ha hb; omega
      have hsub : Finset.range M ∪ (Finset.range M).image (fun j => n - j) ⊆ Finset.range (n + 1) := by
        intro x hx
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image] at hx ⊢
        rcases hx with hx | ⟨j, hj, rfl⟩
        · dsimp [M] at hx; omega
        · omega
      have hzero_rem : ∀ x ∈ Finset.range (n + 1),
          x ∉ Finset.range M ∪ (Finset.range M).image (fun j => n - j) → L_term x = 0 := by
        intro x hx hnot
        simp only [Finset.mem_range] at hx
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image, not_or, not_exists,
          not_and] at hnot
        have hx2 : 2 * x = n := by
          by_contra hne
          by_cases hlt : 2 * x < n
          · exact hnot.1 (by dsimp [M]; omega)
          · exact hnot.2 (n - x) (by dsimp [M]; omega) (by omega)
        simp [L_term, hx2]
      rw [← Finset.sum_subset hsub hzero_rem, Finset.sum_union hdisj,
        Finset.sum_image (fun a ha b hb hab => hinj ha hb hab), ← Finset.sum_add_distrib]
    rw [hsplit]
    unfold altBinomMoment
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjlt : 2 * j < n := by
      have := Finset.mem_range.mp hj; omega
    have hjle : j ≤ n := by omega
    have hL1 : L_term j =
        ((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) * (-I * ((n - 2 * j : ℕ) : ℂ)) ^ k *
          ((Real.log ((n - 2 * j : ℕ) : ℝ) : ℂ) - ((Real.pi / 2 : ℝ) : ℂ) * I) := by
      dsimp [L_term]
      rw [if_neg (by omega), if_pos hjlt]
    have hL2 : L_term (n - j) =
        ((-1 : ℂ) ^ (n - j)) * (Nat.choose n j : ℂ) * (I * ((n - 2 * j : ℕ) : ℂ)) ^ k *
          ((Real.log ((n - 2 * j : ℕ) : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I) := by
      dsimp [L_term]
      rw [if_neg (by omega), if_neg (by omega), Nat.choose_symm hjle,
        show 2 * (n - j) - n = n - 2 * j by omega]
    rw [hL1, hL2]
    -- Use (-1)^(n - j) * I^k = - ((-1)^j * (-I)^k) because n + k = 2n - 2m - 1 is ODD!
    have hodd : ((-1 : ℂ) ^ (n - j)) * (I ^ k) = -(((-1 : ℂ) ^ j) * ((-I) ^ k)) := by
      have hpow_neg : (-I : ℂ) ^ k = (-1 : ℂ) ^ k * I ^ k := by
        rw [show (-I : ℂ) = (-1 : ℂ) * I by ring, mul_pow]
      rw [hpow_neg]
      have hsign : (-1 : ℂ) ^ (n - j) = -((-1 : ℂ) ^ j * (-1 : ℂ) ^ k) := by
        have h1 : (-1 : ℂ) ^ (n - j) * (-1 : ℂ) ^ j = (-1 : ℂ) ^ n := by
          rw [← pow_add, Nat.sub_add_cancel hjle]
        have h2 : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        have h3 : (-1 : ℂ) ^ n = -((-1 : ℂ) ^ k) := by
          have hn_eq : n = k + 2 * m + 1 := by dsimp [k]; omega
          rw [hn_eq, pow_succ, pow_add, pow_mul]
          norm_num
        calc (-1 : ℂ) ^ (n - j)
            = (-1 : ℂ) ^ (n - j) * ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) := by rw [h2, mul_one]
          _ = ((-1 : ℂ) ^ (n - j) * (-1 : ℂ) ^ j) * (-1 : ℂ) ^ j := by ring
          _ = (-1 : ℂ) ^ n * (-1 : ℂ) ^ j := by rw [h1]
          _ = -((-1 : ℂ) ^ j * (-1 : ℂ) ^ k) := by rw [h3]; ring
      rw [hsign]; ring
    rw [mul_pow (-I), mul_pow I]
    have hterm2 : ((-1 : ℂ) ^ (n - j)) * (Nat.choose n j : ℂ) *
        (I ^ k * ((n - 2 * j : ℕ) : ℂ) ^ k) =
        -(((-1 : ℂ) ^ j) * (Nat.choose n j : ℂ) *
          ((-I) ^ k * ((n - 2 * j : ℕ) : ℂ) ^ k)) := by
      calc ((-1 : ℂ) ^ (n - j)) * (Nat.choose n j : ℂ) * (I ^ k * ((n - 2 * j : ℕ) : ℂ) ^ k)
          = (((-1 : ℂ) ^ (n - j)) * I ^ k) * ((Nat.choose n j : ℂ) * ((n - 2 * j : ℕ) : ℂ) ^ k) := by ring
        _ = (-(((-1 : ℂ) ^ j) * ((-I) ^ k))) * ((Nat.choose n j : ℂ) * ((n - 2 * j : ℕ) : ℂ) ^ k) := by
            rw [hodd]
        _ = _ := by ring
    rw [hterm2]
    push_cast; ring
  -- Equate limits of G_laplace and H_laplace as ε → 0⁺
  have heq_on : G_laplace n p =ᶠ[𝓝[>] 0] H_laplace n p := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact G_laplace_eq_H_laplace n p hpn hε
  have hlim_eq : (((∫ ξ in Set.Ioi (0 : ℝ), (Real.sin ξ) ^ n / ξ ^ p : ℝ) : ℂ)) =
      (((-1 : ℂ) ^ (k + 1)) * ((2 * I : ℂ)⁻¹ ^ n) * ((Nat.factorial k : ℂ)⁻¹)) *
        ((-I) ^ k * (-(Real.pi : ℂ) * I) * (altBinomMoment n k : ℂ)) := by
    rw [← hpair_sum]
    exact tendsto_nhds_unique (hG_lim.congr' heq_on) hH_lim
  -- Simplify complex prefactor to real value (-1)^m * π / (2^n * k!)
  have hpref : ((-1 : ℂ) ^ (k + 1)) * ((2 * I : ℂ)⁻¹ ^ n) * ((Nat.factorial k : ℂ)⁻¹) *
      ((-I) ^ k * (-(Real.pi : ℂ) * I)) =
      (((-1 : ℝ) ^ m * (Real.pi / ((2 : ℝ) ^ n * (Nat.factorial k : ℝ))) : ℝ) : ℂ) := by
    have hpow_negI : (-I : ℂ) ^ k = (-1 : ℂ) ^ k * I ^ k := by
      rw [show (-I : ℂ) = (-1 : ℂ) * I by ring, mul_pow]
    have h2I : ((2 * I : ℂ)⁻¹ ^ n) = ((2 : ℂ) ^ n)⁻¹ * (I ^ n)⁻¹ := by
      rw [mul_inv, mul_pow, inv_pow, inv_pow]
    have hIn : I ^ n = I ^ (k + 1) * (-1 : ℂ) ^ m := by
      have hn : n = (k + 1) + 2 * m := by dsimp [k]; omega
      rw [hn, pow_add, pow_mul, Complex.I_sq]
    have hI_ne : I ^ (k + 1) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    have hneg1_inv : ((-1 : ℂ) ^ m)⁻¹ = (-1 : ℂ) ^ m :=
      inv_eq_of_mul_eq_one_right (by rw [← pow_add, ← two_mul, pow_mul]; norm_num)
    rw [hpow_negI, h2I, hIn, mul_inv, hneg1_inv]
    have hsign_k : (-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ k * (-1 : ℂ) = 1 := by
      calc (-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ k * (-1 : ℂ)
          = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * ((-1 : ℂ) * (-1 : ℂ)) := by rw [pow_succ]; ring
        _ = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (-1 : ℂ) ^ (k + 1) * (((2 : ℂ) ^ n)⁻¹ * ((I ^ (k + 1))⁻¹ * (-1 : ℂ) ^ m)) *
          ((Nat.factorial k : ℂ)⁻¹) * ((-1 : ℂ) ^ k * I ^ k * (-(Real.pi : ℂ) * I))
        = ((-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ k * (-1 : ℂ)) *
          ((I ^ (k + 1))⁻¹ * (I ^ k * I)) *
          ((-1 : ℂ) ^ m * ((Real.pi : ℂ) * ((2 : ℂ) ^ n)⁻¹ * ((Nat.factorial k : ℂ)⁻¹))) := by ring
      _ = 1 * 1 * ((-1 : ℂ) ^ m * ((Real.pi : ℂ) * ((2 : ℂ) ^ n)⁻¹ * ((Nat.factorial k : ℂ)⁻¹))) := by
          rw [hsign_k, ← pow_succ, inv_mul_cancel₀ hI_ne]
      _ = (((-1 : ℝ) ^ m * (Real.pi / ((2 : ℝ) ^ n * (Nat.factorial k : ℝ))) : ℝ) : ℂ) := by
          push_cast; rw [div_eq_mul_inv, mul_inv]; ring
  have hcx_eq : (((∫ ξ in Set.Ioi (0 : ℝ), (Real.sin ξ) ^ n / ξ ^ p : ℝ) : ℂ)) =
      ((((-1 : ℝ) ^ m * (Real.pi / ((2 : ℝ) ^ n * (Nat.factorial k : ℝ))) *
        altBinomMoment n k : ℝ) : ℂ)) := by
    rw [hlim_eq, ← mul_assoc, hpref]; push_cast; rfl
  exact Complex.ofReal_injective hcx_eq

/-- Strict positivity `0 < ∫_0^∞ (sin^n ξ / ξ^p) dξ` for all `2 ≤ p ≤ n` (both parities of `n`). -/
theorem sinPowDiv_integral_pos (n p : ℕ) (hp2 : 2 ≤ p) (hpn : p ≤ n) :
    0 < ∫ ξ in Set.Ioi (0 : ℝ), (Real.sin ξ) ^ n / ξ ^ p := by
  let f : ℝ → ℝ := fun ξ => (Real.sin ξ) ^ n / ξ ^ p
  have hf_int : MeasureTheory.IntegrableOn f (Set.Ioi (0 : ℝ)) := by
    refine integrableOn_sinDivDom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact ContinuousOn.div (Real.continuous_sin.pow n).continuousOn (continuous_id.pow p).continuousOn
        (fun x hx => pow_ne_zero p (ne_of_gt hx))
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with ξ hξ
      rw [Real.norm_eq_abs]; exact abs_sin_pow_div_pow_le_dom hp2 hpn hξ
  -- Pair consecutive π-blocks [2rπ, (2r+1)π] ∪ [(2r+1)π, (2r+2)π]: each pair integral > 0!
  have hblock_pos : ∀ r : ℕ,
      0 < ∫ ξ in Set.Ioc (((2 * r : ℕ) : ℝ) * Real.pi) (((2 * r + 2 : ℕ) : ℝ) * Real.pi), f ξ := by
    intro r
    let a : ℝ := ((2 * r : ℕ) : ℝ) * Real.pi
    let b : ℝ := ((2 * r + 1 : ℕ) : ℝ) * Real.pi
    let c : ℝ := ((2 * r + 2 : ℕ) : ℝ) * Real.pi
    have hab : a ≤ b := by dsimp [a, b]; push_cast; nlinarith [Real.pi_pos]
    have hbc : b ≤ c := by dsimp [b, c]; push_cast; nlinarith [Real.pi_pos]
    have ha0 : 0 ≤ a := by positivity
    have hsub1 : Set.Ioc a b ⊆ Set.Ioi (0 : ℝ) := fun x hx => lt_of_le_of_lt ha0 hx.1
    have hsub2 : Set.Ioc b c ⊆ Set.Ioi (0 : ℝ) := fun x hx => lt_of_le_of_lt (le_trans ha0 hab) hx.1
    have hsplit : ∫ ξ in Set.Ioc a c, f ξ =
        (∫ ξ in Set.Ioc a b, f ξ) + (∫ ξ in Set.Ioc b c, f ξ) := by
      rw [← intervalIntegral.integral_of_le (le_trans hab hbc),
        ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hbc,
        intervalIntegral.integral_add_adjacent_intervals]
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hf_int.mono_set hsub1)
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hbc).mpr (hf_int.mono_set hsub2)
    -- Shift both intervals to (0, π]
    have hI1 : ∫ ξ in Set.Ioc a b, f ξ = ∫ u in Set.Ioc (0 : ℝ) Real.pi, f (u + a) := by
      rw [← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le Real.pi_pos.le,
        intervalIntegral.integral_comp_add_right f a]
      congr 1 <;> (dsimp [a, b]; push_cast; ring)
    have hI2 : ∫ ξ in Set.Ioc b c, f ξ = ∫ u in Set.Ioc (0 : ℝ) Real.pi, f (u + b) := by
      rw [← intervalIntegral.integral_of_le hbc, ← intervalIntegral.integral_of_le Real.pi_pos.le,
        intervalIntegral.integral_comp_add_right f b]
      congr 1 <;> (dsimp [b, c]; push_cast; ring)
    have hint1 : MeasureTheory.IntegrableOn (fun u => f (u + a)) (Set.Ioc (0 : ℝ) Real.pi) := by
      have hconst1 : MeasureTheory.IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc (0 : ℝ) Real.pi) :=
        MeasureTheory.integrableOn_const (by simp [Real.volume_Ioc])
      refine hconst1.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
        exact ContinuousOn.div
          ((Real.continuous_sin.comp (continuous_id.add continuous_const)).pow n).continuousOn
          ((continuous_id.add continuous_const).pow p).continuousOn
          (fun u hu => pow_ne_zero p (by linarith [hu.1, ha0]))
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
        rw [Real.norm_eq_abs]; exact abs_sin_pow_div_pow_le_one hpn (ξ := u + a) (by linarith [hu.1, ha0])
    have hint2 : MeasureTheory.IntegrableOn (fun u => f (u + b)) (Set.Ioc (0 : ℝ) Real.pi) := by
      have hconst1 : MeasureTheory.IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc (0 : ℝ) Real.pi) :=
        MeasureTheory.integrableOn_const (by simp [Real.volume_Ioc])
      refine hconst1.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
        exact ContinuousOn.div
          ((Real.continuous_sin.comp (continuous_id.add continuous_const)).pow n).continuousOn
          ((continuous_id.add continuous_const).pow p).continuousOn
          (fun u hu => pow_ne_zero p (by linarith [hu.1, ha0, hab]))
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
        rw [Real.norm_eq_abs]; exact abs_sin_pow_div_pow_le_one hpn (ξ := u + b) (by linarith [hu.1, ha0, hab])
    rw [hsplit, hI1, hI2, ← MeasureTheory.integral_add hint1 hint2]
    -- Pointwise positivity on (0, π)
    have hpos_on : ∀ u ∈ Set.Ioo (0 : ℝ) Real.pi, 0 < f (u + a) + f (u + b) := by
      intro u hu
      have hsin_pos : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2
      have hsin_a : Real.sin (u + a) = Real.sin u := by
        have ha_eq : a = (r : ℝ) * (2 * Real.pi) := by dsimp [a]; push_cast; ring
        rw [ha_eq]
        exact Real.sin_add_nat_mul_two_pi u r
      have hsin_b : Real.sin (u + b) = -Real.sin u := by
        have hb_eq : u + b = (u + a) + Real.pi := by dsimp [a, b]; push_cast; ring
        rw [hb_eq, Real.sin_add_pi, hsin_a]
      have hba_pos : a < b := by
        have hba : b - a = Real.pi := by dsimp [a, b]; push_cast; ring
        linarith [Real.pi_pos]
      have hua_pos : 0 < u + a := by linarith [hu.1, ha0]
      have hub_pos : 0 < u + b := by linarith [hu.1, ha0, hba_pos]
      have hden_lt : (u + a) ^ p < (u + b) ^ p :=
        pow_lt_pow_left₀ (by linarith) hua_pos.le (by omega)
      dsimp [f]
      rw [hsin_a, hsin_b]
      have hneg_pow : (-Real.sin u) ^ n = (-1 : ℝ) ^ n * (Real.sin u) ^ n := by
        rw [show -Real.sin u = (-1 : ℝ) * Real.sin u by ring, mul_pow]
      rw [hneg_pow]
      have hge_neg1 : (-1 : ℝ) ≤ (-1 : ℝ) ^ n := by
        rcases Nat.even_or_odd n with ⟨t, ht⟩ | ⟨t, ht⟩
        · rw [ht, ← two_mul, pow_mul]; norm_num
        · rw [ht, pow_succ, pow_mul]; norm_num
      have hpos_pow : 0 < (Real.sin u) ^ n := pow_pos hsin_pos n
      have hinv : ((u + b) ^ p)⁻¹ < ((u + a) ^ p)⁻¹ :=
        (inv_lt_inv₀ (pow_pos hub_pos p) (pow_pos hua_pos p)).mpr hden_lt
      have h1 : (Real.sin u) ^ n / (u + a) ^ p + (-1 : ℝ) ^ n * (Real.sin u) ^ n / (u + b) ^ p ≥
          (Real.sin u) ^ n * (((u + a) ^ p)⁻¹ - ((u + b) ^ p)⁻¹) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        have hle : (-1 : ℝ) * ((Real.sin u) ^ n * ((u + b) ^ p)⁻¹) ≤
            (-1 : ℝ) ^ n * ((Real.sin u) ^ n * ((u + b) ^ p)⁻¹) :=
          mul_le_mul_of_nonneg_right hge_neg1 (mul_nonneg hpos_pow.le (inv_nonneg.mpr (pow_nonneg hub_pos.le p)))
        linarith
      have hstrict : 0 < (Real.sin u) ^ n * (((u + a) ^ p)⁻¹ - ((u + b) ^ p)⁻¹) :=
        mul_pos hpos_pow (by linarith)
      linarith
    -- Integral of a continuous strictly positive function on (0, π) over Ioc 0 π is > 0
    have hIoo_eq : ∫ u in Set.Ioc (0 : ℝ) Real.pi, (f (u + a) + f (u + b)) =
        ∫ u in Set.Ioo (0 : ℝ) Real.pi, (f (u + a) + f (u + b)) :=
      MeasureTheory.integral_Ioc_eq_integral_Ioo
    rw [hIoo_eq]
    have hsub_int : ∫ u in Set.Ioo (Real.pi / 4) (3 * Real.pi / 4), (f (u + a) + f (u + b)) ≤
        ∫ u in Set.Ioo (0 : ℝ) Real.pi, (f (u + a) + f (u + b)) := by
      refine MeasureTheory.setIntegral_mono_set ((hint1.add hint2).mono_set Set.Ioo_subset_Ioc_self) ?_ ?_
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with u hu
        exact (hpos_on u hu).le
      · exact Filter.Eventually.of_forall (fun u (hu : u ∈ Set.Ioo _ _) =>
          ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, Real.pi_pos]⟩)
    -- On [π/4, 3π/4], f(u + a) + f(u + b) is continuous and strictly positive, so achieves a positive min
    have hcont_sub : ContinuousOn (fun u => f (u + a) + f (u + b)) (Set.Icc (Real.pi / 4) (3 * Real.pi / 4)) := by
      refine ContinuousOn.add ?_ ?_
      · exact ContinuousOn.div
          ((Real.continuous_sin.comp (continuous_id.add continuous_const)).pow n).continuousOn
          ((continuous_id.add continuous_const).pow p).continuousOn
          (fun u hu => pow_ne_zero p (by linarith [hu.1, Real.pi_pos, ha0]))
      · exact ContinuousOn.div
          ((Real.continuous_sin.comp (continuous_id.add continuous_const)).pow n).continuousOn
          ((continuous_id.add continuous_const).pow p).continuousOn
          (fun u hu => pow_ne_zero p (by linarith [hu.1, Real.pi_pos, ha0, hab]))
    obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn
      ⟨Real.pi / 2, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hcont_sub
    have hm_pos : 0 < f (u₀ + a) + f (u₀ + b) :=
      hpos_on u₀ ⟨by linarith [hu₀.1, Real.pi_pos], by linarith [hu₀.2, Real.pi_pos]⟩
    have hlow : (Real.pi / 2) * (f (u₀ + a) + f (u₀ + b)) ≤
        ∫ u in Set.Ioo (Real.pi / 4) (3 * Real.pi / 4), (f (u + a) + f (u + b)) := by
      have hconst : MeasureTheory.IntegrableOn (fun _ : ℝ => f (u₀ + a) + f (u₀ + b))
          (Set.Ioo (Real.pi / 4) (3 * Real.pi / 4)) :=
        MeasureTheory.integrableOn_const (by simp)
      have hle := MeasureTheory.setIntegral_mono_on hconst
        ((hint1.add hint2).mono_set (fun u hu => ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, Real.pi_pos]⟩))
        measurableSet_Ioo (fun u hu => hmin ⟨hu.1.le, hu.2.le⟩)
      rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), smul_eq_mul] at hle
      have hlen : 3 * Real.pi / 4 - Real.pi / 4 = Real.pi / 2 := by ring
      rw [hlen] at hle
      exact hle
    have hprod_pos : 0 < (Real.pi / 2) * (f (u₀ + a) + f (u₀ + b)) :=
      mul_pos (half_pos Real.pi_pos) hm_pos
    linarith
  -- Now ∫_0^∞ f = lim_{N→∞} ∫_0^{2(N+1)π} f = lim_{N→∞} ∑_{r=0}^N (block r) ≥ block 0 > 0!
  have hpart : ∀ N : ℕ,
      ∫ ξ in Set.Ioc (0 : ℝ) (((2 * (N + 1) : ℕ) : ℝ) * Real.pi), f ξ =
        ∑ r ∈ Finset.range (N + 1),
          ∫ ξ in Set.Ioc (((2 * r : ℕ) : ℝ) * Real.pi) (((2 * r + 2 : ℕ) : ℝ) * Real.pi), f ξ := by
    intro N
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      have h1 : (0 : ℝ) ≤ ((2 * (m + 1) : ℕ) : ℝ) * Real.pi := by positivity
      have h2 : ((2 * (m + 1) : ℕ) : ℝ) * Real.pi ≤ ((2 * (m + 2) : ℕ) : ℝ) * Real.pi := by
        push_cast; nlinarith [Real.pi_pos]
      have heq_end : ((2 * (m + 1) + 2 : ℕ) : ℝ) = ((2 * (m + 2) : ℕ) : ℝ) := by push_cast; ring
      rw [heq_end, ← intervalIntegral.integral_of_le h1, ← intervalIntegral.integral_of_le h2,
        ← intervalIntegral.integral_of_le (le_trans h1 h2),
        intervalIntegral.integral_add_adjacent_intervals]
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h1).mpr (hf_int.mono_set (fun _ hx => hx.1))
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h2).mpr
          (hf_int.mono_set (fun _ hx => lt_of_le_of_lt h1 hx.1))
  have hge_b0 : ∀ N : ℕ,
      ∫ ξ in Set.Ioc (0 : ℝ) (2 * Real.pi), f ξ ≤
        ∫ ξ in Set.Ioc (0 : ℝ) (((2 * (N + 1) : ℕ) : ℝ) * Real.pi), f ξ := by
    intro N
    rw [hpart N, Finset.sum_range_succ']
    have hfirst : ∫ ξ in Set.Ioc (((2 * 0 : ℕ) : ℝ) * Real.pi) (((2 * 0 + 2 : ℕ) : ℝ) * Real.pi), f ξ =
        ∫ ξ in Set.Ioc (0 : ℝ) (2 * Real.pi), f ξ := by simp
    rw [hfirst]
    have hrest : 0 ≤ ∑ r ∈ Finset.range N,
        ∫ ξ in Set.Ioc (((2 * (r + 1) : ℕ) : ℝ) * Real.pi) (((2 * (r + 1) + 2 : ℕ) : ℝ) * Real.pi), f ξ :=
      Finset.sum_nonneg (fun r _ => (hblock_pos (r + 1)).le)
    linarith
  have htend : Tendsto (fun N : ℕ => ∫ ξ in Set.Ioc (0 : ℝ) (((2 * (N + 1) : ℕ) : ℝ) * Real.pi), f ξ)
      atTop (𝓝 (∫ ξ in Set.Ioi (0 : ℝ), f ξ)) := by
    have htend_top : Tendsto (fun N : ℕ => ((2 * (N + 1) : ℕ) : ℝ) * Real.pi) atTop atTop := by
      have hnat : Tendsto (fun N : ℕ => ((2 * (N + 1) : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun N => by omega : ∀ N, N ≤ 2 * (N + 1)) tendsto_id)
      exact hnat.atTop_mul_const Real.pi_pos
    have hlim := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hf_int htend_top
    refine hlim.congr (fun N => ?_)
    exact intervalIntegral.integral_of_le (by positivity)
  have hb0_pos : 0 < ∫ ξ in Set.Ioc (0 : ℝ) (2 * Real.pi), f ξ := by
    simpa using hblock_pos 0
  have hge_lim : ∫ ξ in Set.Ioc (0 : ℝ) (2 * Real.pi), f ξ ≤ ∫ ξ in Set.Ioi (0 : ℝ), f ξ :=
    ge_of_tendsto htend (Filter.Eventually.of_forall hge_b0)
  linarith

/-- Elementary upper bound `∫_0^∞ (sin^n ξ / ξ^p) dξ ≤ 2` for all `2 ≤ p ≤ n`. -/
theorem sinPowDiv_integral_le_two (n p : ℕ) (hp2 : 2 ≤ p) (hpn : p ≤ n) :
    ∫ ξ in Set.Ioi (0 : ℝ), (Real.sin ξ) ^ n / ξ ^ p ≤ 2 := by
  have hf_int : MeasureTheory.IntegrableOn (fun ξ : ℝ => (Real.sin ξ) ^ n / ξ ^ p) (Set.Ioi (0 : ℝ)) := by
    refine integrableOn_sinDivDom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact ContinuousOn.div (Real.continuous_sin.pow n).continuousOn (continuous_id.pow p).continuousOn
        (fun x hx => pow_ne_zero p (ne_of_gt hx))
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with ξ hξ
      rw [Real.norm_eq_abs]; exact abs_sin_pow_div_pow_le_dom hp2 hpn hξ
  have hle_dom : ∫ ξ in Set.Ioi (0 : ℝ), (Real.sin ξ) ^ n / ξ ^ p ≤
      ∫ ξ in Set.Ioi (0 : ℝ), sinDivDom ξ := by
    refine MeasureTheory.setIntegral_mono_on hf_int integrableOn_sinDivDom measurableSet_Ioi (fun ξ hξ => ?_)
    exact le_trans (le_abs_self _) (abs_sin_pow_div_pow_le_dom hp2 hpn hξ)
  have hdom_eval : ∫ ξ in Set.Ioi (0 : ℝ), sinDivDom ξ = 2 := by
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
      ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hx; by_cases h : x ≤ 1
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr (lt_of_not_ge h)
      · rintro (⟨hx, _⟩ | hx) <;> linarith
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) := by
      rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, show (1 : ℝ) < x from hx2]
    rw [hsplit, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
      (integrableOn_sinDivDom.mono_set (fun x (hx : x ∈ Set.Ioc (0 : ℝ) 1) => Set.mem_Ioi.mpr hx.1))
      (integrableOn_sinDivDom.mono_set (fun x (hx : x ∈ Set.Ioi (1 : ℝ)) =>
        Set.mem_Ioi.mpr (lt_trans zero_lt_one (Set.mem_Ioi.mp hx))))]
    have h1 : ∫ ξ in Set.Ioc (0 : ℝ) 1, sinDivDom ξ = 1 := by
      have heq : ∫ ξ in Set.Ioc (0 : ℝ) 1, sinDivDom ξ = ∫ _ξ in Set.Ioc (0 : ℝ) 1, (1 : ℝ) :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun x hx => by simp [sinDivDom, hx.2])
      rw [heq, MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, Real.volume_Ioc]
      simp
    have h2 : ∫ ξ in Set.Ioi (1 : ℝ), sinDivDom ξ = 1 := by
      have heq : ∫ ξ in Set.Ioi (1 : ℝ), sinDivDom ξ = ∫ ξ in Set.Ioi (1 : ℝ), ξ ^ (-2 : ℝ) :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
          (fun x hx => by simp [sinDivDom, not_le.mpr (Set.mem_Ioi.mp hx)])
      rw [heq, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
      norm_num
    rw [h1, h2]; norm_num
  linarith

/-- **Theorem 2a (Centered Positivity of `Q_d`):**
For ALL `d ≥ 1` and ALL `0 ≤ m ≤ ⌊d/2⌋`, `q_{d,m} > 0`. -/
theorem qCoeff_pos {d m : ℕ} (hd : 1 ≤ d) (hm : m ≤ d / 2) : 0 < qCoeff d m := by
  unfold qCoeff
  have he_pos : 0 < elemSymSq d m := elemSymSq_pos hm
  have hfac_pos : 0 < (Nat.factorial d : ℝ) := by positivity
  by_cases h0 : d - 2 * m = 0
  · have hd2 : d = 2 * m := by omega
    rw [h0, show d + 1 = 2 * m + 1 by omega, altBinomMoment_zero]
    have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hcpos : 0 < (Nat.choose (2 * m) m : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : m ≤ 2 * m)
    have hsimp : (-1 : ℝ) ^ m * elemSymSq d m / (Nat.factorial d : ℝ) *
        ((-1 : ℝ) ^ m * (Nat.choose (2 * m) m : ℝ)) =
        elemSymSq d m / (Nat.factorial d : ℝ) * (Nat.choose (2 * m) m : ℝ) := by
      calc _ = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) *
              (elemSymSq d m / (Nat.factorial d : ℝ) * (Nat.choose (2 * m) m : ℝ)) := by ring
        _ = _ := by rw [hsign, one_mul]
    rw [hsimp]
    positivity
  · have hm2 : 2 * m + 2 ≤ d + 1 := by omega
    have hI := sinPowDiv_integral_eq (d + 1) m hm2
    have hI_pos := sinPowDiv_integral_pos (d + 1) (d + 1 - 2 * m) (by omega) (by omega)
    have hk_eq : d + 1 - 1 - 2 * m = d - 2 * m := by omega
    rw [hk_eq] at hI
    have hM_pos : 0 < (-1 : ℝ) ^ m * altBinomMoment (d + 1) (d - 2 * m) := by
      have hfac : 0 < Real.pi / ((2 : ℝ) ^ (d + 1) * (Nat.factorial (d - 2 * m) : ℝ)) := by
        positivity
      have hprod : 0 < (Real.pi / ((2 : ℝ) ^ (d + 1) * (Nat.factorial (d - 2 * m) : ℝ))) *
          ((-1 : ℝ) ^ m * altBinomMoment (d + 1) (d - 2 * m)) := by
        linarith
      exact pos_of_mul_pos_right hprod hfac.le
    have hrearr : (-1 : ℝ) ^ m * elemSymSq d m / (Nat.factorial d : ℝ) *
        altBinomMoment (d + 1) (d - 2 * m) =
        (elemSymSq d m / (Nat.factorial d : ℝ)) *
          ((-1 : ℝ) ^ m * altBinomMoment (d + 1) (d - 2 * m)) := by ring
    rw [hrearr]
    exact mul_pos (div_pos he_pos hfac_pos) hM_pos

/-- **Theorem 2b (Uniform Analytic Upper Bound on `q_{d,m}`):**
For ALL `d ≥ 1` and ALL `0 ≤ m ≤ ⌊d/2⌋`:
`q_{d,m} ≤ 4 * 2^d * (d - 2m)! / (π * d!) * e_m(d)`. -/
theorem qCoeff_le {d m : ℕ} (hd : 1 ≤ d) (hm : m ≤ d / 2) :
    qCoeff d m ≤
      (4 * (2 : ℝ) ^ d * (Nat.factorial (d - 2 * m) : ℝ) /
        (Real.pi * (Nat.factorial d : ℝ))) * elemSymSq d m := by
  unfold qCoeff
  have he_pos : 0 < elemSymSq d m := elemSymSq_pos hm
  have hfac_pos : 0 < (Nat.factorial d : ℝ) := by positivity
  by_cases h0 : d - 2 * m = 0
  · have hd2 : d = 2 * m := by omega
    rw [h0, show d + 1 = 2 * m + 1 by omega, altBinomMoment_zero]
    have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hsimp : (-1 : ℝ) ^ m * elemSymSq d m / (Nat.factorial d : ℝ) *
        ((-1 : ℝ) ^ m * (Nat.choose (2 * m) m : ℝ)) =
        ((Nat.choose (2 * m) m : ℝ) / (Nat.factorial d : ℝ)) * elemSymSq d m := by
      calc _ = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) *
              (((Nat.choose (2 * m) m : ℝ) / (Nat.factorial d : ℝ)) * elemSymSq d m) := by ring
        _ = _ := by rw [hsign, one_mul]
    rw [hsimp, Nat.factorial_zero, Nat.cast_one, mul_one]
    have hchoose_le : (Nat.choose (2 * m) m : ℝ) ≤ (2 : ℝ) ^ d := by
      rw [hd2]
      exact_mod_cast Nat.choose_le_two_pow (2 * m) m
    have hpi_lt : Real.pi < 4 := lt_trans Real.pi_lt_d2 (by norm_num)
    have h1 : (Nat.choose (2 * m) m : ℝ) ≤ 4 * (2 : ℝ) ^ d / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]
      nlinarith [Real.pi_pos, show (0 : ℝ) ≤ (2 : ℝ) ^ d by positivity]
    have h2 : (Nat.choose (2 * m) m : ℝ) / (Nat.factorial d : ℝ) ≤
        4 * (2 : ℝ) ^ d / (Real.pi * (Nat.factorial d : ℝ)) := by
      rw [← div_div]; exact div_le_div_of_nonneg_right h1 hfac_pos.le
    exact mul_le_mul_of_nonneg_right h2 he_pos.le
  · have hm2 : 2 * m + 2 ≤ d + 1 := by omega
    have hI := sinPowDiv_integral_eq (d + 1) m hm2
    have hI_le := sinPowDiv_integral_le_two (d + 1) (d + 1 - 2 * m) (by omega) (by omega)
    have hk_eq : d + 1 - 1 - 2 * m = d - 2 * m := by omega
    rw [hk_eq] at hI
    have hM_le : (-1 : ℝ) ^ m * altBinomMoment (d + 1) (d - 2 * m) ≤
        4 * (2 : ℝ) ^ d * (Nat.factorial (d - 2 * m) : ℝ) / Real.pi := by
      have hconst_pos : 0 < Real.pi / ((2 : ℝ) ^ (d + 1) * (Nat.factorial (d - 2 * m) : ℝ)) := by
        positivity
      have h1 : (Real.pi / ((2 : ℝ) ^ (d + 1) * (Nat.factorial (d - 2 * m) : ℝ))) *
          ((-1 : ℝ) ^ m * altBinomMoment (d + 1) (d - 2 * m)) ≤ 2 := by
        linarith
      rw [le_div_iff₀ Real.pi_pos]
      have h2 := mul_le_mul_of_nonneg_left h1
        (show 0 ≤ (2 : ℝ) ^ (d + 1) * (Nat.factorial (d - 2 * m) : ℝ) by positivity)
      have hcancel : (2 : ℝ) ^ (d + 1) * (Nat.factorial (d - 2 * m) : ℝ) *
          (Real.pi / ((2 : ℝ) ^ (d + 1) * (Nat.factorial (d - 2 * m) : ℝ)) *
            ((-1 : ℝ) ^ m * altBinomMoment (d + 1) (d - 2 * m))) =
          ((-1 : ℝ) ^ m * altBinomMoment (d + 1) (d - 2 * m)) * Real.pi := by
        have hne : (2 : ℝ) ^ (d + 1) * (Nat.factorial (d - 2 * m) : ℝ) ≠ 0 := by positivity
        field_simp [hne]
      rw [hcancel, pow_succ] at h2
      linarith
    have hrearr : (-1 : ℝ) ^ m * elemSymSq d m / (Nat.factorial d : ℝ) *
        altBinomMoment (d + 1) (d - 2 * m) =
        ((-1 : ℝ) ^ m * altBinomMoment (d + 1) (d - 2 * m)) / (Nat.factorial d : ℝ) *
          elemSymSq d m := by ring
    rw [hrearr]
    have hdiv : ((-1 : ℝ) ^ m * altBinomMoment (d + 1) (d - 2 * m)) / (Nat.factorial d : ℝ) ≤
        4 * (2 : ℝ) ^ d * (Nat.factorial (d - 2 * m) : ℝ) / (Real.pi * (Nat.factorial d : ℝ)) := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right hM_le hfac_pos.le
    exact mul_le_mul_of_nonneg_right hdiv he_pos.le

/-- **Theorem 2c (Elementary Ehrhart Positivity of `Q_d`):**
Every coefficient of `ehrhartPoly_Q d` (of degree `0 ≤ k ≤ d`) is strictly positive for all `d ≥ 1`. -/
theorem ehrhartPoly_Q_coeff_pos {d k : ℕ} (hd : 1 ≤ d) (hk : k ≤ d) :
    0 < (ehrhartPoly_Q d).coeff k := by
  -- Express ehrhartPoly_Q d as ∑_{m=0}^{d/2} C (qCoeff d m) * (X + 1/2)^(d - 2m)
  let R : Polynomial ℝ :=
    ∑ m ∈ Finset.range (d / 2 + 1),
      Polynomial.C (qCoeff d m) * (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) ^ (d - 2 * m)
  have hReq : ehrhartPoly_Q d = R := by
    apply Polynomial.funext
    intro t
    have h1 := ehrhartPoly_Q_centered d (t + 1 / 2)
    have ht : t + 1 / 2 - 1 / 2 = t := by ring
    rw [ht] at h1
    rw [h1]
    dsimp [R]
    simp only [← Polynomial.coe_evalRingHom, map_sum, map_mul, map_pow, map_add]
    simp [Polynomial.coe_evalRingHom]
  rw [hReq]
  change 0 < (Polynomial.lcoeff ℝ k) R
  rw [map_sum]
  have hterm_nonneg : ∀ m ∈ Finset.range (d / 2 + 1),
      0 ≤ (Polynomial.lcoeff ℝ k)
        (Polynomial.C (qCoeff d m) * (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) ^ (d - 2 * m)) := by
    intro m hm
    have hmle : m ≤ d / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    change 0 ≤ (Polynomial.C (qCoeff d m) * (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) ^ (d - 2 * m)).coeff k
    rw [Polynomial.coeff_C_mul, add_pow]
    change 0 ≤ qCoeff d m * (Polynomial.lcoeff ℝ k) _
    rw [map_sum]
    refine mul_nonneg (qCoeff_pos hd hmle).le (Finset.sum_nonneg (fun j _ => ?_))
    change 0 ≤ (Polynomial.X ^ j * Polynomial.C (1 / 2 : ℝ) ^ (d - 2 * m - j) *
      (Nat.choose (d - 2 * m) j : Polynomial ℝ)).coeff k
    rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← Polynomial.C_mul,
      mul_comm (Polynomial.X ^ j), Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> positivity
  have h0_pos : 0 < (Polynomial.lcoeff ℝ k)
      (Polynomial.C (qCoeff d 0) * (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) ^ (d - 2 * 0)) := by
    change 0 < (Polynomial.C (qCoeff d 0) * (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) ^ d).coeff k
    rw [Polynomial.coeff_C_mul, add_pow]
    change 0 < qCoeff d 0 * (Polynomial.lcoeff ℝ k) _
    rw [map_sum]
    refine mul_pos (qCoeff_pos hd (Nat.zero_le _)) ?_
    have hcoeff : ∀ j : ℕ, (Polynomial.lcoeff ℝ k)
        (Polynomial.X ^ j * Polynomial.C (1 / 2 : ℝ) ^ (d - j) * (Nat.choose d j : Polynomial ℝ)) =
        if k = j then (1 / 2 : ℝ) ^ (d - j) * (Nat.choose d j : ℝ) else 0 := by
      intro j
      change (Polynomial.X ^ j * Polynomial.C (1 / 2 : ℝ) ^ (d - j) *
        (Nat.choose d j : Polynomial ℝ)).coeff k = _
      rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← Polynomial.C_mul,
        mul_comm (Polynomial.X ^ j), Polynomial.coeff_C_mul_X_pow]
    simp_rw [hcoeff]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))]
    have hcp : 0 < (Nat.choose d k : ℝ) := by exact_mod_cast Nat.choose_pos hk
    positivity
  exact Finset.sum_pos' hterm_nonneg ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), h0_pos⟩

/-! ## 3. Ehrhart Generating-Function Bridge & `hStar_T` Multisection Identity -/

/-- Summability of `P(t) z^t` for any polynomial `P` and `|z| < 1`. -/
private lemma summable_poly_mul_pow (P : Polynomial ℝ) {z : ℝ} (hz : |z| < 1) :
    Summable (fun t : ℕ => P.eval (t : ℝ) * z ^ t) := by
  have hpow : ∀ m : ℕ, Summable (fun t : ℕ => ((t : ℝ) ^ m) * z ^ t) := by
    intro m
    refine Summable.of_norm ?_
    by_cases hz0 : z = 0
    · subst hz0
      refine (summable_of_ne_finset_zero (s := {0}) (fun t ht => ?_))
      have ht0 : t ≠ 0 := by simpa using ht
      simp [zero_pow ht0]
    have habs_pos : 0 < |z| := abs_pos.mpr hz0
    have hα : 0 < -Real.log |z| := neg_pos.mpr (Real.log_neg habs_pos hz)
    have hbase := summable_altHalfSum_norm m hα
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun t => ?_)
      (hbase.mul_left (Real.exp (-Real.log |z| / 2)))
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, abs_of_nonneg (Nat.cast_nonneg t)]
    have h1 : (t : ℝ) ^ m ≤ ((t : ℝ) + 1 / 2) ^ m :=
      pow_le_pow_left₀ (Nat.cast_nonneg t) (by linarith) m
    have hexp : |z| ^ t = Real.exp (-Real.log |z| / 2) *
        Real.exp (-(-Real.log |z|) * ((t : ℝ) + 1 / 2)) := by
      rw [← Real.exp_add, show -Real.log |z| / 2 + -(-Real.log |z|) * ((t : ℝ) + 1 / 2) =
        (t : ℝ) * Real.log |z| by ring, Real.exp_natCast_mul, Real.exp_log habs_pos]
    rw [hexp]
    calc (t : ℝ) ^ m * (Real.exp (-Real.log |z| / 2) *
          Real.exp (-(-Real.log |z|) * ((t : ℝ) + 1 / 2)))
        ≤ ((t : ℝ) + 1 / 2) ^ m * (Real.exp (-Real.log |z| / 2) *
          Real.exp (-(-Real.log |z|) * ((t : ℝ) + 1 / 2))) := by gcongr
      _ = Real.exp (-Real.log |z| / 2) *
          (((t : ℝ) + 1 / 2) ^ m * Real.exp (-(-Real.log |z|) * ((t : ℝ) + 1 / 2))) := by ring
  have hPsum : P = ∑ m ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff m) * Polynomial.X ^ m :=
    Polynomial.as_sum_range_C_mul_X_pow P
  have heval : ∀ t : ℕ, P.eval (t : ℝ) * z ^ t =
      ∑ m ∈ Finset.range (P.natDegree + 1), P.coeff m * ((t : ℝ) ^ m * z ^ t) := by
    intro t
    conv_lhs => rw [hPsum]
    simp only [← Polynomial.coe_evalRingHom, map_sum, map_mul, map_pow]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun _ _ => by ring)
  simp_rw [heval]
  exact summable_finset_sum_aux (fun m _ => (hpow m).mul_left (P.coeff m))

/-- **Ehrhart Generating-Function Identity:**
For any degree-`≤ d` polynomial `P` matching `L : ℕ → ℤ` on `ℕ`, and any `|z| < 1`:
`(hStarPoly_R d L).eval z / (1 - z)^(d + 1) = ∑' t : ℕ, (L t : ℝ) * z^t`. -/
theorem ehrhart_gf_identity {d : ℕ} {L : ℕ → ℤ} {P : Polynomial ℝ}
    (hdeg : P.natDegree ≤ d) (heval : ∀ t : ℕ, P.eval (t : ℝ) = (L t : ℝ))
    {z : ℝ} (hz : |z| < 1) :
    (hStarPoly_R d L).eval z / (1 - z) ^ (d + 1) = ∑' t : ℕ, (L t : ℝ) * z ^ t := by
  have h1z : 1 - z ≠ 0 := by linarith [(abs_lt.mp hz).2]
  rw [div_eq_iff (pow_ne_zero (d + 1) h1z), mul_comm]
  have hsumL : Summable (fun t : ℕ => (L t : ℝ) * z ^ t) := by
    refine (summable_poly_mul_pow P hz).congr (fun t => by rw [heval t])
  -- Expand (1 - z)^(d + 1) = ∑_{j=0}^{d+1} (-1)^j C(d + 1, j) z^j
  have hbin : (1 - z) ^ (d + 1) =
      ∑ j ∈ Finset.range (d + 2), ((-1 : ℝ) ^ j) * (Nat.choose (d + 1) j : ℝ) * z ^ j := by
    rw [show 1 - z = (-z) + 1 by ring, add_pow]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [show -z = (-1 : ℝ) * z by ring, mul_pow, one_pow, mul_one]; ring
  rw [hbin, Finset.sum_mul]
  -- Shift each j-th term into a sum over k = t + j
  have hshift : ∀ j : ℕ,
      ((-1 : ℝ) ^ j) * (Nat.choose (d + 1) j : ℝ) * z ^ j * (∑' t : ℕ, (L t : ℝ) * z ^ t) =
      ∑' k : ℕ, (if j ≤ k then ((-1 : ℝ) ^ j) * (Nat.choose (d + 1) j : ℝ) * (L (k - j) : ℝ) * z ^ k else 0) := by
    intro j
    rw [← tsum_mul_left]
    let g : ℕ → ℝ := fun k =>
      if j ≤ k then ((-1 : ℝ) ^ j) * (Nat.choose (d + 1) j : ℝ) * (L (k - j) : ℝ) * z ^ k else 0
    have hg_shift : ∀ t : ℕ, g (t + j) =
        ((-1 : ℝ) ^ j) * (Nat.choose (d + 1) j : ℝ) * z ^ j * ((L t : ℝ) * z ^ t) := by
      intro t
      dsimp [g]
      rw [if_pos (Nat.le_add_left j t), Nat.add_sub_cancel, pow_add]; ring
    have hg_sum : Summable g := by
      rw [← summable_nat_add_iff j]
      simp_rw [hg_shift]
      exact hsumL.mul_left _
    have hsplit := hg_sum.sum_add_tsum_nat_add j
    have hhead0 : ∑ i ∈ Finset.range j, g i = 0 :=
      Finset.sum_eq_zero (fun i hi => by dsimp [g]; rw [if_neg (not_le.mpr (Finset.mem_range.mp hi))])
    rw [hhead0, zero_add] at hsplit
    rw [← hsplit]
    congr 1; ext t; exact (hg_shift t).symm
  simp_rw [hshift]
  have hsum_j : ∀ j ∈ Finset.range (d + 2),
      Summable (fun k : ℕ =>
        if j ≤ k then ((-1 : ℝ) ^ j) * (Nat.choose (d + 1) j : ℝ) * (L (k - j) : ℝ) * z ^ k else 0) := by
    intro j _
    rw [← summable_nat_add_iff j]
    refine (hsumL.mul_left (((-1 : ℝ) ^ j) * (Nat.choose (d + 1) j : ℝ) * z ^ j)).congr (fun t => ?_)
    rw [if_pos (Nat.le_add_left j t), Nat.add_sub_cancel, pow_add]; ring
  rw [← Summable.tsum_finsetSum hsum_j]
  -- All terms k ≥ d + 1 vanish by backward_diff_vanish!
  have hvanish : ∀ k : ℕ, k ∉ Finset.range (d + 1) →
      (∑ j ∈ Finset.range (d + 2),
        if j ≤ k then ((-1 : ℝ) ^ j) * (Nat.choose (d + 1) j : ℝ) * (L (k - j) : ℝ) * z ^ k else 0) = 0 := by
    intro k hk
    have hkge : d + 1 ≤ k := by simp only [Finset.mem_range] at hk; omega
    have hPdeg : P.degree < (d + 1 : ℕ) :=
      lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hdeg))
    have hbv := backward_diff_vanish (d + 1) P hPdeg (k : ℝ)
    have hterm : ∀ j ∈ Finset.range (d + 2),
        (if j ≤ k then ((-1 : ℝ) ^ j) * (Nat.choose (d + 1) j : ℝ) * (L (k - j) : ℝ) * z ^ k else 0) =
        (((-1 : ℝ) ^ j) * (Nat.choose (d + 1) j : ℝ) * P.eval ((k : ℝ) - (j : ℝ))) * z ^ k := by
      intro j hj
      have hjle : j ≤ k := by have := Finset.mem_range.mp hj; omega
      rw [if_pos hjle, ← heval (k - j), Nat.cast_sub hjle]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hbv, zero_mul]
  rw [tsum_eq_sum hvanish]
  unfold hStarPoly_R
  simp only [← Polynomial.coe_evalRingHom, map_sum, map_mul, map_pow]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hkle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  unfold hStarCoeff_int
  push_cast
  rw [Finset.sum_mul]
  -- Reindex j = k - i
  have hsub_range : ∑ j ∈ Finset.range (d + 2),
      (if j ≤ k then ((-1 : ℝ) ^ j) * (Nat.choose (d + 1) j : ℝ) * (L (k - j) : ℝ) * z ^ k else 0) =
      ∑ j ∈ Finset.range (k + 1),
        ((-1 : ℝ) ^ j) * (Nat.choose (d + 1) j : ℝ) * (L (k - j) : ℝ) * z ^ k := by
    have h1 : ∑ j ∈ Finset.range (k + 1),
        (if j ≤ k then ((-1 : ℝ) ^ j) * (Nat.choose (d + 1) j : ℝ) * (L (k - j) : ℝ) * z ^ k else 0) =
        ∑ j ∈ Finset.range (d + 2),
        (if j ≤ k then ((-1 : ℝ) ^ j) * (Nat.choose (d + 1) j : ℝ) * (L (k - j) : ℝ) * z ^ k else 0) :=
      Finset.sum_subset (Finset.range_mono (by omega)) (fun j _ hnot => by
        have : ¬ j ≤ k := by simp only [Finset.mem_range] at hnot; omega
        rw [if_neg this])
    rw [← h1]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  rw [hsub_range]
  refine Finset.sum_bij (fun j _ => k - j) ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
  · intro a ha b hb hab; simp only [Finset.mem_range] at ha hb; omega
  · intro i hi; simp only [Finset.mem_range] at hi
    exact ⟨k - i, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : k - (k - j) = j := Nat.sub_sub_self hjle
    rw [hsub]

/-- **Generating-Function Bridge for `Q_d`:**
For all `d : ℕ` and `α > 0`:
`e^{-α/2} h*(Q_d; -e^{-α}) / (1 + e^{-α})^{d+1} = ∑_{m=0}^{⌊d/2⌋} q_{d,m} altHalfSum (d - 2m) α`. -/
theorem hStar_Q_altHalfSum_identity (d : ℕ) {α : ℝ} (hα : 0 < α) :
    Real.exp (-α / 2) * (hStar_Q d).eval (-Real.exp (-α)) / (1 + Real.exp (-α)) ^ (d + 1) =
      ∑ m ∈ Finset.range (d / 2 + 1), qCoeff d m * altHalfSum (d - 2 * m) α := by
  have hz : |-Real.exp (-α)| < 1 := by
    rw [abs_neg, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; linarith
  have hgf := ehrhart_gf_identity (ehrhartPoly_Q_natDegree_le d) (ehrhartPoly_Q_eval_nat d) hz
  rw [sub_neg_eq_add] at hgf
  have hmul : Real.exp (-α / 2) * ((hStar_Q d).eval (-Real.exp (-α)) / (1 + Real.exp (-α)) ^ (d + 1)) =
      ∑' t : ℕ, (L_Q_int d t : ℝ) * ((-1 : ℝ) ^ t * Real.exp (-α * ((t : ℝ) + 1 / 2))) := by
    rw [show hStar_Q d = hStarPoly_R d (L_Q_int d) from rfl, hgf, ← tsum_mul_left]
    congr 1; ext t
    have hexp : (-Real.exp (-α)) ^ t = (-1 : ℝ) ^ t * Real.exp (-(t : ℝ) * α) := by
      rw [show -Real.exp (-α) = (-1 : ℝ) * Real.exp (-α) by ring, mul_pow, ← Real.exp_natCast_mul]
      congr 2; ring
    rw [hexp]
    have hexp2 : Real.exp (-α / 2) * Real.exp (-(t : ℝ) * α) = Real.exp (-α * ((t : ℝ) + 1 / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-α / 2) * ((L_Q_int d t : ℝ) * ((-1 : ℝ) ^ t * Real.exp (-(t : ℝ) * α)))
        = (L_Q_int d t : ℝ) * ((-1 : ℝ) ^ t * (Real.exp (-α / 2) * Real.exp (-(t : ℝ) * α))) := by ring
      _ = _ := by rw [hexp2]
  rw [mul_div_assoc, hmul]
  have hterm : ∀ t : ℕ,
      (L_Q_int d t : ℝ) * ((-1 : ℝ) ^ t * Real.exp (-α * ((t : ℝ) + 1 / 2))) =
      ∑ m ∈ Finset.range (d / 2 + 1),
        qCoeff d m * ((-1 : ℝ) ^ t * ((t : ℝ) + 1 / 2) ^ (d - 2 * m) * Real.exp (-α * ((t : ℝ) + 1 / 2))) := by
    intro t
    have hL : (L_Q_int d t : ℝ) = ∑ m ∈ Finset.range (d / 2 + 1), qCoeff d m * ((t : ℝ) + 1 / 2) ^ (d - 2 * m) := by
      rw [← ehrhartPoly_Q_eval_nat d t]
      simpa [add_sub_cancel_right] using ehrhartPoly_Q_centered d ((t : ℝ) + 1 / 2)
    rw [hL, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun _ _ => by ring)
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum (fun m _ => (summable_altHalfSum (d - 2 * m) hα).mul_left (qCoeff d m))]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [tsum_mul_left]; rfl

/-- Negative binomial series `∑' u : ℕ, C(u + d, d) * w^u = (1 - w)⁻¹ ^ (d + 1)` for `‖w‖ < 1`. -/
private lemma tsum_choose_mul_pow_complex (d : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun u : ℕ => (Nat.choose (u + d) d : ℂ) * w ^ u) ∧
    (∑' u : ℕ, (Nat.choose (u + d) d : ℂ) * w ^ u) = (1 - w)⁻¹ ^ (d + 1) := by
  induction d with
  | zero =>
    simp only [zero_add, add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_one]
    exact ⟨summable_geometric_of_norm_lt_one hw, tsum_geometric_of_norm_lt_one hw⟩
  | succ d ih =>
    -- Summability of C(u + d + 1, d + 1) * w^u via polynomial bound C(u + d + 1, d + 1) ≤ (u + d + 1)^(d + 1)
    have hsum : Summable (fun u : ℕ => (Nat.choose (u + (d + 1)) (d + 1) : ℂ) * w ^ u) := by
      refine Summable.of_norm ?_
      have hreal := summable_poly_mul_pow (risingBinomPoly (d + 1))
        (z := ‖w‖) (by rw [abs_of_nonneg (norm_nonneg w)]; exact hw)
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun u => ?_) hreal
      rw [norm_mul, Complex.norm_natCast, norm_pow, risingBinomPoly_eval_nat]
    refine ⟨hsum, ?_⟩
    have h1w : 1 - w ≠ 0 := by
      intro h0
      have hw1 : w = 1 := (sub_eq_zero.mp h0).symm
      rw [hw1, norm_one] at hw
      exact lt_irrefl 1 hw
    -- Multiply S by (1 - w) and telescope using Pascal's identity!
    have hmul : (1 - w) * (∑' u : ℕ, (Nat.choose (u + (d + 1)) (d + 1) : ℂ) * w ^ u) =
        ∑' u : ℕ, (Nat.choose (u + d) d : ℂ) * w ^ u := by
      rw [sub_mul, one_mul, ← tsum_mul_left, hsum.tsum_eq_zero_add, ih.1.tsum_eq_zero_add]
      simp only [zero_add, Nat.choose_self, Nat.cast_one, pow_zero, mul_one]
      have hsum_shift : Summable (fun u : ℕ => (Nat.choose (u + 1 + (d + 1)) (d + 1) : ℂ) * w ^ (u + 1)) :=
        (summable_nat_add_iff 1).mpr hsum
      have hsum_w : Summable (fun u : ℕ => w * ((Nat.choose (u + (d + 1)) (d + 1) : ℂ) * w ^ u)) :=
        hsum.mul_left w
      rw [add_sub_assoc, ← hsum_shift.tsum_sub hsum_w]
      congr 1; congr 1; ext u
      have hpas : Nat.choose (u + 1 + (d + 1)) (d + 1) =
          Nat.choose (u + (d + 1)) d + Nat.choose (u + (d + 1)) (d + 1) := by
        rw [show u + 1 + (d + 1) = (u + (d + 1)) + 1 by omega, Nat.choose_succ_succ]
      rw [hpas, Nat.cast_add, show u + 1 + d = u + (d + 1) by omega, pow_succ]
      ring
    rw [ih.2] at hmul
    calc (∑' u : ℕ, (Nat.choose (u + (d + 1)) (d + 1) : ℂ) * w ^ u)
        = (1 - w)⁻¹ * ((1 - w) * (∑' u : ℕ, (Nat.choose (u + (d + 1)) (d + 1) : ℂ) * w ^ u)) := by
          rw [← mul_assoc, inv_mul_cancel₀ h1w, one_mul]
      _ = (1 - w)⁻¹ * (1 - w)⁻¹ ^ (d + 1) := by rw [hmul]
      _ = (1 - w)⁻¹ ^ (d + 2) := (pow_succ' _ _).symm

/-- For `0 < θ < 2π`, `exp(i θ) ≠ 1`. -/
private lemma exp_ofReal_mul_I_ne_one {θ : ℝ} (h0 : 0 < θ) (h2pi : θ < 2 * Real.pi) :
    Complex.exp ((θ : ℂ) * I) ≠ 1 := by
  intro h1
  have hcos1 : Real.cos θ = 1 := by
    have := congrArg Complex.re h1
    simpa [Complex.exp_ofReal_mul_I_re] using this
  rcases le_or_gt θ Real.pi with hle | hgt
  · have hc := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hle h0
    rw [Real.cos_zero] at hc; linarith
  · have hc := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (show 2 * Real.pi - θ ≤ Real.pi by linarith)
      (show 0 < 2 * Real.pi - θ by linarith)
    rw [Real.cos_two_pi_sub, Real.cos_zero] at hc; linarith

private noncomputable def multRoot (n m : ℕ) : ℂ :=
  Complex.exp (I * (((2 * m + 1 : ℕ) : ℂ) * (Real.pi : ℂ) / (n : ℂ)))

private lemma norm_multRoot (n m : ℕ) : ‖multRoot n m‖ = 1 := by
  unfold multRoot
  have heq : I * (((2 * m + 1 : ℕ) : ℂ) * (Real.pi : ℂ) / (n : ℂ)) =
      ((((2 * m + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [heq]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma multRoot_ne_one {n m : ℕ} (hm : m < n) : multRoot n m ≠ 1 := by
  unfold multRoot
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hθ0 : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) := by positivity
  have hθ2 : ((2 * m + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) < 2 * Real.pi := by
    rw [div_lt_iff₀ hn]
    have h2m : ((2 * m + 1 : ℕ) : ℝ) < 2 * (n : ℝ) := by exact_mod_cast (by omega : 2 * m + 1 < 2 * n)
    nlinarith [Real.pi_pos]
  have heq : I * (((2 * m + 1 : ℕ) : ℂ) * (Real.pi : ℂ) / (n : ℂ)) =
      ((((2 * m + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [heq]
  exact exp_ofReal_mul_I_ne_one hθ0 hθ2

/-- **Exact Multisection Identity for `hStar_T d`** valid on the entire closed interval `r ∈ [0, 1]`:
`h*(T_+^(d); -r^{d+1}) / (1 + r^{d+1})^{d+1} = (1 / (d + 1)) ∑_{m=0}^d (1 - r e^{i(2m+1)π/(d+1)})^{-(d+1)}`. -/
theorem hStar_T_multisection (d : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (((hStar_T d).eval (-(r ^ (d + 1))) / (1 + r ^ (d + 1)) ^ (d + 1) : ℝ) : ℂ) =
      (((d + 1 : ℕ) : ℂ)⁻¹) *
        ∑ m ∈ Finset.range (d + 1),
          (1 - (r : ℂ) * Complex.exp (I * (((2 * m + 1 : ℕ) : ℂ) * (Real.pi : ℂ) / ((d + 1 : ℕ) : ℂ))))⁻¹ ^ (d + 1) := by
  let n : ℕ := d + 1
  change (((hStar_T d).eval (-(r ^ n)) / (1 + r ^ n) ^ n : ℝ) : ℂ) =
      ((n : ℂ)⁻¹) * ∑ m ∈ Finset.range n, (1 - (r : ℂ) * multRoot n m)⁻¹ ^ n
  let ζ : ℕ → ℂ := multRoot n
  have hζ_norm : ∀ m : ℕ, ‖ζ m‖ = 1 := norm_multRoot n
  have hζ_ne1 : ∀ m ∈ Finset.range n, ζ m ≠ 1 := fun m hm => multRoot_ne_one (Finset.mem_range.mp hm)
  -- Prove the identity first for all s ∈ [0, 1)
  have hlt1 : ∀ s : ℝ, 0 ≤ s → s < 1 →
      (((hStar_T d).eval (-(s ^ n)) / (1 + s ^ n) ^ n : ℝ) : ℂ) =
      ((n : ℂ)⁻¹) * ∑ m ∈ Finset.range n, (1 - (s : ℂ) * ζ m)⁻¹ ^ n := by
    intro s hs0 hs1
    have hsn : |-(s ^ n)| < 1 := by
      rw [abs_neg, abs_of_nonneg (pow_nonneg hs0 n)]
      exact pow_lt_one₀ hs0 hs1 (Nat.succ_ne_zero d)
    have hgf := ehrhart_gf_identity (ehrhartPoly_T_natDegree_le d)
      (fun t => by rw [Int.cast_natCast]; exact ehrhartPoly_T_eval_nat d t) hsn
    rw [sub_neg_eq_add] at hgf
    have hL_cx : (((hStar_T d).eval (-(s ^ n)) / (1 + s ^ n) ^ n : ℝ) : ℂ) =
        ∑' t : ℕ, (L_T d t : ℂ) * (-(s : ℂ) ^ n) ^ t := by
      rw [show hStar_T d = hStarPoly_R d (fun t => (L_T d t : ℤ)) from rfl, hgf]
      rw [Complex.ofReal_tsum]
      congr 1; ext t; push_cast; rfl
    -- Expand each (1 - s ζ_m)^{-n} via tsum_choose_mul_pow_complex
    have hsm : ∀ m : ℕ, ‖(s : ℂ) * ζ m‖ < 1 := by
      intro m; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0, hζ_norm m, mul_one]
      exact hs1
    have hseries : ∀ m : ℕ,
        (1 - (s : ℂ) * ζ m)⁻¹ ^ n =
        ∑' u : ℕ, (Nat.choose (u + d) d : ℂ) * (s : ℂ) ^ u * (ζ m) ^ u := by
      intro m
      rw [← (tsum_choose_mul_pow_complex d (hsm m)).2]
      congr 1; ext u; rw [mul_pow]; ring
    simp_rw [hseries]
    have hsum_m : ∀ m ∈ Finset.range n,
        Summable (fun u : ℕ => (Nat.choose (u + d) d : ℂ) * (s : ℂ) ^ u * (ζ m) ^ u) := by
      intro m _
      refine (tsum_choose_mul_pow_complex d (hsm m)).1.congr (fun u => by rw [mul_pow]; ring)
    rw [← Summable.tsum_finsetSum hsum_m, ← tsum_mul_left]
    -- Multisection filter: (1/n) ∑_{m<n} (ζ m)^u = (-1)^t if u = n*t, else 0
    have hfilt : ∀ u : ℕ,
        ((n : ℂ)⁻¹) * (∑ m ∈ Finset.range n, (ζ m) ^ u) =
        if n ∣ u then (-1 : ℂ) ^ (u / n) else 0 := by
      intro u
      have hpow_m : ∀ m : ℕ, (ζ m) ^ u =
          Complex.exp (I * ((u : ℂ) * (Real.pi : ℂ) / (n : ℂ))) *
            (Complex.exp (I * (2 * (Real.pi : ℂ) * (u : ℂ) / (n : ℂ)))) ^ m := by
        intro m
        dsimp [ζ]; unfold multRoot
        rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
        congr 1; push_cast; ring
      simp_rw [hpow_m, ← Finset.mul_sum]
      by_cases hdvd : n ∣ u
      · rw [if_pos hdvd]
        obtain ⟨t, rfl⟩ := hdvd
        have hstep1 : Complex.exp (I * (2 * (Real.pi : ℂ) * ((n * t : ℕ) : ℂ) / (n : ℂ))) = 1 := by
          have hn_ne : (n : ℂ) ≠ 0 := by positivity
          rw [show I * (2 * (Real.pi : ℂ) * ((n * t : ℕ) : ℂ) / (n : ℂ)) =
            ((t : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * I) by push_cast; field_simp [hn_ne]]
          rw [Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow]
        have hstep2 : Complex.exp (I * (((n * t : ℕ) : ℂ) * (Real.pi : ℂ) / (n : ℂ))) = (-1 : ℂ) ^ t := by
          have hn_ne : (n : ℂ) ≠ 0 := by positivity
          rw [show I * (((n * t : ℕ) : ℂ) * (Real.pi : ℂ) / (n : ℂ)) =
            ((t : ℕ) : ℂ) * ((Real.pi : ℂ) * I) by push_cast; field_simp [hn_ne]]
          rw [Complex.exp_natCast_mul, Complex.exp_pi_mul_I]
        rw [hstep1, hstep2]
        simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        rw [Nat.mul_div_right t (Nat.succ_pos d)]
        have hn_ne : (n : ℂ) ≠ 0 := by positivity
        field_simp [hn_ne]
      · rw [if_neg hdvd]
        let ω : ℂ := Complex.exp (I * (2 * (Real.pi : ℂ) * (u : ℂ) / (n : ℂ)))
        have hωn : ω ^ n = 1 := by
          dsimp [ω]
          rw [← Complex.exp_natCast_mul]
          have hn_ne : (n : ℂ) ≠ 0 := by positivity
          rw [show (n : ℂ) * (I * (2 * (Real.pi : ℂ) * (u : ℂ) / (n : ℂ))) =
            ((u : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * I) by field_simp [hn_ne]]
          rw [Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow]
        have hωne1 : ω ≠ 1 := by
          intro h1
          have hrem : 0 < u % n ∧ u % n < n := ⟨Nat.pos_of_ne_zero (fun h0 => hdvd (Nat.dvd_of_mod_eq_zero h0)),
            Nat.mod_lt u (Nat.succ_pos d)⟩
          have hω_mod : ω = Complex.exp ((((2 * ((u % n : ℕ) : ℝ) * Real.pi / (n : ℝ)) : ℝ) : ℂ) * I) := by
            dsimp [ω]
            have hu_eq : u = n * (u / n) + u % n := (Nat.div_add_mod u n).symm
            have hn_ne : (n : ℂ) ≠ 0 := by positivity
            have harg_mod : I * (2 * (Real.pi : ℂ) * (u : ℂ) / (n : ℂ)) =
                ((u / n : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * I) +
                ((((2 * ((u % n : ℕ) : ℝ) * Real.pi / (n : ℝ)) : ℝ) : ℂ) * I) := by
              conv_lhs => rw [hu_eq]
              push_cast; field_simp [hn_ne]
            rw [harg_mod, Complex.exp_add, Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I,
              one_pow, one_mul]
          have hθ0 : 0 < 2 * ((u % n : ℕ) : ℝ) * Real.pi / (n : ℝ) := by
            have : (0 : ℝ) < ((u % n : ℕ) : ℝ) := by exact_mod_cast hrem.1
            positivity
          have hθ2 : 2 * ((u % n : ℕ) : ℝ) * Real.pi / (n : ℝ) < 2 * Real.pi := by
            rw [div_lt_iff₀ (by positivity)]
            have hlt : ((u % n : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hrem.2
            nlinarith [Real.pi_pos]
          rw [hω_mod] at h1
          exact exp_ofReal_mul_I_ne_one hθ0 hθ2 h1
        have hgeom0 : ∑ m ∈ Finset.range n, ω ^ m = 0 := by
          have h := geom_sum_mul ω n
          rw [hωn, sub_self] at h
          exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hωne1)
        change ((n : ℂ)⁻¹) * (Complex.exp _ * ∑ m ∈ Finset.range n, ω ^ m) = 0
        rw [hgeom0, mul_zero, mul_zero]
    -- Apply hfilt to every term of the series and pull back along t ↦ n * t
    have hterm_u : ∀ u : ℕ,
        ((n : ℂ)⁻¹) * ∑ m ∈ Finset.range n, (Nat.choose (u + d) d : ℂ) * (s : ℂ) ^ u * (ζ m) ^ u =
        if n ∣ u then (Nat.choose (u + d) d : ℂ) * (s : ℂ) ^ u * (-1 : ℂ) ^ (u / n) else 0 := by
      intro u
      rw [← Finset.mul_sum, mul_left_comm, hfilt u]
      split_ifs <;> ring
    simp_rw [hterm_u]
    rw [hL_cx]
    -- Match ∑'_{u : ℕ} (if n ∣ u then ... else 0) with ∑'_{t : ℕ} ... via injective map t ↦ n * t
    have hinj : Function.Injective (fun t : ℕ => n * t) := fun a b hab =>
      Nat.eq_of_mul_eq_mul_left (Nat.succ_pos d) hab
    have hsum_all : Summable (fun u : ℕ =>
        if n ∣ u then (Nat.choose (u + d) d : ℂ) * (s : ℂ) ^ u * (-1 : ℂ) ^ (u / n) else 0) := by
      refine Summable.of_norm ?_
      have hdom := (tsum_choose_mul_pow_complex d (w := (s : ℂ)) (by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]; exact hs1)).1.norm
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun u => ?_) hdom
      split_ifs
      · simp [norm_pow]
      · simp; positivity
    have hzero_out : ∀ u : ℕ, u ∉ Set.range (fun t : ℕ => n * t) →
        (if n ∣ u then (Nat.choose (u + d) d : ℂ) * (s : ℂ) ^ u * (-1 : ℂ) ^ (u / n) else 0) = 0 := by
      intro u hu
      have hndvd : ¬ n ∣ u := fun ⟨t, ht⟩ => hu ⟨t, ht.symm⟩
      rw [if_neg hndvd]
    have hpull := (Function.Injective.hasSum_iff hinj hzero_out).mpr hsum_all.hasSum
    rw [← hpull.tsum_eq]
    congr 1; ext t
    simp only [Function.comp_apply, dvd_mul_right, ↓reduceIte]
    rw [Nat.mul_div_cancel_left t (Nat.succ_pos d)]
    unfold L_T
    change (Nat.choose (n * t + d) d : ℂ) * (-(s : ℂ) ^ n) ^ t =
      (Nat.choose (n * t + d) d : ℂ) * (s : ℂ) ^ (n * t) * (-1 : ℂ) ^ t
    rw [show (-(s : ℂ) ^ n) ^ t = (-1 : ℂ) ^ t * ((s : ℂ) ^ n) ^ t by
      rw [show -(s : ℂ) ^ n = (-1 : ℂ) * (s : ℂ) ^ n by ring, mul_pow], ← pow_mul]
    ring
  -- Extend from [0, 1) to r = 1 by continuity!
  rcases lt_or_eq_of_le hr1 with hr_lt | rfl
  · exact hlt1 r hr0 hr_lt
  · -- Both sides are continuous at r = 1, and agree on (0, 1)
    let LHS : ℝ → ℂ := fun s => (((hStar_T d).eval (-(s ^ n)) / (1 + s ^ n) ^ n : ℝ) : ℂ)
    let RHS : ℝ → ℂ := fun s => ((n : ℂ)⁻¹) * ∑ m ∈ Finset.range n, (1 - (s : ℂ) * ζ m)⁻¹ ^ n
    have hLHS_cont : ContinuousAt LHS 1 := by
      have hden : (1 + (1 : ℝ) ^ n) ^ n ≠ 0 := by positivity
      have hnum : ContinuousAt (fun s : ℝ => (hStar_T d).eval (-(s ^ n))) 1 :=
        (hStar_T d).continuous.continuousAt.comp (continuous_id.pow n).neg.continuousAt
      have hden_c : ContinuousAt (fun s : ℝ => (1 + s ^ n) ^ n) 1 :=
        ((continuous_const.add (continuous_id.pow n)).pow n).continuousAt
      exact Complex.continuous_ofReal.continuousAt.comp (hnum.div hden_c hden)
    have hRHS_cont : ContinuousAt RHS 1 := by
      change Tendsto RHS (𝓝 1) (𝓝 (RHS 1))
      refine Tendsto.const_mul ((n : ℂ)⁻¹) (tendsto_finset_sum_aux (fun m hm => ?_))
      have hne : 1 - (1 : ℂ) * ζ m ≠ 0 := by
        rw [one_mul]; exact sub_ne_zero.mpr (hζ_ne1 m hm).symm
      have hc : ContinuousAt (fun s : ℝ => (1 - (s : ℂ) * ζ m)⁻¹ ^ n) 1 :=
        ((ContinuousAt.inv₀ ((continuous_const.sub
          (Complex.continuous_ofReal.mul continuous_const)).continuousAt) hne).pow n)
      exact hc.tendsto
    have heq_lt : LHS =ᶠ[𝓝[<] (1 : ℝ)] RHS := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
      exact hlt1 s hs.1.le hs.2
    exact tendsto_nhds_unique
      ((hLHS_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' heq_lt)
      (hRHS_cont.tendsto.mono_left nhdsWithin_le_nhds)

end StellatedTower.Ehrhart

