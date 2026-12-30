import StellatedTower.EhrhartDefs
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# StellatedTower.EhrhartGeometry — Theorem 1 (Geometry, Integrality, Reflexivity, Palindromicity, and Palindromic IVT)

Fully self-contained proofs for ALL dimensions `d ≥ 1`:
  1. Full dimension (`dim Q_d = d`) and integrality of every extreme point of `Q_d`.
  2. Exact lattice-point counts `card (T_lattice d t) = L_T d t`,
     `card (Q_lattice d t) = L_Q_int d t`, `card (Sigma_lattice d t) = L_Sigma_int d t`.
  3. Exact interior lattice-point bijections `y = x - 1` proving reflexivity of
     both `T_+^(d)` and `Q_d`.
  4. Polynomial Ehrhart-Macdonald reciprocity and palindromicity of `h*(T_d)`,
     `h*(Q_d)`, `h*(Σ_d)`, `h*(R_d)`, and `h*_λ` for all `d ≥ 1`.
  5. Palindromic IVT reduction: alternating signs on `⌊d/2⌋ + 1` points in `[-1, 0]`
     implies `d` distinct strictly negative real roots AND strict `γ`-positivity.
-/

namespace StellatedTower.Ehrhart

open scoped BigOperators
open Polynomial

/-! ## 1. Full Dimension and Extreme-Point Integrality of `Q_d` -/

/-- The barycenter `1 = (1, ..., 1)` lies in `Q_d`, and every perturbation `1 + v`
with `∑ v_i = 0` and `‖v‖_∞ ≤ 1` lies in `Q_d`. Hence `Q_d` contains a full-dimensional
`d`-ball inside the ambient hyperplane `∑ x_i = d + 1`. -/
theorem Q_poly_full_dim (d : ℕ) :
    (fun _ : Fin (d + 1) => (1 : ℝ)) ∈ Q_poly d ∧
    Q_poly d ⊆ hyperplane d ∧
    ∀ v : Fin (d + 1) → ℝ,
      (∑ i, v i = 0) → (∀ i, |v i| ≤ 1) → (fun i => 1 + v i) ∈ Q_poly d := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · exact ⟨fun _ => by norm_num, by simp⟩
    · exact ⟨fun _ => by norm_num, by simp⟩
  · intro x hx
    exact hx.1.2
  · intro v hv_sum hv_abs
    have hsum : ∑ i : Fin (d + 1), (1 + v i) = (d + 1 : ℝ) := by
      rw [Finset.sum_add_distrib, hv_sum, add_zero]
      simp
    refine ⟨⟨fun i => ?_, hsum⟩, ⟨fun i => ?_, hsum⟩⟩
    · have := (abs_le.mp (hv_abs i)).1; linarith
    · have := (abs_le.mp (hv_abs i)).2; linarith

/-- Any point of `Q_d` with two distinct coordinates strictly inside `(0, 2)` is NOT
an extreme point of `Q_d`. -/
private lemma Q_poly_extreme_at_most_one_open {d : ℕ} {x : Fin (d + 1) → ℝ}
    (hx : x ∈ (Q_poly d).extremePoints ℝ) {a b : Fin (d + 1)} (hab : a ≠ b)
    (ha0 : 0 < x a) (ha2 : x a < 2) (hb0 : 0 < x b) (hb2 : x b < 2) : False := by
  have hxQ : x ∈ Q_poly d := hx.1
  let ε : ℝ := min (min (x a) (2 - x a)) (min (x b) (2 - x b)) / 2
  have hε_pos : 0 < ε := by
    dsimp [ε]
    have : 0 < min (min (x a) (2 - x a)) (min (x b) (2 - x b)) :=
      lt_min (lt_min ha0 (by linarith)) (lt_min hb0 (by linarith))
    linarith
  have hε_a0 : ε ≤ x a := by
    dsimp [ε]
    have h1 : min (min (x a) (2 - x a)) (min (x b) (2 - x b)) ≤ x a :=
      le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have hε_a2 : ε ≤ 2 - x a := by
    dsimp [ε]
    have h1 : min (min (x a) (2 - x a)) (min (x b) (2 - x b)) ≤ 2 - x a :=
      le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  have hε_b0 : ε ≤ x b := by
    dsimp [ε]
    have h1 : min (min (x a) (2 - x a)) (min (x b) (2 - x b)) ≤ x b :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hε_b2 : ε ≤ 2 - x b := by
    dsimp [ε]
    have h1 : min (min (x a) (2 - x a)) (min (x b) (2 - x b)) ≤ 2 - x b :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  let δ : Fin (d + 1) → ℝ := fun i => if i = a then ε else if i = b then -ε else 0
  let y : Fin (d + 1) → ℝ := fun i => x i + δ i
  let z : Fin (d + 1) → ℝ := fun i => x i - δ i
  have hδ_sum : ∑ i : Fin (d + 1), δ i = 0 := by
    have h1 : ∑ i : Fin (d + 1), δ i =
        (∑ i : Fin (d + 1), if i = a then ε else 0) +
        (∑ i : Fin (d + 1), if i = b then -ε else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      dsimp [δ]
      by_cases hia : i = a
      · subst hia; simp [hab]
      · by_cases hib : i = b
        · subst hib; simp [hia]
        · simp [hia, hib]
    rw [h1]
    simp
  have hyQ : y ∈ Q_poly d := by
    have hsum : ∑ i, y i = (d + 1 : ℝ) := by
      dsimp [y]; rw [Finset.sum_add_distrib, hxQ.1.2, hδ_sum, add_zero]
    refine ⟨⟨fun i => ?_, hsum⟩, ⟨fun i => ?_, hsum⟩⟩
    · dsimp [y, δ]
      split_ifs with h1 h2
      · subst h1; linarith
      · subst h2; linarith
      · linarith [hxQ.1.1 i]
    · dsimp [y, δ]
      split_ifs with h1 h2
      · subst h1; linarith
      · subst h2; linarith
      · linarith [hxQ.2.1 i]
  have hzQ : z ∈ Q_poly d := by
    have hsum : ∑ i, z i = (d + 1 : ℝ) := by
      dsimp [z]; rw [Finset.sum_sub_distrib, hxQ.1.2, hδ_sum, sub_zero]
    refine ⟨⟨fun i => ?_, hsum⟩, ⟨fun i => ?_, hsum⟩⟩
    · dsimp [z, δ]
      split_ifs with h1 h2
      · subst h1; linarith
      · subst h2; linarith
      · linarith [hxQ.1.1 i]
    · dsimp [z, δ]
      split_ifs with h1 h2
      · subst h1; linarith
      · subst h2; linarith
      · linarith [hxQ.2.1 i]
  have hseg : x ∈ openSegment ℝ y z := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    dsimp [y, z]
    ring
  have hxy : y = x := hx.2 hyQ hzQ hseg
  have := congrFun hxy a
  dsimp [y, δ] at this
  simp at this
  linarith

/-- Every extreme point (vertex) of `Q_d` is an integral lattice point in `{0, 1, 2}^{d+1}`,
with at most one coordinate equal to `1` (none when `d` is odd, exactly one when `d` is even). -/
theorem Q_poly_extreme_integral (d : ℕ) {x : Fin (d + 1) → ℝ}
    (hx : x ∈ (Q_poly d).extremePoints ℝ) :
    (∀ i, x i = 0 ∨ x i = 1 ∨ x i = 2) ∧
    (∀ i, ∃ n : ℤ, x i = (n : ℝ)) := by
  have hxQ : x ∈ Q_poly d := hx.1
  have hcoord : ∀ i, x i = 0 ∨ x i = 1 ∨ x i = 2 := by
    intro i
    have h0 : 0 ≤ x i := hxQ.1.1 i
    have h2 : x i ≤ 2 := hxQ.2.1 i
    by_cases hi0 : x i = 0
    · exact Or.inl hi0
    by_cases hi2 : x i = 2
    · exact Or.inr (Or.inr hi2)
    have h0lt : 0 < x i := lt_of_le_of_ne h0 (Ne.symm hi0)
    have hlt2 : x i < 2 := lt_of_le_of_ne h2 hi2
    have hother : ∀ j : Fin (d + 1), j ≠ i → x j = 0 ∨ x j = 2 := by
      intro j hji
      by_contra hnot
      push_neg at hnot
      have hj0 : 0 < x j := lt_of_le_of_ne (hxQ.1.1 j) (Ne.symm hnot.1)
      have hj2 : x j < 2 := lt_of_le_of_ne (hxQ.2.1 j) hnot.2
      exact Q_poly_extreme_at_most_one_open hx hji.symm h0lt hlt2 hj0 hj2
    let twos : Finset (Fin (d + 1)) := (Finset.univ.erase i).filter (fun j => x j = 2)
    have hsum_erase : ∑ j ∈ Finset.univ.erase i, x j = (2 : ℝ) * (twos.card : ℝ) := by
      have hsplit : ∑ j ∈ Finset.univ.erase i, x j =
          ∑ j ∈ Finset.univ.erase i, if x j = 2 then (2 : ℝ) else 0 := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        rcases hother j (Finset.ne_of_mem_erase hj) with h0j | h2j
        · simp [h0j]
        · simp [h2j]
      rw [hsplit, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
      simp [twos, mul_comm]
    have htot : x i + ∑ j ∈ Finset.univ.erase i, x j = (d + 1 : ℝ) := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      exact hxQ.1.2
    rw [hsum_erase] at htot
    let m : ℤ := (d : ℤ) + 1 - 2 * (twos.card : ℤ)
    have hxi_int : x i = (m : ℝ) := by
      dsimp [m]; push_cast; linarith
    have hgt : (0 : ℤ) < m := by
      have : ((0 : ℤ) : ℝ) < (m : ℝ) := by rw [← hxi_int]; simpa using h0lt
      exact_mod_cast this
    have hlt : m < 2 := by
      have : (m : ℝ) < ((2 : ℤ) : ℝ) := by rw [← hxi_int]; simpa using hlt2
      exact_mod_cast this
    have heq1 : m = 1 := by omega
    right; left
    rw [hxi_int, heq1]
    simp
  refine ⟨hcoord, fun i => ?_⟩
  rcases hcoord i with h | h | h
  · exact ⟨0, by simp [h]⟩
  · exact ⟨1, by simp [h]⟩
  · exact ⟨2, by simp [h]⟩

/-! ## 2. Exact Lattice-Point Counts and Interior Bijections (Reflexivity) -/

/-- Compositions of `n` into `d + 1` nonnegative integer parts. -/
def simplexComps (d n : ℕ) : Finset (Fin (d + 1) → ℕ) :=
  (Fintype.piFinset (fun _ : Fin (d + 1) => Finset.range (n + 1))).filter
    (fun x => ∑ i, x i = n)

lemma mem_simplexComps {d n : ℕ} {x : Fin (d + 1) → ℕ} :
    x ∈ simplexComps d n ↔ ∑ i, x i = n := by
  simp only [simplexComps, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum i
  have hle : x i ≤ ∑ j, x j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Hockey-stick identity `∑_{k=0}^n C(k + d, d) = C(n + d + 1, d + 1)`. -/
private lemma sum_range_choose_add (d n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Nat.choose (k + d) d = Nat.choose (n + d + 1) (d + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h2 : m + 1 + d = m + d + 1 := by omega
    rw [h2]
    conv_rhs => rw [Nat.choose_succ_succ]
    exact Nat.add_comm _ _

/-- Stars-and-bars: `|simplexComps d n| = C(n + d, d)`. -/
theorem simplexComps_card (d n : ℕ) :
    (simplexComps d n).card = Nat.choose (n + d) d := by
  induction d generalizing n with
  | zero =>
    have hset : simplexComps 0 n = {fun _ => n} := by
      ext x
      simp only [mem_simplexComps, Finset.mem_singleton]
      constructor
      · intro h
        ext i
        have hi : i = 0 := by ext; have := i.2; omega
        subst hi
        simpa using h
      · intro h
        subst h
        simp
    rw [hset, Finset.card_singleton]
    simp
  | succ d ih =>
    have hbij : (simplexComps (d + 1) n).card =
        ∑ k ∈ Finset.range (n + 1), (simplexComps d (n - k)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun x _ => ⟨x (Fin.last (d + 1)), Fin.init x⟩) ?_ ?_ ?_
      · intro x hx
        rw [mem_simplexComps] at hx
        rw [Fin.sum_univ_castSucc] at hx
        simp only [Finset.mem_sigma, Finset.mem_range, mem_simplexComps]
        have hinit_sum : ∑ i : Fin (d + 1), Fin.init x i = ∑ i : Fin (d + 1), x i.castSucc := rfl
        rw [hinit_sum]
        refine ⟨by omega, by omega⟩
      · intro x₁ _ x₂ _ heq
        simp only [Sigma.mk.inj_iff] at heq
        rcases heq with ⟨hlast, hinit⟩
        have hinit' : Fin.init x₁ = Fin.init x₂ := eq_of_heq hinit
        ext i
        refine Fin.lastCases hlast (fun j => ?_) i
        have := congrFun hinit' j
        simpa [Fin.init] using this
      · intro ⟨k, y⟩ hky
        simp only [Finset.mem_sigma, Finset.mem_range, mem_simplexComps] at hky
        refine ⟨Fin.snoc y k, ?_, ?_⟩
        · rw [mem_simplexComps, Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, hky.2]
          omega
        · simp [Fin.snoc_last, Fin.init_snoc]
    rw [hbij]
    simp_rw [ih]
    have hrev : ∑ k ∈ Finset.range (n + 1), Nat.choose (n - k + d) d =
        ∑ m ∈ Finset.range (n + 1), Nat.choose (m + d) d := by
      refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_range] at ha hb; omega
      · intro m hm; simp only [Finset.mem_range] at hm
        exact ⟨n - m, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hrev, sum_range_choose_add, Nat.add_assoc]

/-- Exact lattice-point cardinality of `t • T_+^(d)`. -/
theorem T_lattice_card (d t : ℕ) : (T_lattice d t).card = L_T d t := by
  change (simplexComps d ((d + 1) * t)).card = Nat.choose ((d + 1) * t + d) d
  exact simplexComps_card d ((d + 1) * t)

/-- Exact lattice-point cardinality of `t • Q_d` via inclusion-exclusion. -/
theorem Q_lattice_card (d t : ℕ) : ((Q_lattice d t).card : ℤ) = L_Q_int d t := by
  have hind : ((Q_lattice d t).card : ℤ) =
      ∑ x ∈ T_lattice d t,
        ∏ i : Fin (d + 1), (1 + if 2 * t + 1 ≤ x i then (-1 : ℤ) else 0) := by
    rw [Q_lattice, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases h : ∀ i : Fin (d + 1), x i ≤ 2 * t
    · rw [if_pos h, Nat.cast_one]
      symm
      refine Finset.prod_eq_one (s := (Finset.univ : Finset (Fin (d + 1)))) (fun i _ => ?_)
      have hnot : ¬ (2 * t + 1 ≤ x i) := by have := h i; omega
      simp [hnot]
    · rw [if_neg h, Nat.cast_zero]
      push_neg at h
      rcases h with ⟨i₀, hi₀⟩
      symm
      refine Finset.prod_eq_zero (s := (Finset.univ : Finset (Fin (d + 1)))) (Finset.mem_univ i₀) ?_
      have hge : 2 * t + 1 ≤ x i₀ := by omega
      simp [hge]
  rw [hind]
  have hexp : ∀ x : Fin (d + 1) → ℕ,
      ∏ i : Fin (d + 1), (1 + if 2 * t + 1 ≤ x i then (-1 : ℤ) else 0) =
      ∑ S ∈ (Finset.univ : Finset (Fin (d + 1))).powerset,
        ∏ i ∈ S, (if 2 * t + 1 ≤ x i then (-1 : ℤ) else 0) := fun x => by
    rw [Finset.prod_one_add]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ S : Finset (Fin (d + 1)),
      ∑ x ∈ T_lattice d t, ∏ i ∈ S, (if 2 * t + 1 ≤ x i then (-1 : ℤ) else 0) =
      ((-1 : ℤ) ^ S.card) *
        if S.card * (2 * t + 1) ≤ (d + 1) * t then
          (Nat.choose ((d + 1) * t - S.card * (2 * t + 1) + d) d : ℤ)
        else 0 := by
    intro S
    have hfilt : ∑ x ∈ T_lattice d t, ∏ i ∈ S, (if 2 * t + 1 ≤ x i then (-1 : ℤ) else 0) =
        ((-1 : ℤ) ^ S.card) *
          (((T_lattice d t).filter (fun x => ∀ i ∈ S, 2 * t + 1 ≤ x i)).card : ℤ) := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hS : ∀ i ∈ S, 2 * t + 1 ≤ x i
      · rw [if_pos hS, Nat.cast_one, mul_one]
        calc ∏ i ∈ S, (if 2 * t + 1 ≤ x i then (-1 : ℤ) else 0)
            = ∏ _i ∈ S, (-1 : ℤ) := Finset.prod_congr rfl (fun i hi => by rw [if_pos (hS i hi)])
          _ = (-1 : ℤ) ^ S.card := by simp
      · rw [if_neg hS, Nat.cast_zero, mul_zero]
        push_neg at hS
        rcases hS with ⟨i₀, hi₀S, hi₀lt⟩
        refine Finset.prod_eq_zero hi₀S ?_
        have : ¬ (2 * t + 1 ≤ x i₀) := by omega
        rw [if_neg this]
    rw [hfilt]
    congr 1
    by_cases hle : S.card * (2 * t + 1) ≤ (d + 1) * t
    · simp only [hle, ↓reduceIte]
      have hcard : ((T_lattice d t).filter (fun x => ∀ i ∈ S, 2 * t + 1 ≤ x i)).card =
          (simplexComps d ((d + 1) * t - S.card * (2 * t + 1))).card := by
        refine Finset.card_bij
          (fun x _ => fun i => if i ∈ S then x i - (2 * t + 1) else x i) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter] at hx
          have hxsum : ∑ i, x i = (d + 1) * t := mem_simplexComps.mp hx.1
          rw [mem_simplexComps]
          have hadd : (∑ i : Fin (d + 1), if i ∈ S then x i - (2 * t + 1) else x i) +
              S.card * (2 * t + 1) = ∑ i, x i := by
            have hsc : S.card * (2 * t + 1) = ∑ i : Fin (d + 1), if i ∈ S then 2 * t + 1 else 0 := by
              simp [Finset.sum_ite, Finset.filter_mem_eq_inter]
            rw [hsc, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            by_cases hi : i ∈ S
            · simp only [hi, ↓reduceIte]; have := hx.2 i hi; omega
            · simp [hi]
          omega
        · intro x₁ hx₁ x₂ hx₂ heq
          simp only [Finset.mem_filter] at hx₁ hx₂
          ext i
          have hi := congrFun heq i
          by_cases hiS : i ∈ S
          · simp only [hiS, ↓reduceIte] at hi
            have h1 := hx₁.2 i hiS; have h2 := hx₂.2 i hiS; omega
          · simpa [hiS] using hi
        · intro y hy
          rw [mem_simplexComps] at hy
          refine ⟨fun i => if i ∈ S then y i + (2 * t + 1) else y i, ?_, ?_⟩
          · simp only [Finset.mem_filter]
            refine ⟨?_, fun i hi => by simp [hi]⟩
            change (fun i => if i ∈ S then y i + (2 * t + 1) else y i) ∈
              simplexComps d ((d + 1) * t)
            rw [mem_simplexComps]
            have hsplit : ∑ i : Fin (d + 1), (if i ∈ S then y i + (2 * t + 1) else y i) =
                (∑ i, y i) + ∑ i : Fin (d + 1), if i ∈ S then 2 * t + 1 else 0 := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl (fun i _ => by split_ifs <;> omega)
            rw [hsplit, hy]
            have hsc : ∑ i : Fin (d + 1), (if i ∈ S then 2 * t + 1 else 0) = S.card * (2 * t + 1) := by
              simp [Finset.sum_ite, Finset.filter_mem_eq_inter]
            rw [hsc]; omega
          · ext i; by_cases hi : i ∈ S <;> simp [hi]
      rw [hcard, simplexComps_card]
    · simp only [hle, ↓reduceIte]
      have hemp : (T_lattice d t).filter (fun x => ∀ i ∈ S, 2 * t + 1 ≤ x i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hx hS
        have hxsum : ∑ i, x i = (d + 1) * t := mem_simplexComps.mp hx
        have hge : S.card * (2 * t + 1) ≤ ∑ i, x i := by
          calc S.card * (2 * t + 1)
              = ∑ _i ∈ S, (2 * t + 1) := by simp
            _ ≤ ∑ i ∈ S, x i := Finset.sum_le_sum (fun i hi => hS i hi)
            _ ≤ ∑ i ∈ Finset.univ, x i :=
                Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        omega
      rw [hemp, Finset.card_empty, Nat.cast_zero]
  simp_rw [hinner]
  have hgroup : ∑ S ∈ (Finset.univ : Finset (Fin (d + 1))).powerset,
      ((-1 : ℤ) ^ S.card) *
        (if S.card * (2 * t + 1) ≤ (d + 1) * t then
          (Nat.choose ((d + 1) * t - S.card * (2 * t + 1) + d) d : ℤ) else 0) =
      ∑ j ∈ Finset.range (d + 2),
        ((-1 : ℤ) ^ j) * (Nat.choose (d + 1) j : ℤ) *
          (if j * (2 * t + 1) ≤ (d + 1) * t then
            (Nat.choose ((d + 1) * t - j * (2 * t + 1) + d) d : ℤ) else 0) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := Finset.card)
      (t := Finset.range (d + 2))
      (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        have := Finset.card_le_univ S
        simpa [Fintype.card_fin] using this)))]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hfilt_eq :
        ((Finset.univ : Finset (Fin (d + 1))).powerset.filter (fun S => S.card = j)) =
        (Finset.univ : Finset (Fin (d + 1))).powersetCard j := by
      ext S; simp [Finset.mem_powersetCard]
    rw [hfilt_eq]
    have hconst : ∑ S ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard j,
        ((-1 : ℤ) ^ S.card) *
          (if S.card * (2 * t + 1) ≤ (d + 1) * t then
            (Nat.choose ((d + 1) * t - S.card * (2 * t + 1) + d) d : ℤ) else 0) =
        ∑ _S ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard j,
        ((-1 : ℤ) ^ j) *
          (if j * (2 * t + 1) ≤ (d + 1) * t then
            (Nat.choose ((d + 1) * t - j * (2 * t + 1) + d) d : ℤ) else 0) := by
      refine Finset.sum_congr rfl (fun S hS => ?_)
      rw [(Finset.mem_powersetCard.mp hS).2]
    rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    simp [mul_assoc, mul_left_comm]
  rw [hgroup, L_Q_int]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) (fun j hj hnot => ?_)
  simp only [Finset.mem_range] at hj hnot
  have hgt : (d + 1) * t < j * (2 * t + 1) := by
    have h2j : d + 1 ≤ 2 * j := by omega
    have hj1 : 1 ≤ j := by omega
    calc (d + 1) * t ≤ (2 * j) * t := Nat.mul_le_mul_right t h2j
      _ < (2 * j) * t + j := by omega
      _ = j * (2 * t + 1) := by ring
  have hnotle : ¬ (j * (2 * t + 1) ≤ (d + 1) * t) := by omega
  simp [hnotle]

/-- Exact lattice-point cardinality of the non-convex union `t • Σ_d`:
`|Σ_d(t) ∩ ℤ^{d+1}| = 2 L_T(d, t) - L_Q(d, t)`. -/
theorem Sigma_lattice_card (d t : ℕ) : ((Sigma_lattice d t).card : ℤ) = L_Sigma_int d t := by
  let B : ℤ := ((d + 1) * t : ℤ)
  let box : Finset (Fin (d + 1) → ℤ) :=
    Fintype.piFinset (fun _ : Fin (d + 1) => Finset.Icc (-B) B)
  let Spos : Finset (Fin (d + 1) → ℤ) :=
    box.filter (fun x => ∑ i, x i = B ∧ ∀ i, 0 ≤ x i)
  let Sneg : Finset (Fin (d + 1) → ℤ) :=
    box.filter (fun x => ∑ i, x i = B ∧ ∀ i, x i ≤ 2 * (t : ℤ))
  have hunion : Sigma_lattice d t = Spos ∪ Sneg := by
    ext x
    simp only [Sigma_lattice, Spos, Sneg, box, B, Finset.mem_union, Finset.mem_filter]
    tauto
  have hcard_pos : Spos.card = (T_lattice d t).card := by
    refine Finset.card_bij (fun x _ => fun i => (x i).toNat) ?_ ?_ ?_
    · intro x hx
      simp only [Spos, box, B, Finset.mem_filter] at hx
      change (fun i => (x i).toNat) ∈ simplexComps d ((d + 1) * t)
      rw [mem_simplexComps]
      have hcast : ((∑ i : Fin (d + 1), (x i).toNat : ℕ) : ℤ) = (((d + 1) * t : ℕ) : ℤ) := by
        rw [Nat.cast_sum]
        have h1 : ∑ i : Fin (d + 1), ((x i).toNat : ℤ) = ∑ i : Fin (d + 1), x i :=
          Finset.sum_congr rfl (fun i _ => Int.toNat_of_nonneg (hx.2.2 i))
        rw [h1, hx.2.1]; push_cast; ring
      exact_mod_cast hcast
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Spos, Finset.mem_filter] at hx₁ hx₂
      ext i
      have h1 := Int.toNat_of_nonneg (hx₁.2.2 i)
      have h2 := Int.toNat_of_nonneg (hx₂.2.2 i)
      have := congrFun heq i
      omega
    · intro y hy
      have hysum : ∑ i, y i = (d + 1) * t := mem_simplexComps.mp hy
      refine ⟨fun i => (y i : ℤ), ?_, by ext i; simp⟩
      simp only [Spos, box, B, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
      refine ⟨fun i => ?_, ?_, fun i => Int.natCast_nonneg _⟩
      · have hle : y i ≤ (d + 1) * t := by
          rw [← hysum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have hleZ : (y i : ℤ) ≤ ((d + 1 : ℕ) : ℤ) * (t : ℤ) := by exact_mod_cast hle
        push_cast at hleZ ⊢
        constructor <;> linarith [Int.natCast_nonneg (y i)]
      · have : ∑ i, (y i : ℤ) = (((d + 1) * t : ℕ) : ℤ) := by exact_mod_cast hysum
        push_cast at this ⊢; exact this
  have hcard_neg : Sneg.card = Spos.card := by
    refine Finset.card_bij (fun x _ => fun i => 2 * (t : ℤ) - x i) ?_ ?_ ?_
    · intro x hx
      simp only [Sneg, Spos, box, B, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
      have hsum : ∑ i : Fin (d + 1), (2 * (t : ℤ) - x i) = ((d + 1 : ℤ) * (t : ℤ)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hx.2.1]
        simp; ring
      refine ⟨fun i => ?_, hsum, fun i => by have := hx.2.2 i; omega⟩
      have h0 : 0 ≤ 2 * (t : ℤ) - x i := by have := hx.2.2 i; omega
      have hle : 2 * (t : ℤ) - x i ≤ ∑ j : Fin (d + 1), (2 * (t : ℤ) - x j) :=
        Finset.single_le_sum (f := fun j => 2 * (t : ℤ) - x j)
          (fun j _ => by have := hx.2.2 j; omega) (Finset.mem_univ i)
      rw [hsum] at hle
      constructor <;> linarith
    · intro x₁ _ x₂ _ heq
      ext i; have := congrFun heq i; omega
    · intro y hy
      simp only [Spos, Sneg, box, B, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hy ⊢
      have hsum : ∑ i : Fin (d + 1), (2 * (t : ℤ) - y i) = ((d + 1 : ℤ) * (t : ℤ)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hy.2.1]
        simp; ring
      refine ⟨fun i => 2 * (t : ℤ) - y i, ⟨fun i => ?_, hsum, fun i => by have := hy.2.2 i; linarith⟩, ?_⟩
      · have h1 := hy.1 i
        have h2 := hy.2.2 i
        have hle2 : 2 * (t : ℤ) ≤ ((d + 1 : ℤ) * (t : ℤ)) + y i := by
          by_cases hd : d = 0
          · subst hd
            have hi : i = 0 := by ext; have := i.2; omega
            subst hi
            have hy0 : y 0 = (t : ℤ) := by simpa using hy.2.1
            linarith
          · have : (1 : ℤ) ≤ (d : ℤ) := by omega
            have ht0 : (0 : ℤ) ≤ (t : ℤ) := Int.natCast_nonneg t
            nlinarith
        have hle1 : -((d + 1 : ℤ) * (t : ℤ)) ≤ 2 * (t : ℤ) - y i := by
          have h3 := h1.2
          have ht0 : (0 : ℤ) ≤ (t : ℤ) := Int.natCast_nonneg t
          linarith
        exact ⟨hle1, by linarith⟩
      · ext i; ring
  have hcard_inter : (Spos ∩ Sneg).card = (Q_lattice d t).card := by
    refine Finset.card_bij (fun x _ => fun i => (x i).toNat) ?_ ?_ ?_
    · intro x hx
      simp only [Spos, Sneg, box, B, Finset.mem_inter, Finset.mem_filter] at hx
      rw [Q_lattice, Finset.mem_filter]
      refine ⟨?_, fun i => ?_⟩
      · change (fun i => (x i).toNat) ∈ simplexComps d ((d + 1) * t)
        rw [mem_simplexComps]
        have hcast : ((∑ i : Fin (d + 1), (x i).toNat : ℕ) : ℤ) = (((d + 1) * t : ℕ) : ℤ) := by
          rw [Nat.cast_sum]
          have h1 : ∑ i : Fin (d + 1), ((x i).toNat : ℤ) = ∑ i : Fin (d + 1), x i :=
            Finset.sum_congr rfl (fun i _ => Int.toNat_of_nonneg (hx.1.2.2 i))
          rw [h1, hx.1.2.1]; push_cast; ring
        exact_mod_cast hcast
      · have h1 := hx.1.2.2 i; have h2 := hx.2.2.2 i
        have h3 := Int.toNat_of_nonneg h1
        dsimp; omega
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Spos, Finset.mem_inter, Finset.mem_filter] at hx₁ hx₂
      ext i
      have h1 := Int.toNat_of_nonneg (hx₁.1.2.2 i)
      have h2 := Int.toNat_of_nonneg (hx₂.1.2.2 i)
      have := congrFun heq i
      omega
    · intro y hy
      rw [Q_lattice, Finset.mem_filter] at hy
      have hysum : ∑ i, y i = (d + 1) * t := mem_simplexComps.mp hy.1
      refine ⟨fun i => (y i : ℤ), ?_, by ext i; simp⟩
      simp only [Spos, Sneg, box, B, Finset.mem_inter, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_Icc]
      have hbox : ∀ i, -(((d + 1 : ℤ) * (t : ℤ))) ≤ (y i : ℤ) ∧ (y i : ℤ) ≤ ((d + 1 : ℤ) * (t : ℤ)) := by
        intro i
        have hle : y i ≤ (d + 1) * t := by
          rw [← hysum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have hleZ : (y i : ℤ) ≤ ((d + 1 : ℕ) : ℤ) * (t : ℤ) := by exact_mod_cast hle
        push_cast at hleZ
        constructor <;> linarith [Int.natCast_nonneg (y i)]
      have hsumz : ∑ i, (y i : ℤ) = ((d + 1 : ℤ) * (t : ℤ)) := by
        have : ∑ i, (y i : ℤ) = (((d + 1) * t : ℕ) : ℤ) := by exact_mod_cast hysum
        push_cast at this; exact this
      exact ⟨⟨hbox, hsumz, fun i => Int.natCast_nonneg _⟩,
             ⟨hbox, hsumz, fun i => by have := hy.2 i; omega⟩⟩
  have hie : (Spos ∪ Sneg).card + (Spos ∩ Sneg).card = Spos.card + Sneg.card :=
    Finset.card_union_add_card_inter Spos Sneg
  rw [hunion, L_Sigma_int, ← Q_lattice_card, ← T_lattice_card]
  have h1 : ((Spos ∪ Sneg).card : ℤ) + ((Spos ∩ Sneg).card : ℤ) =
      (Spos.card : ℤ) + (Sneg.card : ℤ) := by exact_mod_cast hie
  rw [hcard_neg, hcard_pos, hcard_inter] at h1
  omega

/-- Reflexivity of `T_+^(d)`: explicit interior bijection `y = x - 1` gives
`|int(t · T_+^(d)) ∩ ℤ^{d+1}| = |(t - 1) · T_+^(d) ∩ ℤ^{d+1}|` for all `t ≥ 1`. -/
theorem T_interior_card (d t : ℕ) (ht : 1 ≤ t) :
    (T_interior d t).card = (T_lattice d (t - 1)).card := by
  refine Finset.card_bij (fun x _ => fun i => x i - 1) ?_ ?_ ?_
  · intro x hx
    rw [T_interior, Finset.mem_filter] at hx
    have hsum : ∑ i, x i = (d + 1) * t := mem_simplexComps.mp hx.1
    change (fun i => x i - 1) ∈ simplexComps d ((d + 1) * (t - 1))
    rw [mem_simplexComps]
    have hadd : (∑ i : Fin (d + 1), (x i - 1)) + (d + 1) = ∑ i, x i := by
      calc (∑ i : Fin (d + 1), (x i - 1)) + (d + 1)
          = (∑ i : Fin (d + 1), (x i - 1)) + ∑ _i : Fin (d + 1), 1 := by simp
        _ = ∑ i : Fin (d + 1), (x i - 1 + 1) := by rw [← Finset.sum_add_distrib]
        _ = ∑ i : Fin (d + 1), x i := Finset.sum_congr rfl (fun i _ => by have := hx.2 i; omega)
    have hmul : (d + 1) * (t - 1) + (d + 1) = (d + 1) * t := by
      cases t with
      | zero => omega
      | succ k => simp [Nat.mul_succ]
    omega
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [T_interior, Finset.mem_filter] at hx₁ hx₂
    ext i
    have h1 := hx₁.2 i; have h2 := hx₂.2 i; have := congrFun heq i; omega
  · intro y hy
    have hsum : ∑ i, y i = (d + 1) * (t - 1) := mem_simplexComps.mp hy
    refine ⟨fun i => y i + 1, ?_, by ext i; simp⟩
    rw [T_interior, Finset.mem_filter]
    refine ⟨?_, fun i => by dsimp; omega⟩
    change (fun i => y i + 1) ∈ simplexComps d ((d + 1) * t)
    rw [mem_simplexComps, Finset.sum_add_distrib, hsum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    cases t with
    | zero => omega
    | succ k => simp [Nat.mul_succ]

/-- Reflexivity of `Q_d`: explicit interior bijection `y = x - 1` gives
`|int(t · Q_d) ∩ ℤ^{d+1}| = |(t - 1) · Q_d ∩ ℤ^{d+1}|` for all `t ≥ 1`. -/
theorem Q_interior_card (d t : ℕ) (ht : 1 ≤ t) :
    (Q_interior d t).card = (Q_lattice d (t - 1)).card := by
  refine Finset.card_bij (fun x _ => fun i => x i - 1) ?_ ?_ ?_
  · intro x hx
    rw [Q_interior, Finset.mem_filter] at hx
    have hsum : ∑ i, x i = (d + 1) * t := mem_simplexComps.mp hx.1
    rw [Q_lattice, Finset.mem_filter]
    refine ⟨?_, fun i => by have := hx.2 i; dsimp; omega⟩
    change (fun i => x i - 1) ∈ simplexComps d ((d + 1) * (t - 1))
    rw [mem_simplexComps]
    have hadd : (∑ i : Fin (d + 1), (x i - 1)) + (d + 1) = ∑ i, x i := by
      calc (∑ i : Fin (d + 1), (x i - 1)) + (d + 1)
          = (∑ i : Fin (d + 1), (x i - 1)) + ∑ _i : Fin (d + 1), 1 := by simp
        _ = ∑ i : Fin (d + 1), (x i - 1 + 1) := by rw [← Finset.sum_add_distrib]
        _ = ∑ i : Fin (d + 1), x i := Finset.sum_congr rfl (fun i _ => by have := (hx.2 i).1; omega)
    have hmul : (d + 1) * (t - 1) + (d + 1) = (d + 1) * t := by
      cases t with
      | zero => omega
      | succ k => simp [Nat.mul_succ]
    omega
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [Q_interior, Finset.mem_filter] at hx₁ hx₂
    ext i
    have h1 := (hx₁.2 i).1; have h2 := (hx₂.2 i).1; have := congrFun heq i; omega
  · intro y hy
    rw [Q_lattice, Finset.mem_filter] at hy
    have hsum : ∑ i, y i = (d + 1) * (t - 1) := mem_simplexComps.mp hy.1
    refine ⟨fun i => y i + 1, ?_, by ext i; simp⟩
    rw [Q_interior, Finset.mem_filter]
    refine ⟨?_, fun i => by have := hy.2 i; dsimp; omega⟩
    change (fun i => y i + 1) ∈ simplexComps d ((d + 1) * t)
    rw [mem_simplexComps, Finset.sum_add_distrib, hsum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    cases t with
    | zero => omega
    | succ k => simp [Nat.mul_succ]

/-! ## 3. Ehrhart Polynomial Identities, Reciprocity, and Palindromicity -/

lemma risingBinomPoly_eval (d : ℕ) (x : ℝ) :
    (risingBinomPoly d).eval x =
      (Nat.factorial d : ℝ)⁻¹ * ∏ r ∈ Finset.range d, (x + ((r + 1 : ℕ) : ℝ)) := by
  unfold risingBinomPoly
  rw [eval_mul, eval_C]
  congr 1
  rw [← Polynomial.coe_evalRingHom, map_prod]
  simp

private lemma prod_range_add_succ_eq_descFactorial (n d : ℕ) :
    ∏ r ∈ Finset.range d, (n + (r + 1)) = Nat.descFactorial (n + d) d := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    have h1 : n + (k + 1) = (n + k) + 1 := by omega
    rw [h1, Nat.succ_descFactorial_succ, mul_comm]

lemma risingBinomPoly_eval_nat (d n : ℕ) :
    (risingBinomPoly d).eval (n : ℝ) = (Nat.choose (n + d) d : ℝ) := by
  rw [risingBinomPoly_eval]
  have hfac : (Nat.factorial d : ℝ) ≠ 0 := by positivity
  rw [inv_mul_eq_iff_eq_mul₀ hfac]
  have hprod : ∏ r ∈ Finset.range d, ((n : ℝ) + ((r + 1 : ℕ) : ℝ)) =
      ((∏ r ∈ Finset.range d, (n + (r + 1)) : ℕ) : ℝ) := by
    push_cast; rfl
  rw [hprod]
  norm_cast
  rw [prod_range_add_succ_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]

lemma risingBinomPoly_eval_neg_nat {d m : ℕ} (hm : m < d) :
    (risingBinomPoly d).eval (-((m + 1 : ℕ) : ℝ)) = 0 := by
  rw [risingBinomPoly_eval]
  have h0 : ∏ r ∈ Finset.range d, (-((m + 1 : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr hm) (by ring)
  rw [h0, mul_zero]

lemma risingBinomPoly_natDegree_le (d : ℕ) : (risingBinomPoly d).natDegree ≤ d := by
  unfold risingBinomPoly
  calc (Polynomial.C ((Nat.factorial d : ℝ)⁻¹) *
        ∏ r ∈ Finset.range d, (Polynomial.X + Polynomial.C ((r + 1 : ℕ) : ℝ))).natDegree
      ≤ (Polynomial.C ((Nat.factorial d : ℝ)⁻¹)).natDegree +
        (∏ r ∈ Finset.range d, (Polynomial.X + Polynomial.C ((r + 1 : ℕ) : ℝ))).natDegree :=
        natDegree_mul_le
    _ ≤ 0 + ∑ r ∈ Finset.range d, (Polynomial.X + Polynomial.C ((r + 1 : ℕ) : ℝ)).natDegree := by
        rw [natDegree_C]
        exact Nat.add_le_add_left (Polynomial.natDegree_prod_le _ _) 0
    _ ≤ 0 + ∑ _r ∈ Finset.range d, 1 := by
        refine Nat.add_le_add_left (Finset.sum_le_sum (fun r _ => ?_)) 0
        exact le_trans (natDegree_add_le _ _) (by simp)
    _ = d := by simp

lemma risingBinomPoly_reciprocity (d : ℕ) (x : ℝ) :
    (risingBinomPoly d).eval (-x - (d : ℝ) - 1) = (-1 : ℝ) ^ d * (risingBinomPoly d).eval x := by
  rw [risingBinomPoly_eval, risingBinomPoly_eval]
  have hprod : ∏ r ∈ Finset.range d, (-x - (d : ℝ) - 1 + ((r + 1 : ℕ) : ℝ)) =
      (-1 : ℝ) ^ d * ∏ r ∈ Finset.range d, (x + ((r + 1 : ℕ) : ℝ)) := by
    have hneg : ∏ r ∈ Finset.range d, (-x - (d : ℝ) - 1 + ((r + 1 : ℕ) : ℝ)) =
        ∏ r ∈ Finset.range d, ((-1 : ℝ) * (x + ((d - 1 - r + 1 : ℕ) : ℝ))) := by
      refine Finset.prod_congr rfl (fun r hr => ?_)
      have hlt : r < d := Finset.mem_range.mp hr
      have hcast : ((d - 1 - r + 1 : ℕ) : ℝ) = (d : ℝ) - (r : ℝ) := by
        have : d - 1 - r + 1 = d - r := by omega
        rw [this, Nat.cast_sub (le_of_lt hlt)]
      rw [hcast]
      push_cast; ring
    rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    refine Finset.prod_bij (fun r _ => d - 1 - r) ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_range] at hr ⊢; omega
    · intro a ha b hb hab; simp only [Finset.mem_range] at ha hb; omega
    · intro s hs; simp only [Finset.mem_range] at hs
      exact ⟨d - 1 - s, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  rw [hprod]; ring

theorem ehrhartPoly_T_eval_nat (d t : ℕ) :
    (ehrhartPoly_T d).eval (t : ℝ) = (L_T d t : ℝ) := by
  rw [ehrhartPoly_T, Polynomial.eval_comp, eval_mul, eval_C, eval_X]
  have hcast : ((d + 1 : ℕ) : ℝ) * (t : ℝ) = (((d + 1) * t : ℕ) : ℝ) := by push_cast; ring
  rw [hcast, risingBinomPoly_eval_nat, L_T]

theorem ehrhartPoly_Q_eval_nat (d t : ℕ) :
    (ehrhartPoly_Q d).eval (t : ℝ) = (L_Q_int d t : ℝ) := by
  rw [ehrhartPoly_Q, L_Q_int, ← Polynomial.coe_evalRingHom, map_sum]
  push_cast
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hjle : j ≤ d / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [Polynomial.coe_evalRingHom, eval_mul, eval_C, eval_comp, eval_sub, eval_X]
  congr 1
  by_cases hle : j * (2 * t + 1) ≤ (d + 1) * t
  · simp only [hle, ↓reduceIte]
    have hcast : ((d + 1 - 2 * j : ℕ) : ℝ) * (t : ℝ) - (j : ℝ) =
        (((d + 1) * t - j * (2 * t + 1) : ℕ) : ℝ) := by
      have h2j : 2 * j ≤ d + 1 := by omega
      rw [Nat.cast_sub hle, Nat.cast_sub h2j]
      push_cast; ring
    rw [hcast, risingBinomPoly_eval_nat]
  · simp only [hle, ↓reduceIte, Int.cast_zero]
    have hgt : (d + 1) * t < j * (2 * t + 1) := by omega
    let m : ℕ := j * (2 * t + 1) - (d + 1) * t - 1
    have hm_lt : m < d := by
      have h1 : j * (2 * t + 1) - (d + 1) * t ≤ j := by
        have h2j : 2 * j ≤ d + 1 := by omega
        have : 2 * j * t ≤ (d + 1) * t := Nat.mul_le_mul_right t h2j
        have : j * (2 * t + 1) = 2 * j * t + j := by ring
        omega
      have : j ≤ d := by omega
      omega
    have hcast : ((d + 1 - 2 * j : ℕ) : ℝ) * (t : ℝ) - (j : ℝ) = -((m + 1 : ℕ) : ℝ) := by
      have h2j : 2 * j ≤ d + 1 := by omega
      have hm1 : m + 1 = j * (2 * t + 1) - (d + 1) * t := by omega
      rw [hm1, Nat.cast_sub (le_of_lt hgt), Nat.cast_sub h2j]
      push_cast; ring
    rw [hcast, risingBinomPoly_eval_neg_nat hm_lt]

theorem ehrhartPoly_Sigma_eval_nat (d t : ℕ) :
    (ehrhartPoly_Sigma d).eval (t : ℝ) = (L_Sigma_int d t : ℝ) := by
  rw [ehrhartPoly_Sigma, L_Sigma_int]
  simp [ehrhartPoly_T_eval_nat, ehrhartPoly_Q_eval_nat]

theorem ehrhartPoly_T_natDegree_le (d : ℕ) : (ehrhartPoly_T d).natDegree ≤ d := by
  rw [ehrhartPoly_T]
  calc ((risingBinomPoly d).comp (Polynomial.C ((d + 1 : ℕ) : ℝ) * Polynomial.X)).natDegree
      ≤ (risingBinomPoly d).natDegree * (Polynomial.C ((d + 1 : ℕ) : ℝ) * Polynomial.X).natDegree :=
        natDegree_comp_le
    _ ≤ d * 1 := Nat.mul_le_mul (risingBinomPoly_natDegree_le d)
        (le_trans natDegree_mul_le (by simp))
    _ = d := mul_one d

theorem ehrhartPoly_Q_natDegree_le (d : ℕ) : (ehrhartPoly_Q d).natDegree ≤ d := by
  rw [ehrhartPoly_Q]
  refine natDegree_sum_le_of_forall_le _ _ (fun j _ => ?_)
  calc (Polynomial.C (((-1 : ℝ) ^ j) * (Nat.choose (d + 1) j : ℝ)) *
        (risingBinomPoly d).comp
          (Polynomial.C (((d + 1 - 2 * j : ℕ) : ℝ)) * Polynomial.X - Polynomial.C (j : ℝ))).natDegree
      ≤ (Polynomial.C _).natDegree +
        ((risingBinomPoly d).comp _).natDegree := natDegree_mul_le
    _ ≤ 0 + (risingBinomPoly d).natDegree *
        (Polynomial.C (((d + 1 - 2 * j : ℕ) : ℝ)) * Polynomial.X - Polynomial.C (j : ℝ)).natDegree := by
        rw [natDegree_C]
        exact Nat.add_le_add_left natDegree_comp_le 0
    _ ≤ 0 + d * 1 := by
        refine Nat.add_le_add_left (Nat.mul_le_mul (risingBinomPoly_natDegree_le d) ?_) 0
        exact le_trans (natDegree_sub_le _ _) (max_le (le_trans natDegree_mul_le (by simp)) (by simp))
    _ = d := by simp

theorem ehrhartPoly_T_reciprocity (d : ℕ) (x : ℝ) :
    (ehrhartPoly_T d).eval (-x) = (-1 : ℝ) ^ d * (ehrhartPoly_T d).eval (x - 1) := by
  simp only [ehrhartPoly_T, eval_comp, eval_mul, eval_C, eval_X]
  have harg : ((d + 1 : ℕ) : ℝ) * (-x) = -(((d + 1 : ℕ) : ℝ) * (x - 1)) - (d : ℝ) - 1 := by
    push_cast; ring
  rw [harg, risingBinomPoly_reciprocity]

theorem ehrhartPoly_Q_reciprocity (d : ℕ) (x : ℝ) :
    (ehrhartPoly_Q d).eval (-x) = (-1 : ℝ) ^ d * (ehrhartPoly_Q d).eval (x - 1) := by
  rw [ehrhartPoly_Q]
  simp only [← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, eval_mul, eval_C, eval_comp, eval_sub, eval_X]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have h2j : 2 * j ≤ d + 1 := by
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega
  have harg : ((d + 1 - 2 * j : ℕ) : ℝ) * (-x) - (j : ℝ) =
      -(((d + 1 - 2 * j : ℕ) : ℝ) * (x - 1) - (j : ℝ)) - (d : ℝ) - 1 := by
    rw [Nat.cast_sub h2j]; push_cast; ring
  rw [harg, risingBinomPoly_reciprocity]
  ring

theorem ehrhartPoly_Sigma_reciprocity (d : ℕ) (x : ℝ) :
    (ehrhartPoly_Sigma d).eval (-x) = (-1 : ℝ) ^ d * (ehrhartPoly_Sigma d).eval (x - 1) := by
  simp only [ehrhartPoly_Sigma, eval_sub, eval_smul, smul_eq_mul]
  rw [ehrhartPoly_T_reciprocity, ehrhartPoly_Q_reciprocity]
  ring

/-- Helper: coefficient of a finite sum of polynomials. -/
private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  change (Polynomial.lcoeff ℝ k) (∑ i ∈ s, f i) = ∑ i ∈ s, (Polynomial.lcoeff ℝ k) (f i)
  exact map_sum (Polynomial.lcoeff ℝ k) f s

/-- The `m`-th backward finite difference of any polynomial of degree `< m` vanishes identically. -/
lemma backward_diff_vanish : ∀ (m : ℕ) (P : Polynomial ℝ), P.degree < m →
    ∀ a : ℝ, ∑ j ∈ Finset.range (m + 1),
      ((-1 : ℝ) ^ j) * (Nat.choose m j : ℝ) * P.eval (a - (j : ℝ)) = 0
  | 0, P, hdeg, a => by
    have h0 : P = 0 := by
      by_contra hne
      have hle : (0 : WithBot ℕ) ≤ P.degree := by
        rw [Polynomial.degree_eq_natDegree hne]
        exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
      exact not_lt_of_ge hle (by simpa using hdeg)
    simp [h0]
  | m + 1, P, hdeg, a => by
    let Q : Polynomial ℝ := P - P.comp (Polynomial.X - 1)
    have hQdeg : Q.degree < m := by
      by_cases hP0 : P = 0
      · subst hP0; simp [Q]
      have hPnat : P.natDegree ≤ m := by
        rw [Polynomial.degree_eq_natDegree hP0] at hdeg
        exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hdeg)
      by_cases hQ0 : Q = 0
      · rw [hQ0, degree_zero]; exact WithBot.bot_lt_coe m
      rw [Polynomial.degree_eq_natDegree hQ0]
      norm_cast
      have hX1deg : (Polynomial.X - 1 : Polynomial ℝ).natDegree ≤ 1 :=
        le_trans (natDegree_sub_le _ _) (by simp)
      have hle_m : Q.natDegree ≤ m :=
        le_trans (natDegree_sub_le _ _) (max_le hPnat
          (le_trans natDegree_comp_le (by
            calc P.natDegree * (Polynomial.X - 1 : Polynomial ℝ).natDegree
                ≤ m * 1 := Nat.mul_le_mul hPnat hX1deg
              _ = m := mul_one m)))
      by_contra hnot
      have heq_m : Q.natDegree = m := by omega
      have hcoeff_ne : Q.coeff m ≠ 0 := by
        rw [← heq_m]; exact leadingCoeff_ne_zero.mpr hQ0
      have hQcoeff : Q.coeff m = 0 := by
        have hPsum : P = ∑ i ∈ Finset.range (m + 1), Polynomial.C (P.coeff i) * Polynomial.X ^ i :=
          Polynomial.as_sum_range_C_mul_X_pow' P (Nat.lt_succ_of_le hPnat)
        have hcomp : P.comp (Polynomial.X - 1) =
            ∑ i ∈ Finset.range (m + 1), Polynomial.C (P.coeff i) * (Polynomial.X - 1) ^ i := by
          conv_lhs => rw [hPsum]
          simp [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.pow_comp]
        rw [show Q = P - P.comp (Polynomial.X - 1) from rfl, coeff_sub, hcomp, coeff_finset_sum]
        have hsum_m : ∑ i ∈ Finset.range (m + 1),
            (Polynomial.C (P.coeff i) * (Polynomial.X - 1) ^ i).coeff m = P.coeff m := by
          rw [Finset.sum_range_succ]
          have hlt0 : ∑ i ∈ Finset.range m,
              (Polynomial.C (P.coeff i) * (Polynomial.X - 1) ^ i).coeff m = 0 := by
            refine Finset.sum_eq_zero (fun i hi => ?_)
            have hilt : i < m := Finset.mem_range.mp hi
            refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
            calc (Polynomial.C (P.coeff i) * (Polynomial.X - 1 : Polynomial ℝ) ^ i).natDegree
                ≤ (Polynomial.C (P.coeff i)).natDegree + ((Polynomial.X - 1 : Polynomial ℝ) ^ i).natDegree :=
                  natDegree_mul_le
              _ ≤ 0 + i * (Polynomial.X - 1 : Polynomial ℝ).natDegree := by
                  rw [natDegree_C]; exact Nat.add_le_add_left natDegree_pow_le 0
              _ ≤ 0 + i * 1 := Nat.add_le_add_left (Nat.mul_le_mul_left i hX1deg) 0
              _ < m := by omega
          rw [hlt0, zero_add, coeff_C_mul]
          have hmon : ((Polynomial.X - 1 : Polynomial ℝ) ^ m).coeff m = 1 := by
            have hbase : (Polynomial.X - 1 : Polynomial ℝ).Monic := Polynomial.monic_X_sub_C (1 : ℝ)
            have hmonic : ((Polynomial.X - 1 : Polynomial ℝ) ^ m).Monic := hbase.pow m
            have hdeg_eq : ((Polynomial.X - 1 : Polynomial ℝ) ^ m).natDegree = m := by
              rw [hbase.natDegree_pow m, ← Polynomial.C_1, Polynomial.natDegree_X_sub_C, mul_one]
            have hlc : ((Polynomial.X - 1 : Polynomial ℝ) ^ m).coeff
                ((Polynomial.X - 1 : Polynomial ℝ) ^ m).natDegree = 1 := hmonic.leadingCoeff
            rw [hdeg_eq] at hlc
            exact hlc
          rw [hmon, mul_one]
        rw [hsum_m, sub_self]
      exact hcoeff_ne hQcoeff
    have hsplit : ∑ j ∈ Finset.range (m + 2),
        ((-1 : ℝ) ^ j) * (Nat.choose (m + 1) j : ℝ) * P.eval (a - (j : ℝ)) =
        ∑ j ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ j) * (Nat.choose m j : ℝ) * Q.eval (a - (j : ℝ)) := by
      have hQeval : ∀ x : ℝ, Q.eval x = P.eval x - P.eval (x - 1) := fun x => by
        simp [Q]
      simp_rw [hQeval, mul_sub]
      rw [Finset.sum_sub_distrib]
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [Nat.choose_zero_right, Nat.choose_self, pow_zero, one_mul, Nat.cast_zero,
        sub_zero, Nat.cast_one]
      have hmid : ∑ j ∈ Finset.range m,
          ((-1 : ℝ) ^ (j + 1)) * (Nat.choose (m + 1) (j + 1) : ℝ) * P.eval (a - ((j + 1 : ℕ) : ℝ)) =
          (∑ j ∈ Finset.range m,
            ((-1 : ℝ) ^ (j + 1)) * (Nat.choose m (j + 1) : ℝ) * P.eval (a - ((j + 1 : ℕ) : ℝ))) +
          (∑ j ∈ Finset.range m,
            ((-1 : ℝ) ^ (j + 1)) * (Nat.choose m j : ℝ) * P.eval (a - ((j + 1 : ℕ) : ℝ))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Nat.choose_succ_succ, Nat.cast_add]; ring
      rw [hmid]
      have hr1 : ∑ j ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ j) * (Nat.choose m j : ℝ) * P.eval (a - (j : ℝ)) =
          (∑ j ∈ Finset.range m,
            ((-1 : ℝ) ^ (j + 1)) * (Nat.choose m (j + 1) : ℝ) * P.eval (a - ((j + 1 : ℕ) : ℝ))) +
          P.eval a := by
        rw [Finset.sum_range_succ']; simp
      have hr2 : ∑ j ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ j) * (Nat.choose m j : ℝ) * P.eval (a - (j : ℝ) - 1) =
          (∑ j ∈ Finset.range m,
            ((-1 : ℝ) ^ j) * (Nat.choose m j : ℝ) * P.eval (a - ((j + 1 : ℕ) : ℝ))) +
          ((-1 : ℝ) ^ m) * P.eval (a - ((m + 1 : ℕ) : ℝ)) := by
        rw [Finset.sum_range_succ]
        simp only [Nat.choose_self, Nat.cast_one, mul_one]
        congr 1
        · refine Finset.sum_congr rfl (fun j _ => ?_)
          congr 1; push_cast; ring
        · congr 1; push_cast; ring
      rw [hr1, hr2]
      have hnegsum : ∑ j ∈ Finset.range m,
          ((-1 : ℝ) ^ (j + 1)) * (Nat.choose m j : ℝ) * P.eval (a - ((j + 1 : ℕ) : ℝ)) =
          -(∑ j ∈ Finset.range m,
            ((-1 : ℝ) ^ j) * (Nat.choose m j : ℝ) * P.eval (a - ((j + 1 : ℕ) : ℝ))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [pow_succ]; ring
      rw [hnegsum, pow_succ]
      ring
    rw [hsplit]
    exact backward_diff_vanish m Q hQdeg a

/-- Self-contained Hibi reciprocity-to-palindromicity theorem: if a sequence `L : ℕ → ℤ`
agrees on `ℕ` with a polynomial `P : Polynomial ℝ` of degree `≤ d` satisfying
`P(-x) = (-1)^d P(x - 1)`, then its `h*`-polynomial is palindromic of degree `d`. -/
theorem hStarPoly_R_palindromic_of_reciprocity {d : ℕ} {L : ℕ → ℤ} {P : Polynomial ℝ}
    (hdeg : P.natDegree ≤ d)
    (heval : ∀ t : ℕ, P.eval (t : ℝ) = (L t : ℝ))
    (hrecip : ∀ x : ℝ, P.eval (-x) = (-1 : ℝ) ^ d * P.eval (x - 1)) :
    IsPalindromic d (hStarPoly_R d L) := by
  have hcoeff : ∀ k : ℕ, (hStarPoly_R d L).coeff k =
      if k ≤ d then (hStarCoeff_int d L k : ℝ) else 0 := by
    intro k
    rw [hStarPoly_R, coeff_finset_sum]
    simp_rw [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp [Nat.lt_succ_iff]
  refine ⟨?_, ?_⟩
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => ?_)
    rw [hcoeff k]; simp [not_le.mpr hk]
  · intro k hk
    rw [hcoeff (d - k), hcoeff k]
    simp only [Nat.sub_le d k, hk, ↓reduceIte]
    have hPdeg : P.degree < (d + 1 : ℕ) := by
      by_cases hP0 : P = 0
      · rw [hP0, degree_zero]; exact WithBot.bot_lt_coe _
      · rw [Polynomial.degree_eq_natDegree hP0]
        exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hdeg)
    have hvan := backward_diff_vanish (d + 1) P hPdeg (k : ℝ)
    have hsplit : ∑ j ∈ Finset.range (d + 2),
        ((-1 : ℝ) ^ j) * (Nat.choose (d + 1) j : ℝ) * P.eval ((k : ℝ) - (j : ℝ)) =
        (∑ j ∈ Finset.range (k + 1),
          ((-1 : ℝ) ^ j) * (Nat.choose (d + 1) j : ℝ) * P.eval ((k : ℝ) - (j : ℝ))) +
        (∑ r ∈ Finset.range (d - k + 1),
          ((-1 : ℝ) ^ (d + 1 - r)) * (Nat.choose (d + 1) (d + 1 - r) : ℝ) *
            P.eval ((k : ℝ) - ((d + 1 - r : ℕ) : ℝ))) := by
      have hlen : d + 2 = (k + 1) + (d - k + 1) := by omega
      rw [hlen, Finset.sum_range_add]
      congr 1
      refine Finset.sum_bij (fun s _ => d - k - s) ?_ ?_ ?_ ?_
      · intro s hs; simp only [Finset.mem_range] at hs ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_range] at ha hb; omega
      · intro r hr; simp only [Finset.mem_range] at hr
        exact ⟨d - k - r, Finset.mem_range.mpr (by omega), by omega⟩
      · intro s hs
        have hslt : s < d - k + 1 := Finset.mem_range.mp hs
        have heq : k + 1 + s = d + 1 - (d - k - s) := by omega
        rw [heq]
    have hfirst : ∑ j ∈ Finset.range (k + 1),
        ((-1 : ℝ) ^ j) * (Nat.choose (d + 1) j : ℝ) * P.eval ((k : ℝ) - (j : ℝ)) =
        (hStarCoeff_int d L k : ℝ) := by
      rw [hStarCoeff_int]; push_cast
      refine Finset.sum_bij (fun j _ => k - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_range] at ha hb; omega
      · intro i hi; simp only [Finset.mem_range] at hi
        exact ⟨k - i, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h1 : k - (k - j) = j := by omega
        have h2 : (k : ℝ) - (j : ℝ) = ((k - j : ℕ) : ℝ) := by rw [Nat.cast_sub hjle]
        rw [h1, h2, heval (k - j)]
    have hsecond : ∑ r ∈ Finset.range (d - k + 1),
        ((-1 : ℝ) ^ (d + 1 - r)) * (Nat.choose (d + 1) (d + 1 - r) : ℝ) *
          P.eval ((k : ℝ) - ((d + 1 - r : ℕ) : ℝ)) =
        -(hStarCoeff_int d L (d - k) : ℝ) := by
      rw [hStarCoeff_int]; push_cast; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun r _ => d - k - r) ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_range] at hr ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_range] at ha hb; omega
      · intro i hi; simp only [Finset.mem_range] at hi
        exact ⟨d - k - i, Finset.mem_range.mpr (by omega), by omega⟩
      · intro r hr
        have hrle : r ≤ d - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have h1 : d - k - (d - k - r) = r := by omega
        have hsymm : Nat.choose (d + 1) (d + 1 - r) = Nat.choose (d + 1) r :=
          Nat.choose_symm (by omega)
        have harg : (k : ℝ) - ((d + 1 - r : ℕ) : ℝ) = -(((d - k - r : ℕ) : ℝ) + 1) := by
          have hr1 : r ≤ d + 1 := by omega
          rw [Nat.cast_sub hr1, Nat.cast_sub hrle, Nat.cast_sub hk]
          push_cast; ring
        rw [h1, hsymm, harg, hrecip, add_sub_cancel_right, heval (d - k - r)]
        have hsign : ((-1 : ℝ) ^ (d + 1 - r)) * ((-1 : ℝ) ^ d) = -((-1 : ℝ) ^ r) := by
          have hpow : (-1 : ℝ) ^ (d + 1 - r) * (-1 : ℝ) ^ d = (-1 : ℝ) ^ (2 * d + 1 - r) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow]
          have hmul : (-1 : ℝ) ^ (2 * d + 1 - r) * (-1 : ℝ) ^ r = -1 := by
            rw [← pow_add]
            have : 2 * d + 1 - r + r = 2 * d + 1 := by omega
            rw [this, pow_succ, pow_mul]; norm_num
          have hr2 : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          calc (-1 : ℝ) ^ (2 * d + 1 - r)
              = (-1 : ℝ) ^ (2 * d + 1 - r) * ((-1 : ℝ) ^ r * (-1 : ℝ) ^ r) := by rw [hr2, mul_one]
            _ = ((-1 : ℝ) ^ (2 * d + 1 - r) * (-1 : ℝ) ^ r) * (-1 : ℝ) ^ r := by ring
            _ = -((-1 : ℝ) ^ r) := by rw [hmul]; ring
        calc ((-1 : ℝ) ^ (d + 1 - r)) * (Nat.choose (d + 1) r : ℝ) *
              ((-1 : ℝ) ^ d * (L (d - k - r) : ℝ))
            = (((-1 : ℝ) ^ (d + 1 - r)) * ((-1 : ℝ) ^ d)) *
              (Nat.choose (d + 1) r : ℝ) * (L (d - k - r) : ℝ) := by ring
          _ = -(((-1 : ℝ) ^ r) * (Nat.choose (d + 1) r : ℝ) * (L (d - k - r) : ℝ)) := by
              rw [hsign]; ring
    rw [hsplit, hfirst, hsecond] at hvan
    linarith

theorem hStar_T_palindromic (d : ℕ) : IsPalindromic d (hStar_T d) :=
  hStarPoly_R_palindromic_of_reciprocity (ehrhartPoly_T_natDegree_le d)
    (fun t => by simpa using ehrhartPoly_T_eval_nat d t) (ehrhartPoly_T_reciprocity d)

theorem hStar_Q_palindromic (d : ℕ) : IsPalindromic d (hStar_Q d) :=
  hStarPoly_R_palindromic_of_reciprocity (ehrhartPoly_Q_natDegree_le d)
    (ehrhartPoly_Q_eval_nat d) (ehrhartPoly_Q_reciprocity d)

theorem hStar_Sigma_eq_two_T_sub_Q (d : ℕ) :
    hStar_Sigma d = Polynomial.C (2 : ℝ) * hStar_T d - hStar_Q d := by
  unfold hStar_Sigma hStar_T hStar_Q hStarPoly_R
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hc : (hStarCoeff_int d (L_Sigma_int d) k : ℝ) =
      2 * (hStarCoeff_int d (fun t => (L_T d t : ℤ)) k : ℝ) - (hStarCoeff_int d (L_Q_int d) k : ℝ) := by
    unfold hStarCoeff_int L_Sigma_int
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [hc, map_sub, map_mul]
  ring

theorem hStar_Sigma_palindromic (d : ℕ) : IsPalindromic d (hStar_Sigma d) := by
  have hT := hStar_T_palindromic d
  have hQ := hStar_Q_palindromic d
  rw [hStar_Sigma_eq_two_T_sub_Q]
  refine ⟨le_trans (natDegree_sub_le _ _) (max_le (le_trans natDegree_mul_le (by simpa using hT.1)) hQ.1),
    fun k hk => ?_⟩
  simp only [coeff_sub, coeff_C_mul, hT.2 k hk, hQ.2 k hk]

theorem hStar_pencil_palindromic (d : ℕ) (lam : ℝ) : IsPalindromic d (hStar_pencil d lam) := by
  have hT := hStar_T_palindromic d
  have hQ := hStar_Q_palindromic d
  rw [hStar_pencil]
  refine ⟨le_trans (natDegree_add_le _ _)
    (max_le (le_trans natDegree_mul_le (by simpa using hQ.1))
            (le_trans natDegree_mul_le (by simpa using hT.1))),
    fun k hk => ?_⟩
  simp only [coeff_add, coeff_C_mul, hQ.2 k hk, hT.2 k hk]

lemma hStar_T_coeff_zero (d : ℕ) : (hStar_T d).coeff 0 = 1 := by
  unfold hStar_T hStarPoly_R
  rw [coeff_finset_sum]
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [hStarCoeff_int, L_T]

lemma hStar_Q_coeff_zero (d : ℕ) : (hStar_Q d).coeff 0 = 1 := by
  unfold hStar_Q hStarPoly_R
  rw [coeff_finset_sum]
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.zero_lt_succ, ↓reduceIte]
  unfold hStarCoeff_int L_Q_int
  simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, pow_zero, Nat.choose_zero_right,
    Nat.cast_one, one_mul, mul_zero, zero_add]
  rw [Finset.sum_range_succ']
  have hzero : ∑ k ∈ Finset.range (d / 2),
      ((-1 : ℤ) ^ (k + 1)) * (Nat.choose (d + 1) (k + 1) : ℤ) *
        (if (k + 1) * 1 ≤ 0 then (Nat.choose (0 - (k + 1) * 1 + d) d : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero (fun k _ => by simp)
  rw [hzero]
  simp

lemma hStar_pencil_coeff_zero (d : ℕ) (lam : ℝ) : (hStar_pencil d lam).coeff 0 = 1 := by
  simp [hStar_pencil, hStar_T_coeff_zero, hStar_Q_coeff_zero]

lemma hStar_Sigma_eq_pencil_two (d : ℕ) : hStar_Sigma d = hStar_pencil d 2 := by
  rw [hStar_Sigma_eq_two_T_sub_Q, hStar_pencil]
  have : (1 - (2 : ℝ)) = -1 := by norm_num
  rw [this, map_neg, map_one]; ring

lemma hStar_Ray_eq_X_mul_reduced {d : ℕ} (hd : 2 ≤ d) :
    hStar_Ray d = Polynomial.X * hStar_RayReduced d := by
  ext k
  have hT := hStar_T_palindromic d
  have hQ := hStar_Q_palindromic d
  have hR_coeff : ∀ m : ℕ, (hStar_Ray d).coeff m =
      if m ≤ d then
        ((hStarCoeff_int d (fun t => (L_T d t : ℤ)) m - hStarCoeff_int d (L_Q_int d) m : ℤ) : ℝ)
      else 0 := by
    intro m
    rw [hStar_Ray, coeff_sub]
    unfold hStar_T hStar_Q hStarPoly_R
    rw [coeff_finset_sum, coeff_finset_sum]
    simp_rw [coeff_C_mul_X_pow, Finset.sum_ite_eq]
    by_cases hm : m ≤ d
    · have hmlt : m < d + 1 := Nat.lt_succ_iff.mpr hm
      rw [if_pos (Finset.mem_range.mpr hmlt), if_pos (Finset.mem_range.mpr hmlt), if_pos hm]
      push_cast; rfl
    · have hnot : m ∉ Finset.range (d + 1) := by simp [Finset.mem_range]; omega
      rw [if_neg hnot, if_neg hnot, if_neg hm, sub_self]
  have hR0 : (hStar_Ray d).coeff 0 = 0 := by
    rw [hStar_Ray, coeff_sub, hStar_T_coeff_zero, hStar_Q_coeff_zero, sub_self]
  have hRd : (hStar_Ray d).coeff d = 0 := by
    have hTd : (hStar_T d).coeff d = (hStar_T d).coeff 0 := by
      simpa using hT.2 0 (Nat.zero_le d)
    have hQd : (hStar_Q d).coeff d = (hStar_Q d).coeff 0 := by
      simpa using hQ.2 0 (Nat.zero_le d)
    rw [hStar_Ray, coeff_sub, hTd, hQd, hStar_T_coeff_zero, hStar_Q_coeff_zero, sub_self]
  cases k with
  | zero =>
    rw [hR0, coeff_X_mul_zero]
  | succ m =>
    rw [coeff_X_mul, hStar_RayReduced, coeff_finset_sum]
    simp_rw [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    by_cases hm : m < d - 1
    · simp only [Finset.mem_range.mpr hm, ↓reduceIte]
      rw [hR_coeff (m + 1)]; simp [show m + 1 ≤ d by omega]
    · simp only [show m ∉ Finset.range (d - 1) by simp [hm], ↓reduceIte]
      by_cases hmd : m + 1 = d
      · rw [hmd, hRd]
      · rw [hR_coeff (m + 1)]; simp [show ¬ m + 1 ≤ d by omega]

theorem hStar_RayReduced_palindromic {d : ℕ} (hd : 2 ≤ d) :
    IsPalindromic (d - 2) (hStar_RayReduced d) := by
  have hT := hStar_T_palindromic d
  have hQ := hStar_Q_palindromic d
  have hcoeff : ∀ k : ℕ, (hStar_RayReduced d).coeff k =
      if k ≤ d - 2 then (hStar_T d).coeff (k + 1) - (hStar_Q d).coeff (k + 1) else 0 := by
    intro k
    rw [hStar_RayReduced, coeff_finset_sum]
    simp_rw [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    by_cases hk : k ≤ d - 2
    · have hklt : k < d - 1 := by omega
      simp only [Finset.mem_range.mpr hklt, ↓reduceIte]
      unfold hStar_T hStar_Q hStarPoly_R
      rw [coeff_finset_sum, coeff_finset_sum]
      simp_rw [coeff_C_mul_X_pow, Finset.sum_ite_eq]
      have hk1 : k + 1 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
      rw [if_pos hk1, if_pos hk1, if_pos hk]
      push_cast; rfl
    · have hnot : k ∉ Finset.range (d - 1) := by simp [Finset.mem_range]; omega
      rw [if_neg hnot, if_neg hk]
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => by rw [hcoeff]; simp [show ¬ k ≤ d - 2 by omega]),
    fun k hk => ?_⟩
  rw [hcoeff (d - 2 - k), hcoeff k]
  simp only [show d - 2 - k ≤ d - 2 by omega, hk, ↓reduceIte]
  have hidx : d - 2 - k + 1 = d - (k + 1) := by omega
  rw [hidx, hT.2 (k + 1) (by omega), hQ.2 (k + 1) (by omega)]

/-! ## 4. Palindromic IVT → Distinct Negative Real Roots & Strict `γ`-Positivity -/

/-- Functional equation of a palindromic polynomial: `z^d · P(z⁻¹) = P(z)` for `z ≠ 0`. -/
lemma palindromic_eval_inv {d : ℕ} {P : Polynomial ℝ} (hpal : IsPalindromic d P)
    {z : ℝ} (hz : z ≠ 0) :
    z ^ d * P.eval z⁻¹ = P.eval z := by
  have hsum : P = ∑ k ∈ Finset.range (d + 1), Polynomial.C (P.coeff k) * Polynomial.X ^ k :=
    Polynomial.as_sum_range_C_mul_X_pow' P (Nat.lt_succ_of_le hpal.1)
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  simp only [← Polynomial.coe_evalRingHom, map_sum, map_mul, map_pow]
  simp only [Polynomial.coe_evalRingHom, eval_C, eval_X, Finset.mul_sum]
  refine Finset.sum_bij (fun k _ => d - k) ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
  · intro a ha b hb hab; simp only [Finset.mem_range] at ha hb; omega
  · intro m hm; simp only [Finset.mem_range] at hm
    exact ⟨d - m, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k hk
    have hkle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hpal.2 k hkle]
    have hpow : z ^ d * (z⁻¹) ^ k = z ^ (d - k) := by
      rw [inv_pow, ← pow_sub₀ z hz hkle]
    calc z ^ d * (P.coeff k * (z⁻¹) ^ k) = P.coeff k * (z ^ d * (z⁻¹) ^ k) := by ring
      _ = P.coeff k * z ^ (d - k) := by rw [hpow]

/-- Any palindromic polynomial of odd degree vanishes at `-1`. -/
lemma palindromic_eval_neg_one_of_odd {d : ℕ} {P : Polynomial ℝ}
    (hpal : IsPalindromic d P) (hodd : Odd d) :
    P.eval (-1) = 0 := by
  have h := palindromic_eval_inv hpal (z := -1) (by norm_num)
  rw [inv_neg, inv_one, Odd.neg_one_pow hodd] at h
  linarith

/-- Self-contained expansion of `∏_{j=0}^{m-1} ((1 + X)^2 + c_j X)` with all `c_j > 0`
into the `γ`-basis `∑_{s=0}^m γ_s X^s (1 + X)^{2(m - s)}` with all `γ_s > 0`. -/
private lemma prod_quad_gamma_pos : ∀ (m : ℕ) (c : Fin m → ℝ), (∀ j, 0 < c j) →
    ∃ γ : ℕ → ℝ, (∀ s ≤ m, 0 < γ s) ∧
      ∏ j : Fin m, ((1 + Polynomial.X) ^ 2 + Polynomial.C (c j) * Polynomial.X) =
      ∑ s ∈ Finset.range (m + 1),
        Polynomial.C (γ s) * Polynomial.X ^ s * (1 + Polynomial.X) ^ (2 * (m - s))
  | 0, _, _ => ⟨fun _ => 1, fun _ _ => by norm_num, by simp⟩
  | m + 1, c, hc => by
    obtain ⟨γ, hγpos, hγeq⟩ := prod_quad_gamma_pos m (fun j => c j.castSucc) (fun j => hc j.castSucc)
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
        symm
        rw [Finset.sum_range_succ]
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
        symm
        rw [Finset.sum_range_succ']
        have hfirst0 : Polynomial.C (if 1 ≤ 0 then cm * γ (0 - 1) else 0) *
            Polynomial.X ^ 0 * (1 + Polynomial.X) ^ (2 * (m + 1 - 0)) = 0 := by
          simp
        rw [hfirst0, add_zero]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        simp only [show 1 ≤ s + 1 by omega, ↓reduceIte, Nat.add_sub_cancel, map_mul, pow_succ]
        have : m + 1 - (s + 1) = m - s := by omega
        rw [this]; ring
      rw [hS1, hS2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      dsimp [γ']; rw [map_add]; ring

/-- **Master Palindromic IVT Theorem (completely self-contained):**
If `P : Polynomial ℝ` is palindromic of degree `d ≥ 1` with `P.eval 0 > 0`, and there exist
`M + 1 = ⌊d/2⌋ + 1` strictly decreasing points `pts : Fin (d / 2 + 1) → ℝ` with
`pts 0 = 0`, `-1 ≤ pts k`, and `(-1)^k · P(pts k) > 0` for all `k`, then:
  1. `P` has `d` distinct strictly negative real roots (`HasDistinctNegRealRoots d P`), AND
  2. `P` is strictly `γ`-positive (`IsStrictlyGammaPositive d P`). -/
theorem real_rooted_and_gamma_pos_of_palindromic_IVT {d : ℕ} (hd : 1 ≤ d)
    {P : Polynomial ℝ} (hpal : IsPalindromic d P) (hP0 : 0 < P.eval 0)
    (pts : Fin (d / 2 + 1) → ℝ)
    (hpts0 : pts 0 ≤ 0)
    (hpts_ge : ∀ k, -1 ≤ pts k)
    (hpts_anti : StrictAnti pts)
    (hsign : ∀ k : Fin (d / 2 + 1), 0 < (-1 : ℝ) ^ k.1 * P.eval (pts k)) :
    HasDistinctNegRealRoots d P ∧ IsStrictlyGammaPositive d P := by
  let M : ℕ := d / 2
  have hexist : ∀ j : Fin M, ∃ r : ℝ,
      pts j.succ < r ∧ r < pts j.castSucc ∧ P.eval r = 0 := by
    intro j
    have hlt : pts j.succ < pts j.castSucc :=
      hpts_anti (show (j.castSucc : Fin (M + 1)) < j.succ from Fin.castSucc_lt_succ)
    have h1 := hsign j.castSucc
    have h2 := hsign j.succ
    have hcont : ContinuousOn (fun x => P.eval x) (Set.Icc (pts j.succ) (pts j.castSucc)) :=
      P.continuous.continuousOn
    have hopp : (P.eval (pts j.succ) < 0 ∧ 0 < P.eval (pts j.castSucc)) ∨
                (0 < P.eval (pts j.succ) ∧ P.eval (pts j.castSucc) < 0) := by
      rcases Nat.even_or_odd j.1 with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hp1 : (-1 : ℝ) ^ (j.castSucc : Fin (M + 1)).1 = 1 := by
          simp [hk, ← two_mul, pow_mul]
        have hp2 : (-1 : ℝ) ^ (j.succ : Fin (M + 1)).1 = -1 := by
          simp [hk, pow_succ, ← two_mul, pow_mul]
        rw [hp1, one_mul] at h1
        rw [hp2] at h2
        exact Or.inl ⟨by linarith, h1⟩
      · have hp1 : (-1 : ℝ) ^ (j.castSucc : Fin (M + 1)).1 = -1 := by
          simp [hk, pow_succ, pow_mul]
        have hp2 : (-1 : ℝ) ^ (j.succ : Fin (M + 1)).1 = 1 := by
          have : j.1 + 1 = 2 * (k + 1) := by omega
          simp [Fin.val_succ, this, pow_mul]
        rw [hp1] at h1
        rw [hp2, one_mul] at h2
        exact Or.inr ⟨h2, by linarith⟩
    obtain ⟨r, hrIcc, hr0⟩ : ∃ r ∈ Set.Icc (pts j.succ) (pts j.castSucc), P.eval r = 0 := by
      rcases hopp with ⟨hneg, hpos⟩ | ⟨hpos, hneg⟩
      · exact intermediate_value_Icc hlt.le hcont ⟨hneg.le, hpos.le⟩
      · exact intermediate_value_Icc' hlt.le hcont ⟨hneg.le, hpos.le⟩
    have hr_ne1 : r ≠ pts j.succ := by
      intro heq; subst heq
      rcases hopp with ⟨hneg, _⟩ | ⟨hpos, _⟩ <;> linarith
    have hr_ne2 : r ≠ pts j.castSucc := by
      intro heq; subst heq
      rcases hopp with ⟨_, hpos⟩ | ⟨_, hneg⟩ <;> linarith
    exact ⟨r, lt_of_le_of_ne hrIcc.1 hr_ne1.symm, lt_of_le_of_ne hrIcc.2 hr_ne2, hr0⟩
  choose r_hi hr_gt hr_lt hr_zero using hexist
  have hr_hi_bounds : ∀ j : Fin M, -1 < r_hi j ∧ r_hi j < 0 := by
    intro j
    refine ⟨lt_of_le_of_lt (hpts_ge j.succ) (hr_gt j), ?_⟩
    have hle0 : pts j.castSucc ≤ 0 :=
      le_trans (hpts_anti.antitone (Fin.zero_le _)) hpts0
    exact lt_of_lt_of_le (hr_lt j) hle0
  have hr_hi_anti : StrictAnti r_hi := by
    intro a b hab
    have hle : pts b.castSucc ≤ pts a.succ :=
      hpts_anti.antitone (by exact Nat.succ_le_of_lt hab)
    exact lt_trans (lt_of_lt_of_le (hr_lt b) hle) (hr_gt a)
  let r_in : Fin M → ℝ := fun j => r_hi (Fin.rev j)
  have hr_in_mono : StrictMono r_in := fun a b hab =>
    hr_hi_anti (Fin.rev_lt_rev.mpr hab)
  have hr_in_bounds : ∀ j : Fin M, -1 < r_in j ∧ r_in j < 0 := fun j => hr_hi_bounds (Fin.rev j)
  have hr_in_zero : ∀ j : Fin M, P.eval (r_in j) = 0 := fun j => hr_zero (Fin.rev j)
  let r_out : Fin M → ℝ := fun j => (r_hi j)⁻¹
  have hr_out_lt : ∀ j : Fin M, r_out j < -1 := by
    intro j
    have ⟨hgt, hlt⟩ := hr_hi_bounds j
    dsimp [r_out]
    have hpos : 0 < -r_hi j := by linarith
    have hlt1 : -r_hi j < 1 := by linarith
    have h1 : 1 < (-r_hi j)⁻¹ := (one_lt_inv₀ hpos).mpr hlt1
    rw [inv_neg] at h1
    linarith
  have hr_out_mono : StrictMono r_out := by
    intro a b hab
    have hanti := hr_hi_anti hab
    have ha := (hr_hi_bounds a).2
    have hb := (hr_hi_bounds b).2
    dsimp [r_out]
    have hposa : 0 < -r_hi a := by linarith
    have hlt : -r_hi a < -r_hi b := by linarith
    have hinv := inv_strictAnti₀ hposa hlt
    rw [inv_neg, inv_neg] at hinv
    linarith
  have hr_out_zero : ∀ j : Fin M, P.eval (r_out j) = 0 := by
    intro j
    have hne : r_hi j ≠ 0 := (hr_hi_bounds j).2.ne
    have h := palindromic_eval_inv hpal hne
    rw [hr_zero j] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero d hne)
  have hlead : P.coeff d = P.eval 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, ← hpal.2 0 (Nat.zero_le d), Nat.sub_zero]
  have hlead_pos : 0 < P.coeff d := by rw [hlead]; exact hP0
  have hP_deg : P.natDegree = d :=
    le_antisymm hpal.1 (Polynomial.le_natDegree_of_ne_zero hlead_pos.ne')
  have hquad_id : ∀ j : Fin M,
      (Polynomial.X - Polynomial.C (r_in j)) * (Polynomial.X - Polynomial.C (r_in j)⁻¹) =
      (1 + Polynomial.X) ^ 2 + Polynomial.C ((1 + r_in j) ^ 2 / (-r_in j)) * Polynomial.X := by
    intro j
    have hne : r_in j ≠ 0 := (hr_in_bounds j).2.ne
    have h1 : r_in j * (r_in j)⁻¹ = 1 := mul_inv_cancel₀ hne
    have h2 : -(r_in j + (r_in j)⁻¹) = 2 + (1 + r_in j) ^ 2 / (-r_in j) := by
      field_simp [hne]; ring
    calc (Polynomial.X - Polynomial.C (r_in j)) * (Polynomial.X - Polynomial.C (r_in j)⁻¹)
        = Polynomial.X ^ 2 + Polynomial.C (-(r_in j + (r_in j)⁻¹)) * Polynomial.X +
          Polynomial.C (r_in j * (r_in j)⁻¹) := by simp only [map_neg, map_add, map_mul]; ring
      _ = Polynomial.X ^ 2 + Polynomial.C (2 + (1 + r_in j) ^ 2 / (-r_in j)) * Polynomial.X + 1 := by
          rw [h1, h2, map_one]
      _ = (1 + Polynomial.X) ^ 2 + Polynomial.C ((1 + r_in j) ^ 2 / (-r_in j)) * Polynomial.X := by
          rw [map_add, show (2 : ℝ) = 1 + 1 by norm_num, map_add, map_one]; ring
  have hfactor : ∀ (allR : Fin d → ℝ), StrictMono allR → (∀ i, P.eval (allR i) = 0) →
      P = Polynomial.C (P.coeff d) * ∏ i : Fin d, (Polynomial.X - Polynomial.C (allR i)) := by
    intro allR hmono hzeros
    let Q : Polynomial ℝ := ∏ i : Fin d, (Polynomial.X - Polynomial.C (allR i))
    have hQmonic : Q.Monic := Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)
    have hQdeg : Q.natDegree = d := by
      dsimp [Q]
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
      simp
    have hdiv : Q ∣ P := by
      have hcop : Set.Pairwise (↑(Finset.univ : Finset (Fin d)))
          (fun i j => IsCoprime (Polynomial.X - Polynomial.C (allR i))
                                (Polynomial.X - Polynomial.C (allR j))) := by
        intro i _ j _ hij
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (IsUnit.mk0 _ (sub_ne_zero.mpr (hmono.injective.ne hij)))
      exact Finset.prod_dvd_of_coprime hcop (fun i _ => Polynomial.dvd_iff_isRoot.mpr (hzeros i))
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
    exact hPR
  rcases Nat.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hdM : d = 2 * M := by dsimp [M]; omega
    let allR : Fin d → ℝ := fun i =>
      if h : i.1 < M then r_out ⟨i.1, h⟩ else r_in ⟨i.1 - M, by omega⟩
    have hall_mono : StrictMono allR := by
      intro a b hab
      dsimp [allR]
      split_ifs with ha hb hb
      · exact hr_out_mono (by exact hab)
      · exact lt_trans (hr_out_lt _) (hr_in_bounds _).1
      · omega
      · exact hr_in_mono (show (⟨a.1 - M, _⟩ : Fin M) < ⟨b.1 - M, _⟩ by
          change a.1 - M < b.1 - M; omega)
    have hall_neg : ∀ i, allR i < 0 := by
      intro i; dsimp [allR]; split_ifs with h
      · linarith [hr_out_lt ⟨i.1, h⟩]
      · exact (hr_in_bounds _).2
    have hall_zero : ∀ i, P.eval (allR i) = 0 := by
      intro i; dsimp [allR]; split_ifs with h
      · exact hr_out_zero ⟨i.1, h⟩
      · exact hr_in_zero _
    have hPeq := hfactor allR hall_mono hall_zero
    have hprod_eq : ∏ i : Fin d, (Polynomial.X - Polynomial.C (allR i)) =
        ∏ j : Fin M, ((1 + Polynomial.X) ^ 2 + Polynomial.C ((1 + r_in j) ^ 2 / (-r_in j)) * Polynomial.X) := by
      simp_rw [← hquad_id]
      rw [Finset.prod_mul_distrib]
      have hsplit : ∏ i : Fin d, (Polynomial.X - Polynomial.C (allR i)) =
          (∏ j : Fin M, (Polynomial.X - Polynomial.C (r_out j))) *
          (∏ j : Fin M, (Polynomial.X - Polynomial.C (r_in j))) := by
        let e : Fin M ⊕ Fin M ≃ Fin d :=
          (finSumFinEquiv).trans (finCongr (by omega : M + M = d))
        rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
        congr 1
        · refine Finset.prod_congr rfl (fun j _ => ?_)
          have hv : (e (Sum.inl j)).1 = j.1 := by simp [e, finSumFinEquiv]
          have hval : allR (e (Sum.inl j)) = r_out j := by
            dsimp [allR]
            rw [dif_pos (by have := j.2; omega)]
            congr 1
          rw [hval]
        · refine Finset.prod_congr rfl (fun j _ => ?_)
          have hv : (e (Sum.inr j)).1 = M + j.1 := by simp [e, finSumFinEquiv]; omega
          have hval : allR (e (Sum.inr j)) = r_in j := by
            dsimp [allR]; rw [dif_neg (by omega)]
            congr 1; exact Fin.ext (by simp [hv])
          rw [hval]
      rw [hsplit, mul_comm]
      congr 1
      rw [← Equiv.prod_comp Fin.revPerm]
      rfl
    obtain ⟨γ, hγpos, hγeq⟩ := prod_quad_gamma_pos M
      (fun j => (1 + r_in j) ^ 2 / (-r_in j))
      (fun j => div_pos (sq_pos_of_pos (by linarith [(hr_in_bounds j).1]))
                        (by linarith [(hr_in_bounds j).2]))
    refine ⟨⟨allR, hall_mono, hall_neg, hall_zero, hPeq⟩,
            fun s => P.coeff d * γ s,
            fun s hs => mul_pos hlead_pos (hγpos s hs), ?_⟩
    conv_lhs => rw [hPeq, hprod_eq, hγeq]
    rw [gammaExpansion, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    have hsle : s ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hpow : 2 * (M - s) = d - 2 * s := by omega
    rw [hpow, map_mul]; ring
  · have hdM : d = 2 * M + 1 := by dsimp [M]; omega
    have hneg1 : P.eval (-1) = 0 := palindromic_eval_neg_one_of_odd hpal ⟨k, hk⟩
    let allR : Fin d → ℝ := fun i =>
      if h1 : i.1 < M then r_out ⟨i.1, h1⟩
      else if h2 : i.1 = M then -1
      else r_in ⟨i.1 - (M + 1), by omega⟩
    have hall_mono : StrictMono allR := by
      intro a b hab
      dsimp [allR]
      split_ifs with ha1 hb1 hb2 ha2 hb1' hb2' ha2'
      · exact hr_out_mono (by exact hab)
      · exact hr_out_lt _
      · exact lt_trans (hr_out_lt _) (hr_in_bounds _).1
      · omega
      · omega
      · exact (hr_in_bounds _).1
      · omega
      · omega
      · exact hr_in_mono (show (⟨a.1 - (M + 1), _⟩ : Fin M) < ⟨b.1 - (M + 1), _⟩ by
          change a.1 - (M + 1) < b.1 - (M + 1); omega)
    have hall_neg : ∀ i, allR i < 0 := by
      intro i; dsimp [allR]; split_ifs with h1 h2
      · linarith [hr_out_lt ⟨i.1, h1⟩]
      · norm_num
      · exact (hr_in_bounds _).2
    have hall_zero : ∀ i, P.eval (allR i) = 0 := by
      intro i; dsimp [allR]; split_ifs with h1 h2
      · exact hr_out_zero ⟨i.1, h1⟩
      · exact hneg1
      · exact hr_in_zero _
    have hPeq := hfactor allR hall_mono hall_zero
    have hprod_eq : ∏ i : Fin d, (Polynomial.X - Polynomial.C (allR i)) =
        (1 + Polynomial.X) *
        ∏ j : Fin M, ((1 + Polynomial.X) ^ 2 + Polynomial.C ((1 + r_in j) ^ 2 / (-r_in j)) * Polynomial.X) := by
      simp_rw [← hquad_id]
      rw [Finset.prod_mul_distrib]
      have hsplit : ∏ i : Fin d, (Polynomial.X - Polynomial.C (allR i)) =
          (Polynomial.X - Polynomial.C (-1 : ℝ)) *
          ((∏ j : Fin M, (Polynomial.X - Polynomial.C (r_out j))) *
           (∏ j : Fin M, (Polynomial.X - Polynomial.C (r_in j)))) := by
        let mid : Fin d := ⟨M, by omega⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ mid)]
        have hmid_val : allR mid = -1 := by dsimp [allR, mid]; simp
        rw [hmid_val]
        congr 1
        let e2 : Fin M ⊕ Fin M ≃ {i : Fin d // i ∈ Finset.univ.erase mid} :=
          { toFun := fun s => match s with
              | Sum.inl j => ⟨⟨j.1, by omega⟩, Finset.mem_erase.mpr
                  ⟨by intro h; have := congrArg Fin.val h; dsimp [mid] at this; omega, Finset.mem_univ _⟩⟩
              | Sum.inr j => ⟨⟨M + 1 + j.1, by omega⟩, Finset.mem_erase.mpr
                  ⟨by intro h; have := congrArg Fin.val h; dsimp [mid] at this; omega, Finset.mem_univ _⟩⟩
            invFun := fun x =>
              if h : x.1.1 < M then Sum.inl ⟨x.1.1, h⟩
              else Sum.inr ⟨x.1.1 - (M + 1), by
                have hne : x.1.1 ≠ M := fun hm => (Finset.mem_erase.mp x.2).1 (Fin.ext hm)
                omega⟩
            left_inv := fun s => by
              cases s with
              | inl j => simp [j.2]
              | inr j => simp [show ¬ M + 1 + j.1 < M by omega]
            right_inv := fun x => by
              dsimp
              split_ifs with h
              · ext; rfl
              · have hne : x.1.1 ≠ M := fun hm => (Finset.mem_erase.mp x.2).1 (Fin.ext hm)
                ext; dsimp; omega }
        rw [← Finset.prod_coe_sort (Finset.univ.erase mid)]
        rw [← Equiv.prod_comp e2, Fintype.prod_sum_type]
        congr 1
        · refine Finset.prod_congr rfl (fun j _ => ?_)
          have hval : allR (e2 (Sum.inl j)).1 = r_out j := by
            dsimp [e2, allR]; rw [dif_pos j.2]
          rw [hval]
        · refine Finset.prod_congr rfl (fun j _ => ?_)
          have hval : allR (e2 (Sum.inr j)).1 = r_in j := by
            dsimp [e2, allR]; rw [dif_neg (by omega), dif_neg (by omega)]
            congr 1; exact Fin.ext (by simp)
          rw [hval]
      rw [hsplit]
      have h1X : Polynomial.X - Polynomial.C (-1 : ℝ) = 1 + Polynomial.X := by
        rw [map_neg, map_one]; ring
      rw [h1X, mul_comm (∏ j : Fin M, (Polynomial.X - Polynomial.C (r_out j)))]
      congr 1; congr 1
      rw [← Equiv.prod_comp Fin.revPerm]
      rfl
    obtain ⟨γ, hγpos, hγeq⟩ := prod_quad_gamma_pos M
      (fun j => (1 + r_in j) ^ 2 / (-r_in j))
      (fun j => div_pos (sq_pos_of_pos (by linarith [(hr_in_bounds j).1]))
                        (by linarith [(hr_in_bounds j).2]))
    refine ⟨⟨allR, hall_mono, hall_neg, hall_zero, hPeq⟩,
            fun s => P.coeff d * γ s,
            fun s hs => mul_pos hlead_pos (hγpos s hs), ?_⟩
    conv_lhs => rw [hPeq, hprod_eq, hγeq]
    rw [gammaExpansion, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    have hsle : s ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hpow : d - 2 * s = 2 * (M - s) + 1 := by omega
    rw [hpow, pow_succ, map_mul]; ring

end StellatedTower.Ehrhart
