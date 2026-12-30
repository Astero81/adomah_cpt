import StellatedTower.ChainComplex
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# StellatedTower.Contractibility

Theorems 3d & 3e:
Explicit 3-step algebraic chain contracting homotopy `(S₀, S₁, S₂)` on
`C_•(K(S_{2m}); R)` for every `m ≥ 1` and every commutative ring `R`:
  1. `hV` deformation-retracts `K(S_{2m})` onto the 2D slice `{V = 0}`;
  2. `hU` deformation-retracts `{V = 0}` onto the 1D vertical axis `{U = 1, V = 0}`;
  3. `hZ` deformation-retracts `{U = 1, V = 0}` onto the base vertex `v₀ = (1, 0, 1)`.

Corollaries:
  - Exact integral acyclicity over `ℤ` (`ker ∂₃ = ⊥`, `ker ∂₂ = im ∂₃`,
    `ker ∂₁ = im ∂₂`, `ker ε = im ∂₁`, `ε` surjective) for all `m ≥ 1`.
  - Exact rational Betti numbers `(β₀, β₁, β₂, β₃) = (1, 0, 0, 0)` for all `m ≥ 1`.
-/

namespace StellatedTower

section SweepLemmas

variable {R : Type*} [CommRing R]

/-- Telescoping sweep over `evenIcc m` toward `0`. -/
def vSweep (m : ℕ) (F : ℤ → R) (w : ℤ) : R :=
  if 0 ≤ w then
    ∑ v ∈ (evenIcc m).filter (fun x => w < x), F v
  else
    -(∑ v ∈ (evenIcc m).filter (fun x => x ≤ w), F v)

/-- Telescoping sweep over `oddIcc m` toward `1`. -/
def uSweep (m : ℕ) (F : ℤ → R) (w : ℤ) : R :=
  if 1 ≤ w then
    ∑ u ∈ (oddIcc m).filter (fun x => w < x), F u
  else
    -(∑ u ∈ (oddIcc m).filter (fun x => x ≤ w), F u)

theorem vSweep_add (m : ℕ) (F G : ℤ → R) (w : ℤ) :
    vSweep m (fun x => F x + G x) w = vSweep m F w + vSweep m G w := by
  unfold vSweep; split_ifs <;> simp only [Finset.sum_add_distrib] <;> ring

theorem vSweep_sub (m : ℕ) (F G : ℤ → R) (w : ℤ) :
    vSweep m (fun x => F x - G x) w = vSweep m F w - vSweep m G w := by
  unfold vSweep; split_ifs <;> simp only [Finset.sum_sub_distrib] <;> ring

theorem vSweep_smul (m : ℕ) (r : R) (F : ℤ → R) (w : ℤ) :
    vSweep m (fun x => r * F x) w = r * vSweep m F w := by
  unfold vSweep; split_ifs <;> simp [Finset.mul_sum]

theorem vSweep_eq_zero (m : ℕ) (F : ℤ → R) (w : ℤ)
    (hpos : 0 ≤ w → ∀ v ∈ evenIcc m, w < v → F v = 0)
    (hneg : ¬ (0 ≤ w) → ∀ v ∈ evenIcc m, v ≤ w → F v = 0) :
    vSweep m F w = 0 := by
  unfold vSweep
  split_ifs with h
  · exact Finset.sum_eq_zero fun v hv => hpos h v (Finset.mem_filter.1 hv).1 (Finset.mem_filter.1 hv).2
  · rw [Finset.sum_eq_zero fun v hv => hneg h v (Finset.mem_filter.1 hv).1 (Finset.mem_filter.1 hv).2, neg_zero]

theorem uSweep_add (m : ℕ) (F G : ℤ → R) (w : ℤ) :
    uSweep m (fun x => F x + G x) w = uSweep m F w + uSweep m G w := by
  unfold uSweep; split_ifs <;> simp only [Finset.sum_add_distrib] <;> ring

theorem uSweep_sub (m : ℕ) (F G : ℤ → R) (w : ℤ) :
    uSweep m (fun x => F x - G x) w = uSweep m F w - uSweep m G w := by
  unfold uSweep; split_ifs <;> simp only [Finset.sum_sub_distrib] <;> ring

theorem uSweep_smul (m : ℕ) (r : R) (F : ℤ → R) (w : ℤ) :
    uSweep m (fun x => r * F x) w = r * uSweep m F w := by
  unfold uSweep; split_ifs <;> simp [Finset.mul_sum]

theorem uSweep_eq_zero (m : ℕ) (F : ℤ → R) (w : ℤ)
    (hpos : 1 ≤ w → ∀ u ∈ oddIcc m, w < u → F u = 0)
    (hneg : ¬ (1 ≤ w) → ∀ u ∈ oddIcc m, u ≤ w → F u = 0) :
    uSweep m F w = 0 := by
  unfold uSweep
  split_ifs with h
  · exact Finset.sum_eq_zero fun u hu => hpos h u (Finset.mem_filter.1 hu).1 (Finset.mem_filter.1 hu).2
  · rw [Finset.sum_eq_zero fun u hu => hneg h u (Finset.mem_filter.1 hu).1 (Finset.mem_filter.1 hu).2, neg_zero]

/-- Backward difference of `vSweep` recovers `F - proj₀(F)`. -/
theorem vSweep_diff (m : ℕ) (F : ℤ → R) {V : ℤ} (hV : V ∈ evenIcc m) :
    vSweep m F (V - 2) - vSweep m F V =
      F V - (if V = 0 then ∑ v ∈ evenIcc m, F v else 0) := by
  have hVprop := mem_evenIcc.1 hV
  unfold vSweep
  by_cases hpos : 0 < V
  · have h1 : 0 ≤ V - 2 := by omega
    have h2 : 0 ≤ V := by omega
    have hne : V ≠ 0 := by omega
    rw [if_pos h1, if_pos h2, if_neg hne, sub_zero]
    have hsub : (evenIcc m).filter (fun x => V - 2 < x) =
        insert V ((evenIcc m).filter (fun x => V < x)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert, mem_evenIcc]
      constructor
      · rintro ⟨⟨hx1, hx2⟩, hlt⟩
        by_cases heq : x = V
        · exact Or.inl heq
        · exact Or.inr ⟨⟨hx1, hx2⟩, by omega⟩
      · rintro (rfl | ⟨⟨hx1, hx2⟩, hlt⟩)
        · exact ⟨hVprop, by omega⟩
        · exact ⟨⟨hx1, hx2⟩, by omega⟩
    have hnot : V ∉ (evenIcc m).filter (fun x => V < x) := by simp
    rw [hsub, Finset.sum_insert hnot]; ring
  · by_cases hzero : V = 0
    · subst hzero
      have h1 : ¬ (0 ≤ (0 : ℤ) - 2) := by omega
      have h2 : (0 : ℤ) ≤ 0 := le_rfl
      rw [if_neg h1, if_pos h2, if_pos rfl]
      have hpart : evenIcc m = insert 0
          ((evenIcc m).filter (fun x => x ≤ -2) ∪ (evenIcc m).filter (fun x => 0 < x)) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, mem_evenIcc]
        constructor
        · intro ⟨hx1, hx2⟩
          by_cases hz : x = 0
          · exact Or.inl hz
          · by_cases hp : 0 < x
            · exact Or.inr (Or.inr ⟨⟨hx1, hx2⟩, hp⟩)
            · exact Or.inr (Or.inl ⟨⟨hx1, hx2⟩, by omega⟩)
        · rintro (rfl | ⟨hx, _⟩ | ⟨hx, _⟩)
          · exact hVprop
          · exact hx
          · exact hx
      have hdisj : Disjoint ((evenIcc m).filter (fun x => x ≤ -2))
          ((evenIcc m).filter (fun x => 0 < x)) := by
        rw [Finset.disjoint_left]; intro x ha hb
        simp only [Finset.mem_filter] at ha hb; omega
      have hnot0 : (0 : ℤ) ∉ ((evenIcc m).filter (fun x => x ≤ -2) ∪
          (evenIcc m).filter (fun x => 0 < x)) := by
        simp only [Finset.mem_union, Finset.mem_filter]; omega
      conv_rhs => rw [hpart, Finset.sum_insert hnot0, Finset.sum_union hdisj]
      norm_num; ring
    · have h1 : ¬ (0 ≤ V - 2) := by omega
      have h2 : ¬ (0 ≤ V) := by omega
      rw [if_neg h1, if_neg h2, if_neg hzero, sub_zero]
      have hsub : (evenIcc m).filter (fun x => x ≤ V) =
          insert V ((evenIcc m).filter (fun x => x ≤ V - 2)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, mem_evenIcc]
        constructor
        · rintro ⟨⟨hx1, hx2⟩, hle⟩
          by_cases heq : x = V
          · exact Or.inl heq
          · exact Or.inr ⟨⟨hx1, hx2⟩, by omega⟩
        · rintro (rfl | ⟨⟨hx1, hx2⟩, hle⟩)
          · exact ⟨hVprop, le_rfl⟩
          · exact ⟨⟨hx1, hx2⟩, by omega⟩
      have hnot : V ∉ (evenIcc m).filter (fun x => x ≤ V - 2) := by simp
      rw [hsub, Finset.sum_insert hnot]; ring

/-- Telescoping sweep of a backward difference over `evenIccStep m` recovers `G w`. -/
theorem vSweep_telescoping (m : ℕ) (G : ℤ → R)
    (hsupp : ∀ x, x ∉ evenIccStep m → G x = 0)
    {w : ℤ} (hw : w ∈ evenIccStep m) :
    vSweep m (fun v => G (v - 2) - G v) w = G w := by
  have hwprop := mem_evenIccStep.1 hw
  have hw1 := mem_evenIcc.1 hwprop.1
  have hw2 := mem_evenIcc.1 hwprop.2
  simp only [zabs] at hw1 hw2
  unfold vSweep
  by_cases hnonneg : 0 ≤ w
  · rw [if_pos hnonneg, Finset.sum_sub_distrib]
    have hshift : ∑ v ∈ (evenIcc m).filter (fun x => w < x), G (v - 2) =
        ∑ u ∈ ((evenIcc m).filter (fun x => w < x)).image (fun x => x - 2), G u := by
      rw [Finset.sum_image]; intro a _ b _ hab; dsimp only at hab; omega
    rw [hshift]
    have hS1 : ((evenIcc m).filter (fun x => w < x)).image (fun x => x - 2) =
        insert w ((evenIccStep m).filter (fun x => w < x)) := by
      ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_insert,
        mem_evenIccStep, mem_evenIcc, zabs]
      constructor
      · rintro ⟨v, ⟨⟨hv1, hv2⟩, hlt⟩, rfl⟩
        by_cases heq : v - 2 = w
        · exact Or.inl heq
        · exact Or.inr ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩
      · rintro (hu | ⟨⟨⟨_, _⟩, ⟨hu3, hu4⟩⟩, hlt⟩)
        · rw [hu]; exact ⟨w + 2, ⟨hw2, by omega⟩, by omega⟩
        · exact ⟨u + 2, ⟨⟨hu3, hu4⟩, by omega⟩, by omega⟩
    have hS2 : (evenIcc m).filter (fun x => w < x) =
        insert (2 * (m : ℤ)) ((evenIccStep m).filter (fun x => w < x)) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_insert, mem_evenIccStep, mem_evenIcc, zabs]
      constructor
      · rintro ⟨⟨hu1, hu2⟩, hlt⟩
        by_cases htop : u = 2 * (m : ℤ)
        · exact Or.inl htop
        · exact Or.inr ⟨⟨⟨hu1, hu2⟩, ⟨by omega, by omega⟩⟩, hlt⟩
      · rintro (hu | ⟨⟨hu, _⟩, hlt⟩)
        · rw [hu]; exact ⟨⟨by omega, by omega⟩, by omega⟩
        · exact ⟨hu, hlt⟩
    have hnw : w ∉ (evenIccStep m).filter (fun x => w < x) := by simp
    have hntop : (2 * (m : ℤ)) ∉ (evenIccStep m).filter (fun x => w < x) := by
      simp only [Finset.mem_filter, mem_evenIccStep, mem_evenIcc, zabs]; omega
    have hGtop : G (2 * (m : ℤ)) = 0 :=
      hsupp _ (by rw [mem_evenIccStep, mem_evenIcc, mem_evenIcc]; simp only [zabs]; omega)
    rw [hS1, hS2, Finset.sum_insert hnw, Finset.sum_insert hntop, hGtop]; ring
  · rw [if_neg hnonneg, Finset.sum_sub_distrib]
    have hshift : ∑ v ∈ (evenIcc m).filter (fun x => x ≤ w), G (v - 2) =
        ∑ u ∈ ((evenIcc m).filter (fun x => x ≤ w)).image (fun x => x - 2), G u := by
      rw [Finset.sum_image]; intro a _ b _ hab; dsimp only at hab; omega
    rw [hshift]
    have hS1 : ((evenIcc m).filter (fun x => x ≤ w)).image (fun x => x - 2) =
        insert (-(2 * (m : ℤ)) - 2) ((evenIcc m).filter (fun x => x ≤ w - 2)) := by
      ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_insert, mem_evenIcc, zabs]
      constructor
      · rintro ⟨v, ⟨⟨hv1, hv2⟩, hle⟩, rfl⟩
        by_cases hbot : v = -(2 * (m : ℤ))
        · exact Or.inl (by omega)
        · exact Or.inr ⟨⟨by omega, by omega⟩, by omega⟩
      · rintro (hu | ⟨⟨hu1, hu2⟩, hle⟩)
        · rw [hu]; exact ⟨-(2 * (m : ℤ)), ⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
        · exact ⟨u + 2, ⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
    have hS2 : (evenIcc m).filter (fun x => x ≤ w) =
        insert w ((evenIcc m).filter (fun x => x ≤ w - 2)) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_insert, mem_evenIcc, zabs]
      constructor
      · rintro ⟨⟨hu1, hu2⟩, hle⟩
        by_cases heq : u = w
        · exact Or.inl heq
        · exact Or.inr ⟨⟨hu1, hu2⟩, by omega⟩
      · rintro (hu | ⟨hu, hle⟩)
        · rw [hu]; exact ⟨hw1, le_rfl⟩
        · exact ⟨hu, by omega⟩
    have hnbot : -(2 * (m : ℤ)) - 2 ∉ (evenIcc m).filter (fun x => x ≤ w - 2) := by
      simp only [Finset.mem_filter, mem_evenIcc, zabs]; omega
    have hnw : w ∉ (evenIcc m).filter (fun x => x ≤ w - 2) := by
      simp only [Finset.mem_filter]; omega
    have hGbot : G (-(2 * (m : ℤ)) - 2) = 0 :=
      hsupp _ (by rw [mem_evenIccStep, mem_evenIcc]; simp only [zabs]; omega)
    rw [hS1, hS2, Finset.sum_insert hnbot, Finset.sum_insert hnw, hGbot]; ring

/-- Backward difference of `uSweep` recovers `F - proj₁(F)` for `m ≥ 1`. -/
theorem uSweep_diff {m : ℕ} (hm : 1 ≤ m) (F : ℤ → R) {U : ℤ} (hU : U ∈ oddIcc m) :
    uSweep m F (U - 2) - uSweep m F U =
      F U - (if U = 1 then ∑ u ∈ oddIcc m, F u else 0) := by
  have hUprop := mem_oddIcc.1 hU
  unfold uSweep
  by_cases hgt : 1 < U
  · have h1 : 1 ≤ U - 2 := by omega
    have h2 : 1 ≤ U := by omega
    have hne : U ≠ 1 := by omega
    rw [if_pos h1, if_pos h2, if_neg hne, sub_zero]
    have hsub : (oddIcc m).filter (fun x => U - 2 < x) =
        insert U ((oddIcc m).filter (fun x => U < x)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert, mem_oddIcc]
      constructor
      · rintro ⟨⟨hx1, hx2⟩, hlt⟩
        by_cases heq : x = U
        · exact Or.inl heq
        · exact Or.inr ⟨⟨hx1, hx2⟩, by omega⟩
      · rintro (rfl | ⟨⟨hx1, hx2⟩, hlt⟩)
        · exact ⟨hUprop, by omega⟩
        · exact ⟨⟨hx1, hx2⟩, by omega⟩
    have hnot : U ∉ (oddIcc m).filter (fun x => U < x) := by simp
    rw [hsub, Finset.sum_insert hnot]; ring
  · by_cases hone : U = 1
    · subst hone
      have h1 : ¬ (1 ≤ (1 : ℤ) - 2) := by omega
      have h2 : (1 : ℤ) ≤ 1 := le_rfl
      rw [if_neg h1, if_pos h2, if_pos rfl]
      have hpart : oddIcc m = insert 1
          ((oddIcc m).filter (fun x => x ≤ -1) ∪ (oddIcc m).filter (fun x => 1 < x)) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, mem_oddIcc]
        constructor
        · intro ⟨hx1, hx2⟩
          by_cases hz : x = 1
          · exact Or.inl hz
          · by_cases hp : 1 < x
            · exact Or.inr (Or.inr ⟨⟨hx1, hx2⟩, hp⟩)
            · exact Or.inr (Or.inl ⟨⟨hx1, hx2⟩, by omega⟩)
        · rintro (rfl | ⟨hx, _⟩ | ⟨hx, _⟩)
          · exact hUprop
          · exact hx
          · exact hx
      have hdisj : Disjoint ((oddIcc m).filter (fun x => x ≤ -1))
          ((oddIcc m).filter (fun x => 1 < x)) := by
        rw [Finset.disjoint_left]; intro x ha hb
        simp only [Finset.mem_filter] at ha hb; omega
      have hnot1 : (1 : ℤ) ∉ ((oddIcc m).filter (fun x => x ≤ -1) ∪
          (oddIcc m).filter (fun x => 1 < x)) := by
        simp only [Finset.mem_union, Finset.mem_filter]; omega
      conv_rhs => rw [hpart, Finset.sum_insert hnot1, Finset.sum_union hdisj]
      norm_num; ring
    · have h1 : ¬ (1 ≤ U - 2) := by omega
      have h2 : ¬ (1 ≤ U) := by omega
      rw [if_neg h1, if_neg h2, if_neg hone, sub_zero]
      have hsub : (oddIcc m).filter (fun x => x ≤ U) =
          insert U ((oddIcc m).filter (fun x => x ≤ U - 2)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, mem_oddIcc]
        constructor
        · rintro ⟨⟨hx1, hx2⟩, hle⟩
          by_cases heq : x = U
          · exact Or.inl heq
          · exact Or.inr ⟨⟨hx1, hx2⟩, by omega⟩
        · rintro (rfl | ⟨⟨hx1, hx2⟩, hle⟩)
          · exact ⟨hUprop, le_rfl⟩
          · exact ⟨⟨hx1, hx2⟩, by omega⟩
      have hnot : U ∉ (oddIcc m).filter (fun x => x ≤ U - 2) := by simp
      rw [hsub, Finset.sum_insert hnot]; ring

/-- Telescoping sweep of a backward difference over `oddIccStep m` recovers `G w`. -/
theorem uSweep_telescoping {m : ℕ} (hm : 1 ≤ m) (G : ℤ → R)
    (hsupp : ∀ x, x ∉ oddIccStep m → G x = 0)
    {w : ℤ} (hw : w ∈ oddIccStep m) :
    uSweep m (fun u => G (u - 2) - G u) w = G w := by
  have hwprop := mem_oddIccStep.1 hw
  have hw1 := mem_oddIcc.1 hwprop.1
  have hw2 := mem_oddIcc.1 hwprop.2
  simp only [zabs] at hw1 hw2
  unfold uSweep
  by_cases hge1 : 1 ≤ w
  · rw [if_pos hge1, Finset.sum_sub_distrib]
    have hshift : ∑ u ∈ (oddIcc m).filter (fun x => w < x), G (u - 2) =
        ∑ v ∈ ((oddIcc m).filter (fun x => w < x)).image (fun x => x - 2), G v := by
      rw [Finset.sum_image]; intro a _ b _ hab; dsimp only at hab; omega
    rw [hshift]
    have hS1 : ((oddIcc m).filter (fun x => w < x)).image (fun x => x - 2) =
        insert w ((oddIccStep m).filter (fun x => w < x)) := by
      ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_insert,
        mem_oddIccStep, mem_oddIcc, zabs]
      constructor
      · rintro ⟨v, ⟨⟨hv1, hv2⟩, hlt⟩, rfl⟩
        by_cases heq : v - 2 = w
        · exact Or.inl heq
        · exact Or.inr ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩
      · rintro (hu | ⟨⟨⟨_, _⟩, ⟨hu3, hu4⟩⟩, hlt⟩)
        · rw [hu]; exact ⟨w + 2, ⟨hw2, by omega⟩, by omega⟩
        · exact ⟨u + 2, ⟨⟨hu3, hu4⟩, by omega⟩, by omega⟩
    have hS2 : (oddIcc m).filter (fun x => w < x) =
        insert (2 * (m : ℤ) - 1) ((oddIccStep m).filter (fun x => w < x)) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_insert, mem_oddIccStep, mem_oddIcc, zabs]
      constructor
      · rintro ⟨⟨hu1, hu2⟩, hlt⟩
        by_cases htop : u = 2 * (m : ℤ) - 1
        · exact Or.inl htop
        · exact Or.inr ⟨⟨⟨hu1, hu2⟩, ⟨by omega, by omega⟩⟩, hlt⟩
      · rintro (hu | ⟨⟨hu, _⟩, hlt⟩)
        · rw [hu]; exact ⟨⟨by omega, by omega⟩, by omega⟩
        · exact ⟨hu, hlt⟩
    have hnw : w ∉ (oddIccStep m).filter (fun x => w < x) := by simp
    have hntop : (2 * (m : ℤ) - 1) ∉ (oddIccStep m).filter (fun x => w < x) := by
      simp only [Finset.mem_filter, mem_oddIccStep, mem_oddIcc, zabs]; omega
    have hGtop : G (2 * (m : ℤ) - 1) = 0 :=
      hsupp _ (by rw [mem_oddIccStep, mem_oddIcc, mem_oddIcc]; simp only [zabs]; omega)
    rw [hS1, hS2, Finset.sum_insert hnw, Finset.sum_insert hntop, hGtop]; ring
  · rw [if_neg hge1, Finset.sum_sub_distrib]
    have hshift : ∑ u ∈ (oddIcc m).filter (fun x => x ≤ w), G (u - 2) =
        ∑ v ∈ ((oddIcc m).filter (fun x => x ≤ w)).image (fun x => x - 2), G v := by
      rw [Finset.sum_image]; intro a _ b _ hab; dsimp only at hab; omega
    rw [hshift]
    have hS1 : ((oddIcc m).filter (fun x => x ≤ w)).image (fun x => x - 2) =
        insert (-(2 * (m : ℤ) - 1) - 2) ((oddIcc m).filter (fun x => x ≤ w - 2)) := by
      ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_insert, mem_oddIcc, zabs]
      constructor
      · rintro ⟨v, ⟨⟨hv1, hv2⟩, hle⟩, rfl⟩
        by_cases hbot : v = -(2 * (m : ℤ) - 1)
        · exact Or.inl (by omega)
        · exact Or.inr ⟨⟨by omega, by omega⟩, by omega⟩
      · rintro (hu | ⟨⟨hu1, hu2⟩, hle⟩)
        · rw [hu]; exact ⟨-(2 * (m : ℤ) - 1), ⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
        · exact ⟨u + 2, ⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
    have hS2 : (oddIcc m).filter (fun x => x ≤ w) =
        insert w ((oddIcc m).filter (fun x => x ≤ w - 2)) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_insert, mem_oddIcc, zabs]
      constructor
      · rintro ⟨⟨hu1, hu2⟩, hle⟩
        by_cases heq : u = w
        · exact Or.inl heq
        · exact Or.inr ⟨⟨hu1, hu2⟩, by omega⟩
      · rintro (hu | ⟨hu, hle⟩)
        · rw [hu]; exact ⟨hw1, le_rfl⟩
        · exact ⟨hu, by omega⟩
    have hnbot : -(2 * (m : ℤ) - 1) - 2 ∉ (oddIcc m).filter (fun x => x ≤ w - 2) := by
      simp only [Finset.mem_filter, mem_oddIcc, zabs]; omega
    have hnw : w ∉ (oddIcc m).filter (fun x => x ≤ w - 2) := by
      simp only [Finset.mem_filter]; omega
    have hGbot : G (-(2 * (m : ℤ) - 1) - 2) = 0 :=
      hsupp _ (by rw [mem_oddIccStep, mem_oddIcc]; simp only [zabs]; omega)
    rw [hS1, hS2, Finset.sum_insert hnbot, Finset.sum_insert hnw, hGbot]; ring

end SweepLemmas

section ContractingHomotopy

variable (m : ℕ) (R : Type*) [CommRing R]

/-- Zero-extended evaluation on 0-chains. -/
def eval0 (f : Chain0 m R) (x : Coord) : R :=
  if hx : x ∈ SFinset m then f ⟨x, hx⟩ else 0

private lemma eval0_add (f g : Chain0 m R) (x : Coord) :
    eval0 m R (f + g) x = eval0 m R f x + eval0 m R g x := by
  unfold eval0; split_ifs <;> simp

private lemma eval0_smul (r : R) (f : Chain0 m R) (x : Coord) :
    eval0 m R (r • f) x = r * eval0 m R f x := by
  unfold eval0; split_ifs <;> simp

private lemma eval1_add' (f g : Chain1 m R) (dir : EdgeDir) (x : Coord) :
    eval1 m R (f + g) dir x = eval1 m R f dir x + eval1 m R g dir x := by
  unfold eval1; split_ifs <;> simp

private lemma eval1_smul' (r : R) (f : Chain1 m R) (dir : EdgeDir) (x : Coord) :
    eval1 m R (r • f) dir x = r * eval1 m R f dir x := by
  unfold eval1; split_ifs <;> simp

private lemma eval2_add' (f g : Chain2 m R) (dir : FaceDir) (x : Coord) :
    eval2 m R (f + g) dir x = eval2 m R f dir x + eval2 m R g dir x := by
  unfold eval2; split_ifs <;> simp

private lemma eval2_smul' (r : R) (f : Chain2 m R) (dir : FaceDir) (x : Coord) :
    eval2 m R (r • f) dir x = r * eval2 m R f dir x := by
  unfold eval2; split_ifs <;> simp

-- =============================================================================
-- STEP 1: V-HOMOTOPY (contracts K(S_{2m}) onto the 2D slice {V = 0})
-- =============================================================================

def hV0 : Chain0 m R →ₗ[R] Chain1 m R where
  toFun f e := match e.1.1 with
    | .v => vSweep m (fun v' => eval0 m R f (e.1.2.1, v', e.1.2.2.2)) e.1.2.2.1
    | _ => 0
  map_add' f g := by
    funext ⟨⟨dir, x⟩, _⟩; cases dir <;> simp [eval0_add, vSweep_add]
  map_smul' r f := by
    funext ⟨⟨dir, x⟩, _⟩; cases dir <;> simp [eval0_smul, vSweep_smul]

def hV1 : Chain1 m R →ₗ[R] Chain2 m R where
  toFun g c := match c.1.1 with
    | .uv => -vSweep m (fun v' => eval1 m R g .u (c.1.2.1, v', c.1.2.2.2)) c.1.2.2.1
    | .vz => vSweep m (fun v' => eval1 m R g .z (c.1.2.1, v', c.1.2.2.2)) c.1.2.2.1
    | .uz => 0
  map_add' f g := by
    funext ⟨⟨dir, x⟩, _⟩; cases dir <;> simp only [Pi.add_apply, eval1_add', vSweep_add] <;> ring
  map_smul' r f := by
    funext ⟨⟨dir, x⟩, _⟩; cases dir <;> simp [eval1_smul', vSweep_smul]

def hV2 : Chain2 m R →ₗ[R] Chain3 m R where
  toFun h c := -vSweep m (fun v' => eval2 m R h .uz (c.1.1, v', c.1.2.2)) c.1.2.1
  map_add' f g := by
    funext c; simp only [Pi.add_apply, eval2_add', vSweep_add]; ring
  map_smul' r f := by
    funext c; simp [eval2_smul', vSweep_smul]

def pV0 : Chain0 m R →ₗ[R] Chain0 m R where
  toFun f v := if v.1.2.1 = 0 then ∑ v' ∈ evenIcc m, eval0 m R f (v.1.1, v', v.1.2.2) else 0
  map_add' f g := by
    funext v; simp only [Pi.add_apply]; split_ifs <;> simp [eval0_add, Finset.sum_add_distrib]
  map_smul' r f := by
    funext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp [eval0_smul, Finset.mul_sum]

def pV1 : Chain1 m R →ₗ[R] Chain1 m R where
  toFun g e := match e.1.1 with
    | .u => if e.1.2.2.1 = 0 then ∑ v' ∈ evenIcc m, eval1 m R g .u (e.1.2.1, v', e.1.2.2.2) else 0
    | .z => if e.1.2.2.1 = 0 then ∑ v' ∈ evenIcc m, eval1 m R g .z (e.1.2.1, v', e.1.2.2.2) else 0
    | .v => 0
  map_add' f g := by
    funext ⟨⟨dir, x⟩, _⟩; cases dir <;> simp only [Pi.add_apply] <;> (try split_ifs) <;> simp [eval1_add', Finset.sum_add_distrib]
  map_smul' r f := by
    funext ⟨⟨dir, x⟩, _⟩; cases dir <;> simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> (try split_ifs) <;> simp [eval1_smul', Finset.mul_sum]

def pV2 : Chain2 m R →ₗ[R] Chain2 m R where
  toFun h c := match c.1.1 with
    | .uz => if c.1.2.2.1 = 0 then ∑ v' ∈ evenIcc m, eval2 m R h .uz (c.1.2.1, v', c.1.2.2.2) else 0
    | _ => 0
  map_add' f g := by
    funext ⟨⟨dir, x⟩, _⟩; cases dir <;> simp only [Pi.add_apply] <;> (try split_ifs) <;> simp [eval2_add', Finset.sum_add_distrib]
  map_smul' r f := by
    funext ⟨⟨dir, x⟩, _⟩; cases dir <;> simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> (try split_ifs) <;> simp [eval2_smul', Finset.mul_sum]

-- Convexity-vanishing helpers: outside EFinset / FFinset / CubesFinset, sweeps automatically vanish!
private theorem eval1_hV0_v (f : Chain0 m R) (U w Z : ℤ) (hw : w % 2 = 0) :
    eval1 m R (hV0 m R f) .v (U, w, Z) = vSweep m (fun v' => eval0 m R f (U, v', Z)) w := by
  unfold eval1
  split_ifs with he
  · rfl
  · symm
    rw [mem_EFinset_v] at he
    refine vSweep_eq_zero m _ w ?_ ?_
    · intro h0 v' hv' hlt
      unfold eval0; split_ifs with hmem
      · exfalso
        have hv'e := (mem_evenIcc.1 hv').1
        have h1 : (U, w, Z) ∈ SFinset m := mem_SFinset_of_abs_V_le hmem hw (by simp only [zabs]; omega)
        have h2 : (U, w + 2, Z) ∈ SFinset m :=
          mem_SFinset_of_abs_V_le hmem (by omega) (by simp only [zabs]; omega)
        exact he ⟨h1, h2⟩
      · rfl
    · intro h0 v' hv' hle
      unfold eval0; split_ifs with hmem
      · exfalso
        have h1 : (U, w, Z) ∈ SFinset m := mem_SFinset_of_abs_V_le hmem hw (by simp only [zabs]; omega)
        have h2 : (U, w + 2, Z) ∈ SFinset m :=
          mem_SFinset_of_abs_V_le hmem (by omega) (by simp only [zabs]; omega)
        exact he ⟨h1, h2⟩
      · rfl

private theorem eval2_hV1_uv (g : Chain1 m R) (U w Z : ℤ) (hw : w % 2 = 0) :
    eval2 m R (hV1 m R g) .uv (U, w, Z) =
      -vSweep m (fun v' => eval1 m R g .u (U, v', Z)) w := by
  unfold eval2
  split_ifs with hf
  · rfl
  · symm; rw [neg_eq_zero]
    simp only [mem_FFinset_uv] at hf
    refine vSweep_eq_zero m _ w ?_ ?_
    · intro h0 v' hv' hlt
      unfold eval1; split_ifs with he
      · exfalso; simp only [mem_EFinset_u] at he
        have hv'e := (mem_evenIcc.1 hv').1
        exact hf ⟨mem_SFinset_of_abs_V_le he.1 hw (by simp only [zabs]; omega),
                  mem_SFinset_of_abs_V_le he.2 hw (by simp only [zabs]; omega),
                  mem_SFinset_of_abs_V_le he.1 (by omega) (by simp only [zabs]; omega),
                  mem_SFinset_of_abs_V_le he.2 (by omega) (by simp only [zabs]; omega)⟩
      · rfl
    · intro h0 v' hv' hle
      unfold eval1; split_ifs with he
      · exfalso; simp only [mem_EFinset_u] at he
        have hv'e := (mem_evenIcc.1 hv').1
        exact hf ⟨mem_SFinset_of_abs_V_le he.1 hw (by simp only [zabs]; omega),
                  mem_SFinset_of_abs_V_le he.2 hw (by simp only [zabs]; omega),
                  mem_SFinset_of_abs_V_le he.1 (by omega) (by simp only [zabs]; omega),
                  mem_SFinset_of_abs_V_le he.2 (by omega) (by simp only [zabs]; omega)⟩
      · rfl

private theorem eval2_hV1_vz (g : Chain1 m R) (U w Z : ℤ) (hw : w % 2 = 0) :
    eval2 m R (hV1 m R g) .vz (U, w, Z) =
      vSweep m (fun v' => eval1 m R g .z (U, v', Z)) w := by
  unfold eval2
  split_ifs with hf
  · rfl
  · symm
    simp only [mem_FFinset_vz] at hf
    refine vSweep_eq_zero m _ w ?_ ?_
    · intro h0 v' hv' hlt
      unfold eval1; split_ifs with he
      · exfalso; simp only [mem_EFinset_z] at he
        have hv'e := (mem_evenIcc.1 hv').1
        exact hf ⟨mem_SFinset_of_abs_V_le he.1 hw (by simp only [zabs]; omega),
                  mem_SFinset_of_abs_V_le he.1 (by omega) (by simp only [zabs]; omega),
                  mem_SFinset_of_abs_V_le he.2 hw (by simp only [zabs]; omega),
                  mem_SFinset_of_abs_V_le he.2 (by omega) (by simp only [zabs]; omega)⟩
      · rfl
    · intro h0 v' hv' hle
      unfold eval1; split_ifs with he
      · exfalso; simp only [mem_EFinset_z] at he
        have hv'e := (mem_evenIcc.1 hv').1
        exact hf ⟨mem_SFinset_of_abs_V_le he.1 hw (by simp only [zabs]; omega),
                  mem_SFinset_of_abs_V_le he.1 (by omega) (by simp only [zabs]; omega),
                  mem_SFinset_of_abs_V_le he.2 hw (by simp only [zabs]; omega),
                  mem_SFinset_of_abs_V_le he.2 (by omega) (by simp only [zabs]; omega)⟩
      · rfl

private theorem eval3_hV2 (h : Chain2 m R) (U w Z : ℤ) (hw : w % 2 = 0) :
    eval3 m R (hV2 m R h) (U, w, Z) =
      -vSweep m (fun v' => eval2 m R h .uz (U, v', Z)) w := by
  unfold eval3
  split_ifs with hc
  · rfl
  · symm; rw [neg_eq_zero]
    simp only [mem_CubesFinset_iff, mem_FFinset_uv] at hc
    refine vSweep_eq_zero m _ w ?_ ?_
    · intro h0 v' hv' hlt
      unfold eval2; split_ifs with hf
      · exfalso; simp only [mem_FFinset_uz] at hf
        have hv'e := (mem_evenIcc.1 hv').1
        exact hc ⟨⟨mem_SFinset_of_abs_V_le hf.1 hw (by simp only [zabs]; omega),
                   mem_SFinset_of_abs_V_le hf.2.1 hw (by simp only [zabs]; omega),
                   mem_SFinset_of_abs_V_le hf.1 (by omega) (by simp only [zabs]; omega),
                   mem_SFinset_of_abs_V_le hf.2.1 (by omega) (by simp only [zabs]; omega)⟩,
                  ⟨mem_SFinset_of_abs_V_le hf.2.2.1 hw (by simp only [zabs]; omega),
                   mem_SFinset_of_abs_V_le hf.2.2.2 hw (by simp only [zabs]; omega),
                   mem_SFinset_of_abs_V_le hf.2.2.1 (by omega) (by simp only [zabs]; omega),
                   mem_SFinset_of_abs_V_le hf.2.2.2 (by omega) (by simp only [zabs]; omega)⟩⟩
      · rfl
    · intro h0 v' hv' hle
      unfold eval2; split_ifs with hf
      · exfalso; simp only [mem_FFinset_uz] at hf
        have hv'e := (mem_evenIcc.1 hv').1
        exact hc ⟨⟨mem_SFinset_of_abs_V_le hf.1 hw (by simp only [zabs]; omega),
                   mem_SFinset_of_abs_V_le hf.2.1 hw (by simp only [zabs]; omega),
                   mem_SFinset_of_abs_V_le hf.1 (by omega) (by simp only [zabs]; omega),
                   mem_SFinset_of_abs_V_le hf.2.1 (by omega) (by simp only [zabs]; omega)⟩,
                  ⟨mem_SFinset_of_abs_V_le hf.2.2.1 hw (by simp only [zabs]; omega),
                   mem_SFinset_of_abs_V_le hf.2.2.2 hw (by simp only [zabs]; omega),
                   mem_SFinset_of_abs_V_le hf.2.2.1 (by omega) (by simp only [zabs]; omega),
                   mem_SFinset_of_abs_V_le hf.2.2.2 (by omega) (by simp only [zabs]; omega)⟩⟩
      · rfl

private theorem V_mem_evenIcc {U V Z : ℤ} (h : (U, V, Z) ∈ SFinset m) : V ∈ evenIcc m := by
  have hp := mem_SFinset_prop.1 h
  rw [mem_evenIcc]; simp only [zabs] at hp ⊢; split_ifs at hp <;> omega

private theorem V_mem_evenIccStep {U V Z : ℤ} (h : (EdgeDir.v, (U, V, Z)) ∈ EFinset m) :
    V ∈ evenIccStep m := by
  rw [mem_EFinset_v] at h
  rw [mem_evenIccStep]
  exact ⟨V_mem_evenIcc m h.1, V_mem_evenIcc m h.2⟩

private theorem eval0_d1 (g : Chain1 m R) (U V Z : ℤ) :
    eval0 m R (d1 m R g) (U, V, Z) =
      (eval1 m R g .u (U - 2, V, Z) - eval1 m R g .u (U, V, Z)) +
      (eval1 m R g .v (U, V - 2, Z) - eval1 m R g .v (U, V, Z)) +
      (eval1 m R g .z (U, V, Z - 2) - eval1 m R g .z (U, V, Z)) := by
  unfold eval0
  split_ifs with hv
  · rfl
  · have h1 : (EdgeDir.u, (U - 2, V, Z)) ∉ EFinset m := by
      rw [mem_EFinset_u]; intro h; exact hv (by simpa using h.2)
    have h2 : (EdgeDir.u, (U, V, Z)) ∉ EFinset m := by
      rw [mem_EFinset_u]; intro h; exact hv h.1
    have h3 : (EdgeDir.v, (U, V - 2, Z)) ∉ EFinset m := by
      rw [mem_EFinset_v]; intro h; exact hv (by simpa using h.2)
    have h4 : (EdgeDir.v, (U, V, Z)) ∉ EFinset m := by
      rw [mem_EFinset_v]; intro h; exact hv h.1
    have h5 : (EdgeDir.z, (U, V, Z - 2)) ∉ EFinset m := by
      rw [mem_EFinset_z]; intro h; exact hv (by simpa using h.2)
    have h6 : (EdgeDir.z, (U, V, Z)) ∉ EFinset m := by
      rw [mem_EFinset_z]; intro h; exact hv h.1
    simp [eval1, h1, h2, h3, h4, h5, h6]

/-- V-homotopy identity in degree 0: `∂₁ ∘ hV₀ = id - pV₀`. -/
theorem hV_deg0 (f : Chain0 m R) :
    d1 m R (hV0 m R f) = f - pV0 m R f := by
  funext ⟨⟨U, V, Z⟩, hv⟩
  have hVe : V % 2 = 0 := (mem_evenIcc.1 (V_mem_evenIcc m hv)).1
  have hu0 : ∀ x, eval1 m R (hV0 m R f) .u x = 0 := fun x => by unfold eval1; split_ifs <;> rfl
  have hz0 : ∀ x, eval1 m R (hV0 m R f) .z x = 0 := fun x => by unfold eval1; split_ifs <;> rfl
  change (eval1 m R (hV0 m R f) .u (U - 2, V, Z) - eval1 m R (hV0 m R f) .u (U, V, Z)) +
         (eval1 m R (hV0 m R f) .v (U, V - 2, Z) - eval1 m R (hV0 m R f) .v (U, V, Z)) +
         (eval1 m R (hV0 m R f) .z (U, V, Z - 2) - eval1 m R (hV0 m R f) .z (U, V, Z)) = _
  rw [hu0, hu0, hz0, hz0, eval1_hV0_v m R f U (V - 2) Z (by omega),
    eval1_hV0_v m R f U V Z hVe]
  simp only [sub_self, zero_add, add_zero]
  rw [vSweep_diff m _ (V_mem_evenIcc m hv)]
  simp [eval0, hv, pV0]

/-- V-homotopy identity in degree 1: `∂₂ ∘ hV₁ + hV₀ ∘ ∂₁ = id - pV₁`. -/
theorem hV_deg1 (g : Chain1 m R) :
    d2 m R (hV1 m R g) + hV0 m R (d1 m R g) = g - pV1 m R g := by
  funext ⟨⟨dir, ⟨U, V, Z⟩⟩, he⟩
  have huz0 : ∀ x, eval2 m R (hV1 m R g) .uz x = 0 := fun x => by unfold eval2; split_ifs <;> rfl
  cases dir
  · have hv0 : (U, V, Z) ∈ SFinset m := (mem_EFinset_u.1 he).1
    have hVe : V % 2 = 0 := (mem_evenIcc.1 (V_mem_evenIcc m hv0)).1
    change ((eval2 m R (hV1 m R g) .uv (U, V, Z) - eval2 m R (hV1 m R g) .uv (U, V - 2, Z)) +
            (eval2 m R (hV1 m R g) .uz (U, V, Z) - eval2 m R (hV1 m R g) .uz (U, V, Z - 2))) + 0 = _
    rw [huz0, huz0, eval2_hV1_uv m R g U V Z hVe, eval2_hV1_uv m R g U (V - 2) Z (by omega)]
    have hdiff := vSweep_diff m (fun v' => eval1 m R g .u (U, v', Z)) (V_mem_evenIcc m hv0)
    simp only [Pi.sub_apply, pV1, LinearMap.coe_mk, AddHom.coe_mk]
    have hg : eval1 m R g .u (U, V, Z) = g ⟨(EdgeDir.u, (U, V, Z)), he⟩ := by simp [eval1, he]
    rw [← hg, ← hdiff]; ring
  · have hVe : V % 2 = 0 := (mem_evenIcc.1 (V_mem_evenIcc m (mem_EFinset_v.1 he).1)).1
    change ((eval2 m R (hV1 m R g) .uv (U - 2, V, Z) - eval2 m R (hV1 m R g) .uv (U, V, Z)) +
            (eval2 m R (hV1 m R g) .vz (U, V, Z) - eval2 m R (hV1 m R g) .vz (U, V, Z - 2))) +
            vSweep m (fun v' => eval0 m R (d1 m R g) (U, v', Z)) V = _
    rw [eval2_hV1_uv m R g (U - 2) V Z hVe, eval2_hV1_uv m R g U V Z hVe,
        eval2_hV1_vz m R g U V Z hVe, eval2_hV1_vz m R g U V (Z - 2) hVe]
    have hcongr : (fun v' => eval0 m R (d1 m R g) (U, v', Z)) =
        (fun v' => ((eval1 m R g .u (U - 2, v', Z) - eval1 m R g .u (U, v', Z)) +
                    (eval1 m R g .v (U, v' - 2, Z) - eval1 m R g .v (U, v', Z))) +
                   (eval1 m R g .z (U, v', Z - 2) - eval1 m R g .z (U, v', Z))) := by
      funext v'; exact eval0_d1 m R g U v' Z
    have htel := vSweep_telescoping m (fun v' => eval1 m R g .v (U, v', Z))
      (fun x hx => by
        unfold eval1; split_ifs with hmem
        · exact absurd (V_mem_evenIccStep m hmem) hx
        · rfl)
      (V_mem_evenIccStep m he)
    rw [hcongr, vSweep_add, vSweep_add, htel, vSweep_sub, vSweep_sub]
    simp only [Pi.sub_apply, pV1, LinearMap.coe_mk, AddHom.coe_mk, sub_zero]
    have hg : eval1 m R g .v (U, V, Z) = g ⟨(EdgeDir.v, (U, V, Z)), he⟩ := by simp [eval1, he]
    rw [← hg]; ring
  · have hv0 : (U, V, Z) ∈ SFinset m := (mem_EFinset_z.1 he).1
    have hVe : V % 2 = 0 := (mem_evenIcc.1 (V_mem_evenIcc m hv0)).1
    change ((eval2 m R (hV1 m R g) .uz (U - 2, V, Z) - eval2 m R (hV1 m R g) .uz (U, V, Z)) +
            (eval2 m R (hV1 m R g) .vz (U, V - 2, Z) - eval2 m R (hV1 m R g) .vz (U, V, Z))) + 0 = _
    rw [huz0, huz0, eval2_hV1_vz m R g U (V - 2) Z (by omega), eval2_hV1_vz m R g U V Z hVe]
    have hdiff := vSweep_diff m (fun v' => eval1 m R g .z (U, v', Z)) (V_mem_evenIcc m hv0)
    simp only [Pi.sub_apply, pV1, LinearMap.coe_mk, AddHom.coe_mk]
    have hg : eval1 m R g .z (U, V, Z) = g ⟨(EdgeDir.z, (U, V, Z)), he⟩ := by simp [eval1, he]
    rw [← hg, ← hdiff]; ring

/-- V-homotopy identity in degree 2: `∂₃ ∘ hV₂ + hV₁ ∘ ∂₂ = id - pV₂`. -/
theorem hV_deg2 (h : Chain2 m R) :
    d3 m R (hV2 m R h) + hV1 m R (d2 m R h) = h - pV2 m R h := by
  funext ⟨⟨dir, ⟨U, V, Z⟩⟩, hf⟩
  cases dir
  · have hf' := mem_FFinset_uv.1 hf
    have hVstep : V ∈ evenIccStep m := by
      rw [mem_evenIccStep]; exact ⟨V_mem_evenIcc m hf'.1, V_mem_evenIcc m hf'.2.2.1⟩
    have hVe : V % 2 = 0 := (mem_evenIcc.1 (V_mem_evenIcc m hf'.1)).1
    change (eval3 m R (hV2 m R h) (U, V, Z - 2) - eval3 m R (hV2 m R h) (U, V, Z)) +
           (-vSweep m (fun v' => eval1 m R (d2 m R h) .u (U, v', Z)) V) = _
    rw [eval3_hV2 m R h U V (Z - 2) hVe, eval3_hV2 m R h U V Z hVe]
    have hcongr : (fun v' => eval1 m R (d2 m R h) .u (U, v', Z)) =
        (fun v' => (eval2 m R h .uv (U, v', Z) - eval2 m R h .uv (U, v' - 2, Z)) +
                   (eval2 m R h .uz (U, v', Z) - eval2 m R h .uz (U, v', Z - 2))) := by
      funext v'; exact eval1_d2_u h U v' Z
    rw [hcongr, vSweep_add]
    have hneg : vSweep m (fun v' => eval2 m R h .uv (U, v', Z) - eval2 m R h .uv (U, v' - 2, Z)) V =
        -vSweep m (fun v' => eval2 m R h .uv (U, v' - 2, Z) - eval2 m R h .uv (U, v', Z)) V := by
      have : (fun v' => eval2 m R h .uv (U, v', Z) - eval2 m R h .uv (U, v' - 2, Z)) =
          (fun v' => (-1 : R) * (eval2 m R h .uv (U, v' - 2, Z) - eval2 m R h .uv (U, v', Z))) := by
        funext v'; ring
      rw [this, vSweep_smul]; ring
    have htel := vSweep_telescoping m (fun v' => eval2 m R h .uv (U, v', Z))
      (fun x hx => by
        unfold eval2; split_ifs with hmem
        · exfalso; rw [mem_FFinset_uv] at hmem
          exact hx (by rw [mem_evenIccStep]; exact ⟨V_mem_evenIcc m hmem.1, V_mem_evenIcc m hmem.2.2.1⟩)
        · rfl)
      hVstep
    rw [hneg, htel, vSweep_sub]
    simp only [Pi.sub_apply, pV2, LinearMap.coe_mk, AddHom.coe_mk, sub_zero]
    have hh : eval2 m R h .uv (U, V, Z) = h ⟨(FaceDir.uv, (U, V, Z)), hf⟩ := by simp [eval2, hf]
    rw [← hh]; ring
  · have hv0 : (U, V, Z) ∈ SFinset m := (mem_FFinset_uz.1 hf).1
    have hVe : V % 2 = 0 := (mem_evenIcc.1 (V_mem_evenIcc m hv0)).1
    change (eval3 m R (hV2 m R h) (U, V, Z) - eval3 m R (hV2 m R h) (U, V - 2, Z)) + 0 = _
    rw [eval3_hV2 m R h U V Z hVe, eval3_hV2 m R h U (V - 2) Z (by omega)]
    have hdiff := vSweep_diff m (fun v' => eval2 m R h .uz (U, v', Z)) (V_mem_evenIcc m hv0)
    simp only [Pi.sub_apply, pV2, LinearMap.coe_mk, AddHom.coe_mk]
    have hh : eval2 m R h .uz (U, V, Z) = h ⟨(FaceDir.uz, (U, V, Z)), hf⟩ := by simp [eval2, hf]
    rw [← hh, ← hdiff]; ring
  · have hf' := mem_FFinset_vz.1 hf
    have hVstep : V ∈ evenIccStep m := by
      rw [mem_evenIccStep]; exact ⟨V_mem_evenIcc m hf'.1, V_mem_evenIcc m hf'.2.1⟩
    have hVe : V % 2 = 0 := (mem_evenIcc.1 (V_mem_evenIcc m hf'.1)).1
    change (eval3 m R (hV2 m R h) (U - 2, V, Z) - eval3 m R (hV2 m R h) (U, V, Z)) +
           vSweep m (fun v' => eval1 m R (d2 m R h) .z (U, v', Z)) V = _
    rw [eval3_hV2 m R h (U - 2) V Z hVe, eval3_hV2 m R h U V Z hVe]
    have hcongr : (fun v' => eval1 m R (d2 m R h) .z (U, v', Z)) =
        (fun v' => (eval2 m R h .uz (U - 2, v', Z) - eval2 m R h .uz (U, v', Z)) +
                   (eval2 m R h .vz (U, v' - 2, Z) - eval2 m R h .vz (U, v', Z))) := by
      funext v'; exact eval1_d2_z h U v' Z
    rw [hcongr, vSweep_add, vSweep_sub]
    have htel := vSweep_telescoping m (fun v' => eval2 m R h .vz (U, v', Z))
      (fun x hx => by
        unfold eval2; split_ifs with hmem
        · exfalso; rw [mem_FFinset_vz] at hmem
          exact hx (by rw [mem_evenIccStep]; exact ⟨V_mem_evenIcc m hmem.1, V_mem_evenIcc m hmem.2.1⟩)
        · rfl)
      hVstep
    rw [htel]
    simp only [Pi.sub_apply, pV2, LinearMap.coe_mk, AddHom.coe_mk, sub_zero]
    have hh : eval2 m R h .vz (U, V, Z) = h ⟨(FaceDir.vz, (U, V, Z)), hf⟩ := by simp [eval2, hf]
    rw [← hh]; ring

/-- V-homotopy identity in degree 3: `hV₂ ∘ ∂₃ = id`. -/
theorem hV_deg3 (c : Chain3 m R) :
    hV2 m R (d3 m R c) = c := by
  funext ⟨⟨U, V, Z⟩, hc⟩
  have hc' := (mem_CubesFinset_iff.1 hc).1
  rw [mem_FFinset_uv] at hc'
  have hVstep : V ∈ evenIccStep m := by
    rw [mem_evenIccStep]; exact ⟨V_mem_evenIcc m hc'.1, V_mem_evenIcc m hc'.2.2.1⟩
  change -vSweep m (fun v' => eval2 m R (d3 m R c) .uz (U, v', Z)) V = _
  have hcongr : (fun v' => eval2 m R (d3 m R c) .uz (U, v', Z)) =
      (fun v' => (-1 : R) * (eval3 m R c (U, v' - 2, Z) - eval3 m R c (U, v', Z))) := by
    funext v'; rw [eval2_d3_uz]; ring
  rw [hcongr, vSweep_smul]
  have htel := vSweep_telescoping m (fun v' => eval3 m R c (U, v', Z))
    (fun x hx => by
      unfold eval3; split_ifs with hmem
      · exfalso
        have hf := (mem_CubesFinset_iff.1 hmem).1
        rw [mem_FFinset_uv] at hf
        exact hx (by rw [mem_evenIccStep]; exact ⟨V_mem_evenIcc m hf.1, V_mem_evenIcc m hf.2.2.1⟩)
      · rfl)
    hVstep
  rw [htel]
  have hcc : eval3 m R c (U, V, Z) = c ⟨(U, V, Z), hc⟩ := by simp [eval3, hc]
  rw [← hcc]; ring

-- =============================================================================
-- STEP 2: U-HOMOTOPY ON {V = 0} (contracts {V = 0} onto the 1D axis {U = 1, V = 0})
-- =============================================================================

def hU0 : Chain0 m R →ₗ[R] Chain1 m R where
  toFun f e := match e.1.1 with
    | .u => if e.1.2.2.1 = 0 then uSweep m (fun u' => eval0 m R f (u', 0, e.1.2.2.2)) e.1.2.1 else 0
    | _ => 0
  map_add' f g := by
    funext ⟨⟨dir, x⟩, _⟩; cases dir <;> simp only [Pi.add_apply] <;> (try split_ifs) <;> simp [eval0_add, uSweep_add]
  map_smul' r f := by
    funext ⟨⟨dir, x⟩, _⟩; cases dir <;> simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> (try split_ifs) <;> simp [eval0_smul, uSweep_smul]

def hU1 : Chain1 m R →ₗ[R] Chain2 m R where
  toFun g c := match c.1.1 with
    | .uz => if c.1.2.2.1 = 0 then uSweep m (fun u' => eval1 m R g .z (u', 0, c.1.2.2.2)) c.1.2.1 else 0
    | _ => 0
  map_add' f g := by
    funext ⟨⟨dir, x⟩, _⟩; cases dir <;> simp only [Pi.add_apply] <;> (try split_ifs) <;> simp [eval1_add', uSweep_add]
  map_smul' r f := by
    funext ⟨⟨dir, x⟩, _⟩; cases dir <;> simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> (try split_ifs) <;> simp [eval1_smul', uSweep_smul]

def pU0 : Chain0 m R →ₗ[R] Chain0 m R where
  toFun f v :=
    if v.1.1 = 1 ∧ v.1.2.1 = 0 then ∑ u' ∈ oddIcc m, eval0 m R f (u', 0, v.1.2.2) else 0
  map_add' f g := by
    funext v; simp only [Pi.add_apply]; split_ifs <;> simp [eval0_add, Finset.sum_add_distrib]
  map_smul' r f := by
    funext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp [eval0_smul, Finset.mul_sum]

def pU1 : Chain1 m R →ₗ[R] Chain1 m R where
  toFun g e := match e.1.1 with
    | .z => if e.1.2.1 = 1 ∧ e.1.2.2.1 = 0 then
              ∑ u' ∈ oddIcc m, eval1 m R g .z (u', 0, e.1.2.2.2) else 0
    | _ => 0
  map_add' f g := by
    funext ⟨⟨dir, x⟩, _⟩; cases dir <;> simp only [Pi.add_apply] <;> (try split_ifs) <;> simp [eval1_add', Finset.sum_add_distrib]
  map_smul' r f := by
    funext ⟨⟨dir, x⟩, _⟩; cases dir <;> simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> (try split_ifs) <;> simp [eval1_smul', Finset.mul_sum]

private theorem U_mem_oddIcc {U V Z : ℤ} (h : (U, V, Z) ∈ SFinset m) : U ∈ oddIcc m := by
  have hp := mem_SFinset_prop.1 h
  rw [mem_oddIcc]; simp only [zabs] at hp ⊢; split_ifs at hp <;> omega

private theorem U_mem_oddIccStep {U V Z : ℤ} (h : (EdgeDir.u, (U, V, Z)) ∈ EFinset m) :
    U ∈ oddIccStep m := by
  rw [mem_EFinset_u] at h
  rw [mem_oddIccStep]
  exact ⟨U_mem_oddIcc m h.1, U_mem_oddIcc m h.2⟩

private theorem eval1_hU0_u (f : Chain0 m R) (w Z : ℤ) (hw : w % 2 ≠ 0) :
    eval1 m R (hU0 m R f) .u (w, 0, Z) = uSweep m (fun u' => eval0 m R f (u', 0, Z)) w := by
  unfold eval1
  split_ifs with he
  · simp [hU0]
  · symm
    rw [mem_EFinset_u] at he
    refine uSweep_eq_zero m _ w ?_ ?_
    · intro h1 u' hu' hlt
      unfold eval0; split_ifs with hmem
      · exfalso
        have hu'o := (mem_oddIcc.1 hu').1
        exact he ⟨mem_SFinset_of_abs_U_le hmem hw (by simp only [zabs]; omega),
                  mem_SFinset_of_abs_U_le hmem (by omega) (by simp only [zabs]; omega)⟩
      · rfl
    · intro h1 u' hu' hle
      unfold eval0; split_ifs with hmem
      · exfalso
        have hu'o := (mem_oddIcc.1 hu').1
        exact he ⟨mem_SFinset_of_abs_U_le hmem hw (by simp only [zabs]; omega),
                  mem_SFinset_of_abs_U_le hmem (by omega) (by simp only [zabs]; omega)⟩
      · rfl

private theorem eval2_hU1_uz (g : Chain1 m R) (w Z : ℤ) (hw : w % 2 ≠ 0) :
    eval2 m R (hU1 m R g) .uz (w, 0, Z) =
      uSweep m (fun u' => eval1 m R g .z (u', 0, Z)) w := by
  unfold eval2
  split_ifs with hf
  · simp [hU1]
  · symm
    rw [mem_FFinset_uz] at hf
    refine uSweep_eq_zero m _ w ?_ ?_
    · intro h1 u' hu' hlt
      unfold eval1; split_ifs with he
      · exfalso; rw [mem_EFinset_z] at he
        have hu'o := (mem_oddIcc.1 hu').1
        exact hf ⟨mem_SFinset_of_abs_U_le he.1 hw (by simp only [zabs]; omega),
                  mem_SFinset_of_abs_U_le he.1 (by omega) (by simp only [zabs]; omega),
                  mem_SFinset_of_abs_U_le he.2 hw (by simp only [zabs]; omega),
                  mem_SFinset_of_abs_U_le he.2 (by omega) (by simp only [zabs]; omega)⟩
      · rfl
    · intro h1 u' hu' hle
      unfold eval1; split_ifs with he
      · exfalso; rw [mem_EFinset_z] at he
        have hu'o := (mem_oddIcc.1 hu').1
        exact hf ⟨mem_SFinset_of_abs_U_le he.1 hw (by simp only [zabs]; omega),
                  mem_SFinset_of_abs_U_le he.1 (by omega) (by simp only [zabs]; omega),
                  mem_SFinset_of_abs_U_le he.2 hw (by simp only [zabs]; omega),
                  mem_SFinset_of_abs_U_le he.2 (by omega) (by simp only [zabs]; omega)⟩
      · rfl

/-- U-homotopy in degree 0 applied after `pV0`: `∂₁ (hU₀ (pV₀ f)) = pV₀ f - pU₀ (pV₀ f)`. -/
theorem hU_deg0_on_pV0 (hm : 1 ≤ m) (f : Chain0 m R) :
    d1 m R (hU0 m R (pV0 m R f)) = pV0 m R f - pU0 m R (pV0 m R f) := by
  funext ⟨⟨U, V, Z⟩, hv⟩
  have hUo : U % 2 ≠ 0 := (mem_oddIcc.1 (U_mem_oddIcc m hv)).1
  have hv0 : ∀ x, eval1 m R (hU0 m R (pV0 m R f)) .v x = 0 := fun x => by unfold eval1; split_ifs <;> rfl
  have hz0 : ∀ x, eval1 m R (hU0 m R (pV0 m R f)) .z x = 0 := fun x => by unfold eval1; split_ifs <;> rfl
  change (eval1 m R (hU0 m R (pV0 m R f)) .u (U - 2, V, Z) - eval1 m R (hU0 m R (pV0 m R f)) .u (U, V, Z)) +
         (eval1 m R (hU0 m R (pV0 m R f)) .v (U, V - 2, Z) - eval1 m R (hU0 m R (pV0 m R f)) .v (U, V, Z)) +
         (eval1 m R (hU0 m R (pV0 m R f)) .z (U, V, Z - 2) - eval1 m R (hU0 m R (pV0 m R f)) .z (U, V, Z)) = _
  rw [hv0, hv0, hz0, hz0]; simp only [sub_self, add_zero]
  by_cases hV0 : V = 0
  · subst hV0
    rw [eval1_hU0_u m R _ (U - 2) Z (by omega), eval1_hU0_u m R _ U Z hUo]
    rw [uSweep_diff hm _ (U_mem_oddIcc m hv)]
    simp [eval0, hv, pU0]
  · have hu1 : eval1 m R (hU0 m R (pV0 m R f)) .u (U - 2, V, Z) = 0 := by
      unfold eval1; split_ifs <;> simp [hU0, hV0]
    have hu2 : eval1 m R (hU0 m R (pV0 m R f)) .u (U, V, Z) = 0 := by
      unfold eval1; split_ifs <;> simp [hU0, hV0]
    rw [hu1, hu2]
    simp [pV0, pU0, hV0]

/-- Chain map property `∂₁ ∘ pV₁ = pV₀ ∘ ∂₁` and `∂₂ ∘ pV₂ = pV₁ ∘ ∂₂` follow from `hV_deg0/1/2`! -/
theorem d1_pV1_eq_pV0_d1 (g : Chain1 m R) :
    d1 m R (pV1 m R g) = pV0 m R (d1 m R g) := by
  have h0 := hV_deg0 m R (d1 m R g)
  have h1 := congrArg (d1 m R) (hV_deg1 m R g)
  have hd : d1 m R (d2 m R (hV1 m R g)) = 0 := by
    have := LinearMap.congr_fun (d1_comp_d2 m R) (hV1 m R g)
    simpa using this
  simp only [map_add, map_sub, hd, zero_add] at h1
  rw [h0] at h1
  -- `d1 g - pV0 (d1 g) = d1 g - d1 (pV1 g)`
  have : d1 m R (pV1 m R g) = pV0 m R (d1 m R g) := by
    funext v
    have hv := congrFun h1 v
    simp only [Pi.sub_apply] at hv
    have := sub_right_inj.1 hv
    exact this.symm
  exact this

theorem d2_pV2_eq_pV1_d2 (h : Chain2 m R) :
    d2 m R (pV2 m R h) = pV1 m R (d2 m R h) := by
  have h1 := hV_deg1 m R (d2 m R h)
  have h2 := congrArg (d2 m R) (hV_deg2 m R h)
  have hd1 : d1 m R (d2 m R h) = 0 := by
    have := LinearMap.congr_fun (d1_comp_d2 m R) h; simpa using this
  have hd3 : d2 m R (d3 m R (hV2 m R h)) = 0 := by
    have := LinearMap.congr_fun (d2_comp_d3 m R) (hV2 m R h); simpa using this
  simp only [hd1, map_zero, add_zero] at h1
  simp only [map_add, map_sub, hd3, zero_add] at h2
  rw [h1] at h2
  funext e
  have he := congrFun h2 e
  simp only [Pi.sub_apply] at he
  exact (sub_right_inj.1 he).symm

/-- U-homotopy in degree 1 on `pV1 g`: `∂₂ (hU₁ (pV₁ g)) + hU₀ (∂₁ (pV₁ g)) = pV₁ g - pU₁ (pV₁ g)`. -/
theorem hU_deg1_on_pV1 (hm : 1 ≤ m) (g : Chain1 m R) :
    d2 m R (hU1 m R (pV1 m R g)) + hU0 m R (d1 m R (pV1 m R g)) =
      pV1 m R g - pU1 m R (pV1 m R g) := by
  funext ⟨⟨dir, ⟨U, V, Z⟩⟩, he⟩
  have huv0 : ∀ x, eval2 m R (hU1 m R (pV1 m R g)) .uv x = 0 := fun x => by unfold eval2; split_ifs <;> rfl
  have hvz0 : ∀ x, eval2 m R (hU1 m R (pV1 m R g)) .vz x = 0 := fun x => by unfold eval2; split_ifs <;> rfl
  cases dir
  · by_cases hV0 : V = 0
    · subst hV0
      have hUo : U % 2 ≠ 0 := (mem_oddIcc.1 (U_mem_oddIcc m (mem_EFinset_u.1 he).1)).1
      change ((eval2 m R (hU1 m R (pV1 m R g)) .uv (U, 0, Z) - eval2 m R (hU1 m R (pV1 m R g)) .uv (U, -2, Z)) +
              (eval2 m R (hU1 m R (pV1 m R g)) .uz (U, 0, Z) - eval2 m R (hU1 m R (pV1 m R g)) .uz (U, 0, Z - 2))) +
              (if (0 : ℤ) = 0 then uSweep m (fun u' => eval0 m R (d1 m R (pV1 m R g)) (u', 0, Z)) U else 0) = _
      rw [huv0, huv0, if_pos rfl, eval2_hU1_uz m R _ U Z hUo, eval2_hU1_uz m R _ U (Z - 2) hUo]
      have hcongr : (fun u' => eval0 m R (d1 m R (pV1 m R g)) (u', 0, Z)) =
          (fun u' => (eval1 m R (pV1 m R g) .u (u' - 2, 0, Z) - eval1 m R (pV1 m R g) .u (u', 0, Z)) +
                     (eval1 m R (pV1 m R g) .z (u', 0, Z - 2) - eval1 m R (pV1 m R g) .z (u', 0, Z))) := by
        funext u'
        rw [eval0_d1]
        have hv_zero : ∀ x, eval1 m R (pV1 m R g) .v x = 0 := fun x => by unfold eval1; split_ifs <;> rfl
        rw [hv_zero, hv_zero]; ring
      have htel := uSweep_telescoping hm (fun u' => eval1 m R (pV1 m R g) .u (u', 0, Z))
        (fun x hx => by
          unfold eval1; split_ifs with hmem
          · exact absurd (U_mem_oddIccStep m hmem) hx
          · rfl)
        (U_mem_oddIccStep m he)
      rw [hcongr, uSweep_add, htel, uSweep_sub]
      simp only [Pi.sub_apply, pU1, LinearMap.coe_mk, AddHom.coe_mk, sub_zero]
      have hg : eval1 m R (pV1 m R g) .u (U, 0, Z) = (pV1 m R g) ⟨(EdgeDir.u, (U, 0, Z)), he⟩ := by
        simp [eval1, he]
      rw [← hg]; ring
    · have huz1 : eval2 m R (hU1 m R (pV1 m R g)) .uz (U, V, Z) = 0 := by
        unfold eval2; split_ifs <;> simp [hU1, hV0]
      have huz2 : eval2 m R (hU1 m R (pV1 m R g)) .uz (U, V, Z - 2) = 0 := by
        unfold eval2; split_ifs <;> simp [hU1, hV0]
      change ((eval2 m R (hU1 m R (pV1 m R g)) .uv (U, V, Z) - eval2 m R (hU1 m R (pV1 m R g)) .uv (U, V - 2, Z)) +
              (eval2 m R (hU1 m R (pV1 m R g)) .uz (U, V, Z) - eval2 m R (hU1 m R (pV1 m R g)) .uz (U, V, Z - 2))) +
              (if V = 0 then uSweep m (fun u' => eval0 m R (d1 m R (pV1 m R g)) (u', 0, Z)) U else 0) = _
      rw [huv0, huv0, huz1, huz2, if_neg hV0]
      simp [pV1, pU1, hV0]
  · change ((eval2 m R (hU1 m R (pV1 m R g)) .uv (U - 2, V, Z) - eval2 m R (hU1 m R (pV1 m R g)) .uv (U, V, Z)) +
            (eval2 m R (hU1 m R (pV1 m R g)) .vz (U, V, Z) - eval2 m R (hU1 m R (pV1 m R g)) .vz (U, V, Z - 2))) + 0 = _
    rw [huv0, huv0, hvz0, hvz0]
    simp [pV1, pU1]
  · by_cases hV0 : V = 0
    · subst hV0
      have hv0 : (U, 0, Z) ∈ SFinset m := (mem_EFinset_z.1 he).1
      have hUo : U % 2 ≠ 0 := (mem_oddIcc.1 (U_mem_oddIcc m hv0)).1
      change ((eval2 m R (hU1 m R (pV1 m R g)) .uz (U - 2, 0, Z) - eval2 m R (hU1 m R (pV1 m R g)) .uz (U, 0, Z)) +
              (eval2 m R (hU1 m R (pV1 m R g)) .vz (U, -2, Z) - eval2 m R (hU1 m R (pV1 m R g)) .vz (U, 0, Z))) + 0 = _
      rw [hvz0, hvz0, eval2_hU1_uz m R _ (U - 2) Z (by omega), eval2_hU1_uz m R _ U Z hUo]
      simp only [sub_self, add_zero]
      rw [uSweep_diff hm _ (U_mem_oddIcc m hv0)]
      have hg : eval1 m R (pV1 m R g) .z (U, 0, Z) = (pV1 m R g) ⟨(EdgeDir.z, (U, 0, Z)), he⟩ := by
        simp [eval1, he]
      simp only [Pi.sub_apply, pU1, LinearMap.coe_mk, AddHom.coe_mk, and_true]
      rw [← hg]
    · have huz1 : eval2 m R (hU1 m R (pV1 m R g)) .uz (U - 2, V, Z) = 0 := by
        unfold eval2; split_ifs <;> simp [hU1, hV0]
      have huz2 : eval2 m R (hU1 m R (pV1 m R g)) .uz (U, V, Z) = 0 := by
        unfold eval2; split_ifs <;> simp [hU1, hV0]
      change ((eval2 m R (hU1 m R (pV1 m R g)) .uz (U - 2, V, Z) - eval2 m R (hU1 m R (pV1 m R g)) .uz (U, V, Z)) +
              (eval2 m R (hU1 m R (pV1 m R g)) .vz (U, V - 2, Z) - eval2 m R (hU1 m R (pV1 m R g)) .vz (U, V, Z))) + 0 = _
      rw [hvz0, hvz0, huz1, huz2]
      simp [pV1, pU1, hV0]

/-- U-homotopy in degree 2 on `pV2 h`: `hU₁ (∂₂ (pV₂ h)) = pV₂ h`. -/
theorem hU_deg2_on_pV2 (hm : 1 ≤ m) (h : Chain2 m R) :
    hU1 m R (d2 m R (pV2 m R h)) = pV2 m R h := by
  funext ⟨⟨dir, ⟨U, V, Z⟩⟩, hf⟩
  cases dir
  · simp [hU1, pV2]
  · by_cases hV0 : V = 0
    · subst hV0
      have hf' := mem_FFinset_uz.1 hf
      have hUstep : U ∈ oddIccStep m := by
        rw [mem_oddIccStep]; exact ⟨U_mem_oddIcc m hf'.1, U_mem_oddIcc m hf'.2.1⟩
      change (if (0 : ℤ) = 0 then uSweep m (fun u' => eval1 m R (d2 m R (pV2 m R h)) .z (u', 0, Z)) U else 0) = _
      rw [if_pos rfl]
      have hcongr : (fun u' => eval1 m R (d2 m R (pV2 m R h)) .z (u', 0, Z)) =
          (fun u' => eval2 m R (pV2 m R h) .uz (u' - 2, 0, Z) - eval2 m R (pV2 m R h) .uz (u', 0, Z)) := by
        funext u'
        rw [eval1_d2_z]
        have hvz0 : ∀ x, eval2 m R (pV2 m R h) .vz x = 0 := fun x => by unfold eval2; split_ifs <;> rfl
        rw [hvz0, hvz0]; ring
      rw [hcongr]
      have htel := uSweep_telescoping hm (fun u' => eval2 m R (pV2 m R h) .uz (u', 0, Z))
        (fun x hx => by
          unfold eval2; split_ifs with hmem
          · exfalso; rw [mem_FFinset_uz] at hmem
            exact hx (by rw [mem_oddIccStep]; exact ⟨U_mem_oddIcc m hmem.1, U_mem_oddIcc m hmem.2.1⟩)
          · rfl)
        hUstep
      rw [htel]
      simp [eval2, hf]
    · simp [hU1, pV2, hV0]
  · simp [hU1, pV2]

-- =============================================================================
-- STEP 3: Z-HOMOTOPY ON {U = 1, V = 0} (contracts 1D path onto v₀ = (1, 0, 1))
-- =============================================================================

def hZ0 : Chain0 m R →ₗ[R] Chain1 m R where
  toFun f e := match e.1.1 with
    | .z => if e.1.2.1 = 1 ∧ e.1.2.2.1 = 0 then
              uSweep m (fun z' => eval0 m R f (1, 0, z')) e.1.2.2.2 else 0
    | _ => 0
  map_add' f g := by
    funext ⟨⟨dir, x⟩, _⟩; cases dir <;> simp only [Pi.add_apply] <;> (try split_ifs) <;> simp [eval0_add, uSweep_add]
  map_smul' r f := by
    funext ⟨⟨dir, x⟩, _⟩; cases dir <;> simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> (try split_ifs) <;> simp [eval0_smul, uSweep_smul]

/-- Base-point inclusion `ι_{v₀} : R → C₀` at `v₀ = (1, 0, 1)`. -/
def iota0 : R →ₗ[R] Chain0 m R where
  toFun r v := if v.1 = (1, 0, 1) then r else 0
  map_add' r s := by funext v; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' a r := by funext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

private theorem Z_mem_oddIcc {U V Z : ℤ} (h : (U, V, Z) ∈ SFinset m) : Z ∈ oddIcc m := by
  have hp := mem_SFinset_prop.1 h
  rw [mem_oddIcc]; exact ⟨hp.2.2.1, hp.2.2.2.1⟩

private theorem Z_mem_oddIccStep {U V Z : ℤ} (h : (EdgeDir.z, (U, V, Z)) ∈ EFinset m) :
    Z ∈ oddIccStep m := by
  rw [mem_EFinset_z] at h
  rw [mem_oddIccStep]
  exact ⟨Z_mem_oddIcc m h.1, Z_mem_oddIcc m h.2⟩

private theorem eval1_hZ0_z (f : Chain0 m R) (w : ℤ) (hw : w % 2 ≠ 0) :
    eval1 m R (hZ0 m R f) .z (1, 0, w) = uSweep m (fun z' => eval0 m R f (1, 0, z')) w := by
  unfold eval1
  split_ifs with he
  · simp [hZ0]
  · symm
    simp only [mem_EFinset_z] at he
    refine uSweep_eq_zero m _ w ?_ ?_
    · intro h1 z' hz' hlt
      unfold eval0; split_ifs with hmem
      · exfalso
        have hz'p := mem_oddIcc.1 hz'
        simp only [zabs] at hz'p
        exact he ⟨central_axis_mem_SFinset hw (by simp only [zabs]; omega),
                  central_axis_mem_SFinset (by omega) (by simp only [zabs]; omega)⟩
      · rfl
    · intro h1 z' hz' hle
      unfold eval0; split_ifs with hmem
      · exfalso
        have hz'p := mem_oddIcc.1 hz'
        simp only [zabs] at hz'p
        exact he ⟨central_axis_mem_SFinset hw (by simp only [zabs]; omega),
                  central_axis_mem_SFinset (by omega) (by simp only [zabs]; omega)⟩
      · rfl

/-- On any 0-chain `f`, `∑_{z' ∈ oddIcc m} pU₀ (pV₀ f) (1, 0, z') = aug f`. -/
private theorem sum_pU0_pV0_eq_aug (hm : 1 ≤ m) (f : Chain0 m R) :
    ∑ z' ∈ oddIcc m, eval0 m R (pU0 m R (pV0 m R f)) (1, 0, z') = aug m R f := by
  have hterm : ∀ z' ∈ oddIcc m,
      eval0 m R (pU0 m R (pV0 m R f)) (1, 0, z') =
      ∑ u' ∈ oddIcc m, ∑ v' ∈ evenIcc m, eval0 m R f (u', v', z') := by
    intro z' hz'
    have hz_mem : (1, 0, z') ∈ SFinset m :=
      central_axis_mem_SFinset (mem_oddIcc.1 hz').1 (mem_oddIcc.1 hz').2
    have h1 : eval0 m R (pU0 m R (pV0 m R f)) (1, 0, z') =
        ∑ u' ∈ oddIcc m, eval0 m R (pV0 m R f) (u', 0, z') := by
      simp [eval0, hz_mem, pU0]
    rw [h1]
    refine Finset.sum_congr rfl fun u' _ => ?_
    conv_lhs => unfold eval0
    split_ifs with hu_mem
    · simp [pV0]
    · symm
      refine Finset.sum_eq_zero fun v' _ => ?_
      unfold eval0
      split_ifs with huv_mem
      · exfalso
        exact hu_mem (mem_SFinset_of_abs_V_le huv_mem (by omega) (by simp only [zabs]; omega))
      · rfl
  rw [Finset.sum_congr rfl hterm]
  have hbox : SFinset m ⊆ oddIcc m ×ˢ (evenIcc m ×ˢ oddIcc m) := by
    intro ⟨U, V, Z⟩ h
    simp only [Finset.mem_product]
    exact ⟨U_mem_oddIcc m h, V_mem_evenIcc m h, Z_mem_oddIcc m h⟩
  change ∑ z' ∈ oddIcc m, ∑ u' ∈ oddIcc m, ∑ v' ∈ evenIcc m, eval0 m R f (u', v', z') =
    ∑ v : Cell0 m, f v
  have hattach : ∑ v : Cell0 m, f v = ∑ x ∈ SFinset m, eval0 m R f x := by
    rw [Finset.univ_eq_attach]
    conv_rhs => rw [← Finset.sum_attach (s := SFinset m) (f := fun x => eval0 m R f x)]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [eval0, x.2]
  rw [hattach]
  have hprod : ∑ z' ∈ oddIcc m, ∑ u' ∈ oddIcc m, ∑ v' ∈ evenIcc m, eval0 m R f (u', v', z') =
      ∑ x ∈ oddIcc m ×ˢ (evenIcc m ×ˢ oddIcc m), eval0 m R f x := by
    rw [Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [Finset.sum_product, Finset.sum_comm]
  rw [hprod]
  symm
  refine Finset.sum_subset hbox fun x _ hnot => ?_
  simp [eval0, hnot]

/-- Z-homotopy in degree 0 on `pU0 (pV0 f)`. -/
theorem hZ_deg0_on_pU0_pV0 (hm : 1 ≤ m) (f : Chain0 m R) :
    d1 m R (hZ0 m R (pU0 m R (pV0 m R f))) =
      pU0 m R (pV0 m R f) - iota0 m R (aug m R f) := by
  funext ⟨⟨U, V, Z⟩, hv⟩
  have hu0 : ∀ x, eval1 m R (hZ0 m R (pU0 m R (pV0 m R f))) .u x = 0 := fun x => by
    unfold eval1; split_ifs <;> rfl
  have hv0 : ∀ x, eval1 m R (hZ0 m R (pU0 m R (pV0 m R f))) .v x = 0 := fun x => by
    unfold eval1; split_ifs <;> rfl
  change (eval1 m R _ .u (U - 2, V, Z) - eval1 m R _ .u (U, V, Z)) +
         (eval1 m R _ .v (U, V - 2, Z) - eval1 m R _ .v (U, V, Z)) +
         (eval1 m R _ .z (U, V, Z - 2) - eval1 m R _ .z (U, V, Z)) = _
  rw [hu0, hu0, hv0, hv0]; simp only [sub_self, zero_add]
  by_cases hUV : U = 1 ∧ V = 0
  · rcases hUV with ⟨rfl, rfl⟩
    have hZo : Z % 2 ≠ 0 := (mem_oddIcc.1 (Z_mem_oddIcc m hv)).1
    rw [eval1_hZ0_z m R _ (Z - 2) (by omega), eval1_hZ0_z m R _ Z hZo]
    rw [uSweep_diff hm _ (Z_mem_oddIcc m hv), sum_pU0_pV0_eq_aug m R hm f]
    simp only [Pi.sub_apply, eval0, hv, ↓reduceDIte, iota0, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.mk.injEq, true_and]
  · have hz1 : eval1 m R (hZ0 m R (pU0 m R (pV0 m R f))) .z (U, V, Z - 2) = 0 := by
      unfold eval1; split_ifs <;> simp [hZ0, hUV]
    have hz2 : eval1 m R (hZ0 m R (pU0 m R (pV0 m R f))) .z (U, V, Z) = 0 := by
      unfold eval1; split_ifs <;> simp [hZ0, hUV]
    rw [hz1, hz2, sub_self]
    have hne : (U, V, Z) ≠ (1, 0, 1) := by intro heq; simp at heq; exact hUV ⟨heq.1, heq.2.1⟩
    simp [pU0, iota0, hUV, hne]

/-- Z-homotopy in degree 1 on `pU1 (pV1 g)`: `hZ₀ (∂₁ (pU₁ (pV₁ g))) = pU₁ (pV₁ g)`. -/
theorem hZ_deg1_on_pU1_pV1 (hm : 1 ≤ m) (g : Chain1 m R) :
    hZ0 m R (d1 m R (pU1 m R (pV1 m R g))) = pU1 m R (pV1 m R g) := by
  funext ⟨⟨dir, ⟨U, V, Z⟩⟩, he⟩
  cases dir
  · simp [hZ0, pU1]
  · simp [hZ0, pU1]
  · by_cases hUV : U = 1 ∧ V = 0
    · rcases hUV with ⟨rfl, rfl⟩
      change (if (1 : ℤ) = 1 ∧ (0 : ℤ) = 0 then
                uSweep m (fun z' => eval0 m R (d1 m R (pU1 m R (pV1 m R g))) (1, 0, z')) Z else 0) = _
      rw [if_pos ⟨rfl, rfl⟩]
      have hcongr : (fun z' => eval0 m R (d1 m R (pU1 m R (pV1 m R g))) (1, 0, z')) =
          (fun z' => eval1 m R (pU1 m R (pV1 m R g)) .z (1, 0, z' - 2) -
                     eval1 m R (pU1 m R (pV1 m R g)) .z (1, 0, z')) := by
        funext z'
        rw [eval0_d1]
        have hu0 : ∀ x, eval1 m R (pU1 m R (pV1 m R g)) .u x = 0 := fun x => by unfold eval1; split_ifs <;> rfl
        have hv0 : ∀ x, eval1 m R (pU1 m R (pV1 m R g)) .v x = 0 := fun x => by unfold eval1; split_ifs <;> rfl
        rw [hu0, hu0, hv0, hv0]; ring
      rw [hcongr]
      have htel := uSweep_telescoping hm (fun z' => eval1 m R (pU1 m R (pV1 m R g)) .z (1, 0, z'))
        (fun x hx => by
          unfold eval1; split_ifs with hmem
          · exact absurd (Z_mem_oddIccStep m hmem) hx
          · rfl)
        (Z_mem_oddIccStep m he)
      rw [htel]
      simp [eval1, he]
    · simp [hZ0, pU1, hUV]

/-- Chain map property `∂₁ ∘ pU₁ ∘ pV₁ = pU₀ ∘ pV₀ ∘ ∂₁`. -/
theorem d1_pU1_pV1_eq (hm : 1 ≤ m) (g : Chain1 m R) :
    d1 m R (pU1 m R (pV1 m R g)) = pU0 m R (pV0 m R (d1 m R g)) := by
  have h1 := congrArg (d1 m R) (hU_deg1_on_pV1 m R hm g)
  have hd : d1 m R (d2 m R (hU1 m R (pV1 m R g))) = 0 := by
    have := LinearMap.congr_fun (d1_comp_d2 m R) (hU1 m R (pV1 m R g)); simpa using this
  rw [map_add, map_sub, hd, zero_add, d1_pV1_eq_pV0_d1 m R g, hU_deg0_on_pV0 m R hm (d1 m R g)] at h1
  funext v
  have hv := congrFun h1 v
  simp only [Pi.sub_apply] at hv
  exact (sub_right_inj.1 hv).symm

-- =============================================================================
-- TOTAL COMPOSED CONTRACTING HOMOTOPY (S₀, S₁, S₂) OVER ANY CommRing R
-- =============================================================================

def S0 : Chain0 m R →ₗ[R] Chain1 m R :=
  hV0 m R + (hU0 m R).comp (pV0 m R) + (hZ0 m R).comp ((pU0 m R).comp (pV0 m R))

def S1 : Chain1 m R →ₗ[R] Chain2 m R :=
  hV1 m R + (hU1 m R).comp (pV1 m R)

def S2 : Chain2 m R →ₗ[R] Chain3 m R := hV2 m R

theorem total_homotopy_deg0 (hm : 1 ≤ m) (f : Chain0 m R) :
    d1 m R (S0 m R f) = f - iota0 m R (aug m R f) := by
  simp only [S0, LinearMap.add_apply, LinearMap.comp_apply, map_add]
  rw [hV_deg0, hU_deg0_on_pV0 m R hm, hZ_deg0_on_pU0_pV0 m R hm]
  abel

theorem total_homotopy_deg1 (hm : 1 ≤ m) (g : Chain1 m R) :
    d2 m R (S1 m R g) + S0 m R (d1 m R g) = g := by
  simp only [S0, S1, LinearMap.add_apply, LinearMap.comp_apply, map_add]
  rw [← d1_pU1_pV1_eq m R hm g, ← d1_pV1_eq_pV0_d1 m R g]
  have h1 := hV_deg1 m R g
  have h2 := hU_deg1_on_pV1 m R hm g
  have h3 := hZ_deg1_on_pU1_pV1 m R hm g
  -- Rearrange sum of the three steps
  calc (d2 m R (hV1 m R g) + d2 m R (hU1 m R (pV1 m R g))) +
       (hV0 m R (d1 m R g) + hU0 m R (d1 m R (pV1 m R g)) + hZ0 m R (d1 m R (pU1 m R (pV1 m R g))))
      = (d2 m R (hV1 m R g) + hV0 m R (d1 m R g)) +
        (d2 m R (hU1 m R (pV1 m R g)) + hU0 m R (d1 m R (pV1 m R g))) +
        hZ0 m R (d1 m R (pU1 m R (pV1 m R g))) := by abel
    _ = (g - pV1 m R g) + (pV1 m R g - pU1 m R (pV1 m R g)) + pU1 m R (pV1 m R g) := by
        rw [h1, h2, h3]
    _ = g := by abel

theorem total_homotopy_deg2 (hm : 1 ≤ m) (h : Chain2 m R) :
    d3 m R (S2 m R h) + S1 m R (d2 m R h) = h := by
  simp only [S1, S2, LinearMap.add_apply, LinearMap.comp_apply]
  rw [← d2_pV2_eq_pV1_d2 m R h]
  have h1 := hV_deg2 m R h
  have h2 := hU_deg2_on_pV2 m R hm h
  calc d3 m R (hV2 m R h) + (hV1 m R (d2 m R h) + hU1 m R (d2 m R (pV2 m R h)))
      = (d3 m R (hV2 m R h) + hV1 m R (d2 m R h)) + hU1 m R (d2 m R (pV2 m R h)) := by abel
    _ = (h - pV2 m R h) + pV2 m R h := by rw [h1, h2]
    _ = h := by abel

theorem total_homotopy_deg3 (c : Chain3 m R) :
    S2 m R (d3 m R c) = c :=
  hV_deg3 m R c

/-- Exact acyclicity over ANY commutative ring `R` for all `m ≥ 1`. -/
theorem exact_acyclicity (hm : 1 ≤ m) :
    LinearMap.ker (d3 m R) = ⊥ ∧
    LinearMap.ker (d2 m R) = LinearMap.range (d3 m R) ∧
    LinearMap.ker (d1 m R) = LinearMap.range (d2 m R) ∧
    LinearMap.ker (aug m R) = LinearMap.range (d1 m R) ∧
    Function.Surjective (aug m R) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- ker d3 = ⊥
    ext c
    simp only [LinearMap.mem_ker, Submodule.mem_bot]
    constructor
    · intro hc
      have := total_homotopy_deg3 m R c
      rw [hc, map_zero] at this
      exact this.symm
    · rintro rfl; exact map_zero _
  · -- ker d2 = range d3
    ext h
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hh
      refine ⟨S2 m R h, ?_⟩
      have := total_homotopy_deg2 m R hm h
      rw [hh, map_zero, add_zero] at this
      exact this
    · rintro ⟨c, rfl⟩
      have := LinearMap.congr_fun (d2_comp_d3 m R) c
      simpa using this
  · -- ker d1 = range d2
    ext g
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hg
      refine ⟨S1 m R g, ?_⟩
      have := total_homotopy_deg1 m R hm g
      rw [hg, map_zero, add_zero] at this
      exact this
    · rintro ⟨h, rfl⟩
      have := LinearMap.congr_fun (d1_comp_d2 m R) h
      simpa using this
  · -- ker aug = range d1
    ext f
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hf
      refine ⟨S0 m R f, ?_⟩
      have := total_homotopy_deg0 m R hm f
      rw [hf, map_zero, sub_zero] at this
      exact this
    · rintro ⟨g, rfl⟩
      have := LinearMap.congr_fun (aug_comp_d1 m R) g
      simpa using this
  · -- aug is surjective: aug (iota0 r) = r
    intro r
    refine ⟨iota0 m R r, ?_⟩
    have hv0 : (1, 0, 1) ∈ SFinset m := central_axis_mem_SFinset (by omega) (by simp only [zabs]; omega)
    let v0 : Cell0 m := ⟨(1, 0, 1), hv0⟩
    change ∑ v : Cell0 m, (if v.1 = (1, 0, 1) then r else 0) = r
    rw [Finset.sum_eq_single v0]
    · simp [v0]
    · intro b _ hne
      have : b.1 ≠ (1, 0, 1) := fun h => hne (Subtype.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ v0) h

end ContractingHomotopy

/-- Theorem 3d: Explicit algebraic chain contracting homotopy and exact acyclicity
over EVERY commutative ring `R` (in particular `R = ℤ` and `R = ℚ`). -/
theorem theorem3_integral_contractibility_proof (m : ℕ) (hm : 1 ≤ m) (R : Type*) [CommRing R] :
    (∃ (S0 : Chain0 m R →ₗ[R] Chain1 m R)
       (S1 : Chain1 m R →ₗ[R] Chain2 m R)
       (S2 : Chain2 m R →ₗ[R] Chain3 m R),
      (∀ f : Chain0 m R, ∀ v : Cell0 m,
        d1 m R (S0 f) v = f v - if v.1 = (1, 0, 1) then aug m R f else 0) ∧
      (∀ g : Chain1 m R, d2 m R (S1 g) + S0 (d1 m R g) = g) ∧
      (∀ h : Chain2 m R, d3 m R (S2 h) + S1 (d2 m R h) = h) ∧
      (∀ c : Chain3 m R, S2 (d3 m R c) = c)) ∧
    LinearMap.ker (d3 m R) = ⊥ ∧
    LinearMap.ker (d2 m R) = LinearMap.range (d3 m R) ∧
    LinearMap.ker (d1 m R) = LinearMap.range (d2 m R) ∧
    LinearMap.ker (aug m R) = LinearMap.range (d1 m R) ∧
    Function.Surjective (aug m R) :=
  ⟨⟨S0 m R, S1 m R, S2 m R,
      fun f v => by
        have h0 := congrFun (total_homotopy_deg0 m R hm f) v
        simpa [iota0] using h0,
      total_homotopy_deg1 m R hm,
      total_homotopy_deg2 m R hm,
      total_homotopy_deg3 m R⟩,
   exact_acyclicity m R hm⟩

/-- Theorem 3e: Exact rational Betti numbers `(1, 0, 0, 0)` for all `m ≥ 1`. -/
theorem theorem3_rational_betti_proof (m : ℕ) (hm : 1 ≤ m) :
    Module.finrank ℚ (H0 m) = 1 ∧
    Module.finrank ℚ (H1 m) = 0 ∧
    Module.finrank ℚ (H2 m) = 0 ∧
    Module.finrank ℚ (H3 m) = 0 := by
  obtain ⟨h3, h2, h1, h0, hsurj⟩ := exact_acyclicity m ℚ hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- H0 = Chain0 / range d1 = Chain0 / ker aug ≃ₗ ℚ
    have heq : LinearMap.range (d1 m ℚ) = LinearMap.ker (aug m ℚ) := h0.symm
    let e1 : H0 m ≃ₗ[ℚ] (Chain0 m ℚ ⧸ LinearMap.ker (aug m ℚ)) :=
      Submodule.quotEquivOfEq _ _ heq
    let e2 : (Chain0 m ℚ ⧸ LinearMap.ker (aug m ℚ)) ≃ₗ[ℚ] ℚ :=
      LinearMap.quotKerEquivOfSurjective (aug m ℚ) hsurj
    rw [(e1.trans e2).finrank_eq, Module.finrank_self]
  · -- H1: comap subtype (range d2) = ⊤ since range d2 = ker d1
    have htop : (LinearMap.range (d2 m ℚ)).comap (LinearMap.ker (d1 m ℚ)).subtype = ⊤ := by
      rw [← h1]
      ext ⟨x, hx⟩; simp
    dsimp only [H1]
    rw [htop]
    haveI : Subsingleton (LinearMap.ker (d1 m ℚ) ⧸ (⊤ : Submodule ℚ (LinearMap.ker (d1 m ℚ)))) :=
      Submodule.Quotient.subsingleton_iff.2 rfl
    exact Module.finrank_zero_of_subsingleton
  · -- H2: comap subtype (range d3) = ⊤ since range d3 = ker d2
    have htop : (LinearMap.range (d3 m ℚ)).comap (LinearMap.ker (d2 m ℚ)).subtype = ⊤ := by
      rw [← h2]
      ext ⟨x, hx⟩; simp
    dsimp only [H2]
    rw [htop]
    haveI : Subsingleton (LinearMap.ker (d2 m ℚ) ⧸ (⊤ : Submodule ℚ (LinearMap.ker (d2 m ℚ)))) :=
      Submodule.Quotient.subsingleton_iff.2 rfl
    exact Module.finrank_zero_of_subsingleton
  · -- H3 = ker d3 = ⊥
    let e3 : H3 m ≃ₗ[ℚ] (⊥ : Submodule ℚ (Chain3 m ℚ)) := LinearEquiv.ofEq _ _ h3
    rw [e3.finrank_eq, finrank_bot]

end StellatedTower
