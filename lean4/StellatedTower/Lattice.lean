import StellatedTower.Defs
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Intervals

/-!
# StellatedTower.Lattice

Basic structural lemmas for the integer lattice `S_{2m}`, parity-flip
identities under vertical shifts `Z ↦ Z ± 2` and CPT inversion, and exact
layer-by-layer rectangular decompositions using `oddIcc` and `evenIcc`.
-/

namespace StellatedTower

/-- Unfolds `|a|` on `ℤ` to `max a (-a)` so `omega` handles absolute values natively. -/
theorem zabs (a : ℤ) : |a| = max a (-a) := rfl

@[simp] theorem paritySign_true : paritySign true = 1 := rfl
@[simp] theorem paritySign_false : paritySign false = -1 := rfl

/-- Constructive `Finset` of all `2k` odd integers `U` with `|U| ≤ 2k - 1`. -/
def oddIcc (k : ℕ) : Finset ℤ :=
  (Finset.range (2 * k)).image (fun i : ℕ => 2 * (i : ℤ) - (2 * (k : ℤ) - 1))

/-- Constructive `Finset` of all `2k + 1` even integers `V` with `|V| ≤ 2k`. -/
def evenIcc (k : ℕ) : Finset ℤ :=
  (Finset.range (2 * k + 1)).image (fun i : ℕ => 2 * (i : ℤ) - 2 * (k : ℤ))

/-- Odd integers `U` with both `U` and `U + 2` in `oddIcc k` (size `2k - 1` for `k ≥ 1`). -/
def oddIccStep (k : ℕ) : Finset ℤ :=
  (Finset.range (2 * k - 1)).image (fun i : ℕ => 2 * (i : ℤ) - (2 * (k : ℤ) - 1))

/-- Even integers `V` with both `V` and `V + 2` in `evenIcc k` (size `2k`). -/
def evenIccStep (k : ℕ) : Finset ℤ :=
  (Finset.range (2 * k)).image (fun i : ℕ => 2 * (i : ℤ) - 2 * (k : ℤ))

theorem card_oddIcc (k : ℕ) : (oddIcc k).card = 2 * k := by
  unfold oddIcc
  rw [Finset.card_image_of_injective]
  · exact Finset.card_range (2 * k)
  · intro a b hab; dsimp at hab; omega

theorem card_evenIcc (k : ℕ) : (evenIcc k).card = 2 * k + 1 := by
  unfold evenIcc
  rw [Finset.card_image_of_injective]
  · exact Finset.card_range (2 * k + 1)
  · intro a b hab; dsimp at hab; omega

theorem card_oddIccStep (k : ℕ) : (oddIccStep k).card = 2 * k - 1 := by
  unfold oddIccStep
  rw [Finset.card_image_of_injective]
  · exact Finset.card_range (2 * k - 1)
  · intro a b hab; dsimp at hab; omega

theorem card_evenIccStep (k : ℕ) : (evenIccStep k).card = 2 * k := by
  unfold evenIccStep
  rw [Finset.card_image_of_injective]
  · exact Finset.card_range (2 * k)
  · intro a b hab; dsimp at hab; omega

theorem mem_oddIcc {k : ℕ} {U : ℤ} :
    U ∈ oddIcc k ↔ U % 2 ≠ 0 ∧ |U| ≤ 2 * (k : ℤ) - 1 := by
  unfold oddIcc
  simp only [Finset.mem_image, Finset.mem_range, zabs]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨hodd, hle⟩
    refine ⟨((U + (2 * (k : ℤ) - 1)) / 2).toNat, ?_, ?_⟩ <;> omega

theorem mem_evenIcc {k : ℕ} {V : ℤ} :
    V ∈ evenIcc k ↔ V % 2 = 0 ∧ |V| ≤ 2 * (k : ℤ) := by
  unfold evenIcc
  simp only [Finset.mem_image, Finset.mem_range, zabs]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨heven, hle⟩
    refine ⟨((V + 2 * (k : ℤ)) / 2).toNat, ?_, ?_⟩ <;> omega

theorem mem_oddIccStep {k : ℕ} {U : ℤ} :
    U ∈ oddIccStep k ↔ U ∈ oddIcc k ∧ U + 2 ∈ oddIcc k := by
  unfold oddIccStep
  simp only [Finset.mem_image, Finset.mem_range, mem_oddIcc, zabs]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    refine ⟨((U + (2 * (k : ℤ) - 1)) / 2).toNat, ?_, ?_⟩ <;> omega

theorem mem_evenIccStep {k : ℕ} {V : ℤ} :
    V ∈ evenIccStep k ↔ V ∈ evenIcc k ∧ V + 2 ∈ evenIcc k := by
  unfold evenIccStep
  simp only [Finset.mem_image, Finset.mem_range, mem_evenIcc, zabs]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    refine ⟨((V + 2 * (k : ℤ)) / 2).toNat, ?_, ?_⟩ <;> omega

/-- Unfolded propositional form of `inS m (U, V, Z) = true`. -/
theorem inS_eq_true_iff {m : ℕ} {U V Z : ℤ} :
    inS m (U, V, Z) = true ↔
      U % 2 ≠ 0 ∧ V % 2 = 0 ∧ Z % 2 ≠ 0 ∧ |Z| ≤ 2 * (m : ℤ) - 1 ∧
      if (2 * (m : ℤ) - 1 - Z) % 4 = 0 then
        2 * |U| ≤ 2 * (m : ℤ) - 1 + Z ∧ 2 * |V| ≤ 2 * (m : ℤ) - 1 - Z
      else
        2 * |U| ≤ 2 * (m : ℤ) - 1 - Z ∧ 2 * |V| ≤ 2 * (m : ℤ) - 1 + Z := by
  simp [inS]

/-- Every vertex satisfying `inS m` lies inside the bounding box `boxS m`. -/
theorem mem_boxS_of_inS {m : ℕ} {x : Coord} (hx : inS m x = true) : x ∈ boxS m := by
  rcases x with ⟨U, V, Z⟩
  rw [inS_eq_true_iff] at hx
  unfold boxS
  simp only [Finset.mem_product, Finset.mem_Icc]
  simp only [zabs] at hx
  split_ifs at hx <;> omega

/-- Exact membership characterization of `SFinset m`. -/
theorem mem_SFinset_iff {m : ℕ} {x : Coord} :
    x ∈ SFinset m ↔ inS m x = true := by
  unfold SFinset
  simp only [Finset.mem_filter, and_iff_right_iff_imp]
  exact mem_boxS_of_inS

theorem mem_SFinset_prop {m : ℕ} {U V Z : ℤ} :
    (U, V, Z) ∈ SFinset m ↔
      U % 2 ≠ 0 ∧ V % 2 = 0 ∧ Z % 2 ≠ 0 ∧ |Z| ≤ 2 * (m : ℤ) - 1 ∧
      if (2 * (m : ℤ) - 1 - Z) % 4 = 0 then
        2 * |U| ≤ 2 * (m : ℤ) - 1 + Z ∧ 2 * |V| ≤ 2 * (m : ℤ) - 1 - Z
      else
        2 * |U| ≤ 2 * (m : ℤ) - 1 - Z ∧ 2 * |V| ≤ 2 * (m : ℤ) - 1 + Z := by
  rw [mem_SFinset_iff, inS_eq_true_iff]

/-- Central CPT inversion `(U, V, Z) ↦ (-U, -V, -Z)` is an automorphism of `S_{2m}`. -/
theorem cpt_inv_mem_SFinset {m : ℕ} {U V Z : ℤ} :
    (-U, -V, -Z) ∈ SFinset m ↔ (U, V, Z) ∈ SFinset m := by
  simp only [mem_SFinset_prop, zabs]
  constructor <;> intro h <;> split_ifs at h ⊢ <;> omega

/-- `SFinset 0` is empty. -/
theorem SFinset_zero : SFinset 0 = ∅ := by
  ext ⟨U, V, Z⟩
  simp only [mem_SFinset_prop, Finset.notMem_empty, iff_false, zabs]
  omega

/-- The central vertical axis `(1, 0, Z)` lies inside `S_{2m}` for every valid layer `Z`. -/
theorem central_axis_mem_SFinset {m : ℕ} {Z : ℤ}
    (hZodd : Z % 2 ≠ 0) (hZle : |Z| ≤ 2 * (m : ℤ) - 1) :
    (1, 0, Z) ∈ SFinset m := by
  rw [mem_SFinset_prop]
  simp only [zabs] at hZle ⊢
  split_ifs <;> omega

/-- Orthogonal convexity along `V`: reducing `|V|` preserves membership in `S_{2m}`. -/
theorem mem_SFinset_of_abs_V_le {m : ℕ} {U V V' Z : ℤ}
    (h : (U, V, Z) ∈ SFinset m) (hV' : V' % 2 = 0) (hle : |V'| ≤ |V|) :
    (U, V', Z) ∈ SFinset m := by
  rw [mem_SFinset_prop] at h ⊢
  simp only [zabs] at h hle ⊢
  split_ifs at h ⊢ <;> omega

/-- Orthogonal convexity along `U`: reducing `|U|` preserves membership in `S_{2m}`. -/
theorem mem_SFinset_of_abs_U_le {m : ℕ} {U U' V Z : ℤ}
    (h : (U, V, Z) ∈ SFinset m) (hU' : U' % 2 ≠ 0) (hle : |U'| ≤ |U|) :
    (U', V, Z) ∈ SFinset m := by
  rw [mem_SFinset_prop] at h ⊢
  simp only [zabs] at h hle ⊢
  split_ifs at h ⊢ <;> omega

/-- Explicit rectangular layer of `S_{2m}` at parity `p : Bool` and block `l : ℕ`. -/
def layerFinset (m : ℕ) (p : Bool) (l : ℕ) : Finset Coord :=
  let Z : ℤ := paritySign p * (2 * (m : ℤ) - 1 - 4 * (l : ℤ))
  (oddIcc (m - l) ×ˢ evenIcc l).image (fun uv => (uv.1, uv.2, Z))

theorem card_layerFinset (m : ℕ) (p : Bool) (l : ℕ) :
    (layerFinset m p l).card = 2 * (m - l) * (2 * l + 1) := by
  unfold layerFinset
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_product, card_oddIcc, card_evenIcc]
  · intro a b hab
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext hab.1 hab.2.1

theorem mem_layerFinset {m : ℕ} {p : Bool} {l : ℕ} {U V Z : ℤ} :
    (U, V, Z) ∈ layerFinset m p l ↔
      U ∈ oddIcc (m - l) ∧ V ∈ evenIcc l ∧
      Z = paritySign p * (2 * (m : ℤ) - 1 - 4 * (l : ℤ)) := by
  unfold layerFinset
  simp only [Finset.mem_image, Finset.mem_product, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl, rfl, rfl⟩
    exact ⟨hu, hv, rfl⟩
  · rintro ⟨hu, hv, hZ⟩
    exact ⟨(U, V), ⟨hu, hv⟩, rfl, rfl, hZ.symm⟩

/-- `SFinset m` is the exact disjoint union of its `2m` rectangular layers `(p, l)`. -/
theorem SFinset_eq_biUnion_layers (m : ℕ) :
    SFinset m =
      ((Finset.univ : Finset Bool) ×ˢ Finset.range m).biUnion
        (fun pl : Bool × ℕ => layerFinset m pl.1 pl.2) := by
  ext ⟨U, V, Z⟩
  simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ, true_and,
    Finset.mem_range, mem_layerFinset, mem_oddIcc, mem_evenIcc, mem_SFinset_prop, zabs]
  constructor
  · intro h
    by_cases hmod : (2 * (m : ℤ) - 1 - Z) % 4 = 0
    · rw [if_pos hmod] at h
      refine ⟨(true, ((2 * (m : ℤ) - 1 - Z) / 4).toNat), ?_, ?_, ?_, ?_⟩ <;>
        simp [paritySign] <;> omega
    · rw [if_neg hmod] at h
      refine ⟨(false, ((2 * (m : ℤ) - 1 + Z) / 4).toNat), ?_, ?_, ?_, ?_⟩ <;>
        simp [paritySign] <;> omega
  · rintro ⟨⟨p, l⟩, hl, ⟨hU1, hU2⟩, ⟨hV1, hV2⟩, hZ⟩
    dsimp only at hU2 hV2 hZ
    cases p <;> simp only [paritySign, ↓reduceIte, Bool.false_eq_true] at hZ <;> split_ifs <;> omega

theorem pairwiseDisjoint_layers (m : ℕ) :
    Set.PairwiseDisjoint (↑((Finset.univ : Finset Bool) ×ˢ Finset.range m) : Set (Bool × ℕ))
      (fun pl : Bool × ℕ => layerFinset m pl.1 pl.2) := by
  intro ⟨p1, l1⟩ h1 ⟨p2, l2⟩ h2 hne
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and,
    Finset.mem_range] at h1 h2
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro ⟨U, V, Z⟩ hz1 hz2
  rw [mem_layerFinset] at hz1 hz2
  have hZ := hz1.2.2.symm.trans hz2.2.2
  dsimp only at hZ
  cases p1 <;> cases p2 <;> simp only [paritySign, ↓reduceIte, Bool.false_eq_true] at hZ
  · exact hne (by congr 1; omega)
  · omega
  · omega
  · exact hne (by congr 1; omega)

end StellatedTower
