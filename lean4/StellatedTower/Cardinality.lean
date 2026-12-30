import StellatedTower.Equipartition
import StellatedTower.RenormDuality

/-!
# StellatedTower.Cardinality

Theorem 3a & 3b:
Exact cubic cardinality formulas for all 10 cell families of `K(S_{2m})`:
`V, E_u, E_v, E_z, E, F_uv, F_uz, F_vz, F, C`, plus the three rigid invariants:
  - `|E_u| = |E_v| + 2m`,
  - `|F_uz| = |F_vz| + 1`,
  - `χ(K(S_{2m})) = V - E + F - C = 1`.
-/

namespace StellatedTower

/-- Disjointness of `EFinset` components gives `|E| = |Eu| + |Ev| + |Ez|`. -/
theorem card_EFinset (m : ℕ) :
    (EFinset m).card = (EuFinset m).card + (EvFinset m).card + (EzFinset m).card := by
  unfold EFinset
  have h1 : Disjoint ((EuFinset m).image (EdgeDir.u, ·)) ((EvFinset m).image (EdgeDir.v, ·)) := by
    rw [Finset.disjoint_left]; intro x hx hy
    simp only [Finset.mem_image] at hx hy
    rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, h⟩; exact EdgeDir.noConfusion (Prod.mk.inj h).1
  have h2 : Disjoint (((EuFinset m).image (EdgeDir.u, ·)) ∪ ((EvFinset m).image (EdgeDir.v, ·)))
      ((EzFinset m).image (EdgeDir.z, ·)) := by
    rw [Finset.disjoint_left]; intro x hx hy
    simp only [Finset.mem_union, Finset.mem_image] at hx hy
    rcases hy with ⟨_, _, rfl⟩
    rcases hx with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact EdgeDir.noConfusion (Prod.mk.inj h).1
  rw [Finset.card_union_of_disjoint h2, Finset.card_union_of_disjoint h1,
    Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
    Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
    Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]

/-- Disjointness of `FFinset` components gives `|F| = |Fuv| + |Fuz| + |Fvz|`. -/
theorem card_FFinset (m : ℕ) :
    (FFinset m).card = (FuvFinset m).card + (FuzFinset m).card + (FvzFinset m).card := by
  unfold FFinset
  have h1 : Disjoint ((FuvFinset m).image (FaceDir.uv, ·)) ((FuzFinset m).image (FaceDir.uz, ·)) := by
    rw [Finset.disjoint_left]; intro x hx hy
    simp only [Finset.mem_image] at hx hy
    rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, h⟩; exact FaceDir.noConfusion (Prod.mk.inj h).1
  have h2 : Disjoint (((FuvFinset m).image (FaceDir.uv, ·)) ∪ ((FuzFinset m).image (FaceDir.uz, ·)))
      ((FvzFinset m).image (FaceDir.vz, ·)) := by
    rw [Finset.disjoint_left]; intro x hx hy
    simp only [Finset.mem_union, Finset.mem_image] at hx hy
    rcases hy with ⟨_, _, rfl⟩
    rcases hx with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact FaceDir.noConfusion (Prod.mk.inj h).1
  rw [Finset.card_union_of_disjoint h2, Finset.card_union_of_disjoint h1,
    Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
    Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
    Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]

/-- Handshaking identity on `G_z`: `2 * |E_z| = |S_{2m}|`. -/
theorem two_mul_card_EzFinset (m : ℕ) : 2 * (EzFinset m).card = (SFinset m).card := by
  -- Sum `vertDeg` over `SFinset m` in two ways.
  have hsum_deg : ∑ x ∈ SFinset m, vertDeg m x = 2 * (EzFinset m).card := by
    unfold vertDeg
    rw [Finset.sum_add_distrib]
    have hup : ∑ x ∈ SFinset m, (if (x.1, x.2.1, x.2.2 + 2) ∈ SFinset m then 1 else 0) =
        (EzFinset m).card := by
      simp [EzFinset, Finset.sum_boole]
    have hdn : ∑ x ∈ SFinset m, (if (x.1, x.2.1, x.2.2 - 2) ∈ SFinset m then 1 else 0) =
        ((SFinset m).filter (fun x => (x.1, x.2.1, x.2.2 - 2) ∈ SFinset m)).card := by
      simp [Finset.sum_boole]
    have hbij : ((SFinset m).filter (fun x => (x.1, x.2.1, x.2.2 - 2) ∈ SFinset m)).card =
        (EzFinset m).card := by
      refine Finset.card_nbij' (fun x => (x.1, x.2.1, x.2.2 - 2)) (fun y => (y.1, y.2.1, y.2.2 + 2))
        ?_ ?_ ?_ ?_
      · intro ⟨U, V, Z⟩ hx
        simp only [Finset.mem_coe, Finset.mem_filter, EzFinset] at hx ⊢
        exact ⟨hx.2, by simpa using hx.1⟩
      · intro ⟨U, V, Z⟩ hy
        simp only [Finset.mem_coe, Finset.mem_filter, EzFinset] at hy ⊢
        exact ⟨hy.2, by simpa using hy.1⟩
      · intro ⟨U, V, Z⟩ _; simp
      · intro ⟨U, V, Z⟩ _; simp
    rw [hup, hdn, hbij, two_mul]
  have hsum_zones : ∑ x ∈ SFinset m, vertDeg m x = 2 * (CoreFinset m).card + (FaceFinset m).card := by
    have hpart : ∀ x ∈ SFinset m,
        vertDeg m x = (if x ∈ CoreFinset m then 2 else 0) + (if x ∈ FaceFinset m then 1 else 0) := by
      intro x hx
      obtain ⟨hC, hF, hR⟩ := theorem1_zone_degree_identity_proof m x hx
      have hle : vertDeg m x ≤ 2 := by
        unfold vertDeg; split_ifs <;> omega
      by_cases h2 : vertDeg m x = 2
      · rw [if_pos (hC.2 h2), if_neg (by rw [hF]; omega), h2]
      · by_cases h1 : vertDeg m x = 1
        · rw [if_neg (by rw [hC]; omega), if_pos (hF.2 h1), h1]
        · have h0 : vertDeg m x = 0 := by omega
          rw [if_neg (by rw [hC]; omega), if_neg (by rw [hF]; omega), h0]
    rw [Finset.sum_congr rfl hpart, Finset.sum_add_distrib]
    have hc : ∑ x ∈ SFinset m, (if x ∈ CoreFinset m then 2 else 0) = 2 * (CoreFinset m).card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      have heq : (SFinset m).filter (fun x => x ∈ CoreFinset m) = CoreFinset m := by
        ext x; simp [CoreFinset]
      rw [heq]
    have hf : ∑ x ∈ SFinset m, (if x ∈ FaceFinset m then 1 else 0) = (FaceFinset m).card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have heq : (SFinset m).filter (fun x => x ∈ FaceFinset m) = FaceFinset m := by
        ext x; simp [FaceFinset]
      rw [heq]
    rw [hc, hf]
  obtain ⟨hC, hF, _⟩ := theorem1_zone_cardinalities_proof m
  have hS := three_mul_card_SFinset m
  have hch := six_mul_choose_three m
  rw [hsum_deg] at hsum_zones
  rw [hC, hF] at hsum_zones
  cases m with
  | zero =>
    have hc0 : Nat.choose 1 3 = 0 := by decide
    simp only [hc0, Nat.mul_zero, Nat.zero_mul] at hS hsum_zones
    omega
  | succ k =>
    simp only [Nat.add_sub_cancel] at hch
    have hcalc : 3 * (2 * (4 * Nat.choose (k + 2) 3) + 2 * (k + 1) * (k + 2)) =
        2 * (k + 1) * (k + 2) * (2 * (k + 1) + 1) := by
      have h1 : 3 * (2 * (4 * Nat.choose (k + 2) 3)) = 4 * (k * (k + 1) * (k + 2)) := by linarith
      have h2 : 4 * (k * (k + 1) * (k + 2)) + 3 * (2 * (k + 1) * (k + 2)) =
          2 * (k + 1) * (k + 2) * (2 * (k + 1) + 1) := by ring
      linarith
    linarith

theorem three_mul_card_EzFinset (m : ℕ) :
    3 * (EzFinset m).card = m * (m + 1) * (2 * m + 1) := by
  have h1 := two_mul_card_EzFinset m
  have h2 := three_mul_card_SFinset m
  linarith

theorem three_mul_card_FuvFinset (m : ℕ) (hm : 1 ≤ m) :
    3 * (FuvFinset m).card = 2 * (m - 1) * m * (2 * m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [card_FuvFinset_succ, three_mul_card_SFinset]
  have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  simp only [Nat.add_sub_cancel, h2]

theorem three_mul_card_CubesFinset (m : ℕ) (hm : 1 ≤ m) :
    3 * (CubesFinset m).card = (m - 1) * m * (2 * m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [card_CubesFinset_succ, three_mul_card_EzFinset]
  have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  simp only [Nat.add_sub_cancel, h2]

/-- Horizontal u-edges on layer `(p, l)`. -/
private def euLayerFinset (m : ℕ) (p : Bool) (l : ℕ) : Finset Coord :=
  let Z : ℤ := paritySign p * (2 * (m : ℤ) - 1 - 4 * (l : ℤ))
  (oddIccStep (m - l) ×ˢ evenIcc l).image (fun uv => (uv.1, uv.2, Z))

/-- Horizontal v-edges on layer `(p, l)`. -/
private def evLayerFinset (m : ℕ) (p : Bool) (l : ℕ) : Finset Coord :=
  let Z : ℤ := paritySign p * (2 * (m : ℤ) - 1 - 4 * (l : ℤ))
  (oddIcc (m - l) ×ˢ evenIccStep l).image (fun uv => (uv.1, uv.2, Z))

private theorem euLayerFinset_eq_filter {m : ℕ} (p : Bool) {l : ℕ} (hl : l < m) :
    euLayerFinset m p l =
      (layerFinset m p l).filter (fun x => (x.1 + 2, x.2.1, x.2.2) ∈ SFinset m) := by
  ext ⟨U, V, Z⟩
  simp only [euLayerFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Prod.mk.injEq, mem_layerFinset, mem_oddIccStep, mem_oddIcc, mem_evenIcc, mem_SFinset_prop, zabs]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨hv1, hv2⟩⟩, rfl, rfl, rfl⟩
    refine ⟨⟨⟨h1, h2⟩, ⟨hv1, hv2⟩, rfl⟩, ?_⟩
    cases p <;> simp only [paritySign] <;> split_ifs <;> omega
  · rintro ⟨⟨⟨h1, h2⟩, ⟨hv1, hv2⟩, hZ⟩, hnext⟩
    refine ⟨(U, V), ⟨⟨⟨h1, h2⟩, ?_⟩, ⟨hv1, hv2⟩⟩, rfl, rfl, hZ.symm⟩
    cases p <;> simp only [paritySign] at hZ <;> subst hZ <;> split_ifs at hnext <;> omega

private theorem evLayerFinset_eq_filter {m : ℕ} (p : Bool) {l : ℕ} (hl : l < m) :
    evLayerFinset m p l =
      (layerFinset m p l).filter (fun x => (x.1, x.2.1 + 2, x.2.2) ∈ SFinset m) := by
  ext ⟨U, V, Z⟩
  simp only [evLayerFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Prod.mk.injEq, mem_layerFinset, mem_evenIccStep, mem_oddIcc, mem_evenIcc, mem_SFinset_prop, zabs]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hu2⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩⟩, rfl, rfl, rfl⟩
    refine ⟨⟨⟨hu1, hu2⟩, ⟨h1, h2⟩, rfl⟩, ?_⟩
    cases p <;> simp only [paritySign] <;> split_ifs <;> omega
  · rintro ⟨⟨⟨hu1, hu2⟩, ⟨h1, h2⟩, hZ⟩, hnext⟩
    refine ⟨(U, V), ⟨⟨hu1, hu2⟩, ⟨⟨h1, h2⟩, ?_⟩⟩, rfl, rfl, hZ.symm⟩
    cases p <;> simp only [paritySign] at hZ <;> subst hZ <;> split_ifs at hnext <;> omega

theorem three_mul_card_EuFinset (m : ℕ) :
    3 * (EuFinset m).card = 2 * m * (2 * m ^ 2 + 1) := by
  have hEu : EuFinset m =
      ((Finset.univ : Finset Bool) ×ˢ Finset.range m).biUnion
        (fun pl : Bool × ℕ => euLayerFinset m pl.1 pl.2) := by
    unfold EuFinset
    rw [SFinset_eq_biUnion_layers, Finset.filter_biUnion]
    refine Finset.biUnion_congr rfl fun ⟨p, l⟩ hpl => ?_
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range] at hpl
    rw [← SFinset_eq_biUnion_layers]
    exact (euLayerFinset_eq_filter p hpl).symm
  have hdisj : Set.PairwiseDisjoint (↑((Finset.univ : Finset Bool) ×ˢ Finset.range m) : Set (Bool × ℕ))
      (fun pl : Bool × ℕ => euLayerFinset m pl.1 pl.2) := by
    intro a ha b hb hne
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_range] at ha hb
    change Disjoint (euLayerFinset m a.1 a.2) (euLayerFinset m b.1 b.2)
    rw [euLayerFinset_eq_filter a.1 ha, euLayerFinset_eq_filter b.1 hb]
    exact (pairwiseDisjoint_layers m (by simpa using ha) (by simpa using hb) hne).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [hEu, Finset.card_biUnion hdisj]
  simp only [Finset.sum_product]
  have hcard : ∀ p : Bool, ∀ l ∈ Finset.range m,
      (euLayerFinset m p l).card = (2 * (m - l) - 1) * (2 * l + 1) := by
    intro p l _
    unfold euLayerFinset
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_product, card_oddIccStep, card_evenIcc]
    · intro a b hab; simp only [Prod.mk.injEq] at hab; exact Prod.ext hab.1 hab.2.1
  have hsum_p : ∀ p : Bool,
      ∑ l ∈ Finset.range m, (euLayerFinset m p l).card =
      ∑ l ∈ Finset.range m, (2 * (m - l) - 1) * (2 * l + 1) :=
    fun p => Finset.sum_congr rfl (hcard p)
  simp only [hsum_p, Fintype.sum_bool]
  have hformula : ∀ n : ℕ, 3 * ∑ l ∈ Finset.range n, (2 * (n - l) - 1) * (2 * l + 1) =
      n * (2 * n ^ 2 + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hsplit : ∑ l ∈ Finset.range (k + 1), (2 * (k + 1 - l) - 1) * (2 * l + 1) =
          (∑ l ∈ Finset.range k, (2 * (k - l) - 1) * (2 * l + 1)) +
          (∑ l ∈ Finset.range k, 2 * (2 * l + 1)) + (2 * k + 1) := by
        rw [Finset.sum_range_succ]
        have h1 : (2 * (k + 1 - k) - 1) * (2 * k + 1) = 2 * k + 1 := by simp
        rw [h1]
        have h2 : ∑ l ∈ Finset.range k, (2 * (k + 1 - l) - 1) * (2 * l + 1) =
            ∑ l ∈ Finset.range k, ((2 * (k - l) - 1) * (2 * l + 1) + 2 * (2 * l + 1)) := by
          refine Finset.sum_congr rfl fun l hl => ?_
          rw [Finset.mem_range] at hl
          have hsub : 2 * (k + 1 - l) - 1 = (2 * (k - l) - 1) + 2 := by omega
          rw [hsub]; ring
        rw [h2, Finset.sum_add_distrib]
      have hodd : ∑ l ∈ Finset.range k, (2 * l + 1) = k ^ 2 := by
        clear ih hsplit
        induction k with
        | zero => simp
        | succ j ihj => rw [Finset.sum_range_succ, ihj]; ring
      have hodd2 : ∑ l ∈ Finset.range k, 2 * (2 * l + 1) = 2 * k ^ 2 := by
        rw [← Finset.mul_sum, hodd]
      rw [hsplit, hodd2, Nat.mul_add, Nat.mul_add, ih]
      ring
  have := hformula m
  linarith

theorem three_mul_card_EvFinset (m : ℕ) :
    3 * (EvFinset m).card = 4 * m * (m ^ 2 - 1) := by
  have hEv : EvFinset m =
      ((Finset.univ : Finset Bool) ×ˢ Finset.range m).biUnion
        (fun pl : Bool × ℕ => evLayerFinset m pl.1 pl.2) := by
    unfold EvFinset
    rw [SFinset_eq_biUnion_layers, Finset.filter_biUnion]
    refine Finset.biUnion_congr rfl fun ⟨p, l⟩ hpl => ?_
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range] at hpl
    rw [← SFinset_eq_biUnion_layers]
    exact (evLayerFinset_eq_filter p hpl).symm
  have hdisj : Set.PairwiseDisjoint (↑((Finset.univ : Finset Bool) ×ˢ Finset.range m) : Set (Bool × ℕ))
      (fun pl : Bool × ℕ => evLayerFinset m pl.1 pl.2) := by
    intro a ha b hb hne
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_range] at ha hb
    change Disjoint (evLayerFinset m a.1 a.2) (evLayerFinset m b.1 b.2)
    rw [evLayerFinset_eq_filter a.1 ha, evLayerFinset_eq_filter b.1 hb]
    exact (pairwiseDisjoint_layers m (by simpa using ha) (by simpa using hb) hne).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [hEv, Finset.card_biUnion hdisj]
  simp only [Finset.sum_product]
  have hcard : ∀ p : Bool, ∀ l ∈ Finset.range m,
      (evLayerFinset m p l).card = 2 * (m - l) * (2 * l) := by
    intro p l _
    unfold evLayerFinset
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_product, card_oddIcc, card_evenIccStep]
    · intro a b hab; simp only [Prod.mk.injEq] at hab; exact Prod.ext hab.1 hab.2.1
  have hsum_p : ∀ p : Bool,
      ∑ l ∈ Finset.range m, (evLayerFinset m p l).card =
      ∑ l ∈ Finset.range m, 2 * (m - l) * (2 * l) :=
    fun p => Finset.sum_congr rfl (hcard p)
  simp only [hsum_p, Fintype.sum_bool]
  have hformula : ∀ n : ℕ, 3 * ∑ l ∈ Finset.range n, 2 * (n - l) * (2 * l) =
      2 * n * (n ^ 2 - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hsplit : ∑ l ∈ Finset.range (k + 1), 2 * (k + 1 - l) * (2 * l) =
          (∑ l ∈ Finset.range k, 2 * (k - l) * (2 * l)) +
          (∑ l ∈ Finset.range k, 4 * l) + 4 * k := by
        rw [Finset.sum_range_succ]
        have h1 : 2 * (k + 1 - k) * (2 * k) = 4 * k := by
          simp only [Nat.add_sub_cancel_left]; ring
        rw [h1]
        have h2 : ∑ l ∈ Finset.range k, 2 * (k + 1 - l) * (2 * l) =
            ∑ l ∈ Finset.range k, (2 * (k - l) * (2 * l) + 4 * l) := by
          refine Finset.sum_congr rfl fun l hl => ?_
          rw [Finset.mem_range] at hl
          have hsub : k + 1 - l = (k - l) + 1 := by omega
          rw [hsub]; ring
        rw [h2, Finset.sum_add_distrib]
      have htri : ∑ l ∈ Finset.range k, 4 * l = 2 * k * (k - 1) := by
        clear ih hsplit
        induction k with
        | zero => simp
        | succ j ihj =>
          rw [Finset.sum_range_succ, ihj]
          cases j with
          | zero => simp
          | succ i => simp only [Nat.add_sub_cancel]; ring
      rw [hsplit, htri, Nat.mul_add, Nat.mul_add, ih]
      cases k with
      | zero => simp
      | succ j =>
        have hsq1 : (j + 1) ^ 2 - 1 = j * (j + 2) := by
          have : (j + 1) ^ 2 = j * (j + 2) + 1 := by ring
          omega
        have hsq2 : (j + 2) ^ 2 - 1 = (j + 1) * (j + 3) := by
          have : (j + 2) ^ 2 = (j + 1) * (j + 3) + 1 := by ring
          omega
        rw [hsq1, hsq2]
        simp only [Nat.add_sub_cancel]
        ring
  have := hformula m
  linarith

/-- Exact vertical-gap characterization of `EzFinset`, `FuzFinset`, and `FvzFinset`.
For gap index `k ∈ {0, ..., 2m - 2}`, `Z = -(2m - 1) + 2k` and `r = min (k + 1) (2m - 1 - k)`. -/
private def gapRadius (m k : ℕ) : ℕ := min (k + 1) (2 * m - 1 - k)

private def fuzGapFinset (m k : ℕ) : Finset Coord :=
  let Z : ℤ := -(2 * (m : ℤ) - 1) + 2 * (k : ℤ)
  let r := gapRadius m k
  (oddIccStep ((r + 1) / 2) ×ˢ evenIcc (r / 2)).image (fun uv => (uv.1, uv.2, Z))

private def fvzGapFinset (m k : ℕ) : Finset Coord :=
  let Z : ℤ := -(2 * (m : ℤ) - 1) + 2 * (k : ℤ)
  let r := gapRadius m k
  (oddIcc ((r + 1) / 2) ×ˢ evenIccStep (r / 2)).image (fun uv => (uv.1, uv.2, Z))

private theorem mem_EzFinset_gap {m : ℕ} {U V Z : ℤ} :
    (U, V, Z) ∈ EzFinset m ↔
      ∃ k < 2 * m - 1,
        Z = -(2 * (m : ℤ) - 1) + 2 * (k : ℤ) ∧
        U ∈ oddIcc ((gapRadius m k + 1) / 2) ∧
        V ∈ evenIcc (gapRadius m k / 2) := by
  simp only [EzFinset, Finset.mem_filter, mem_SFinset_prop, mem_oddIcc, mem_evenIcc, gapRadius, zabs]
  constructor
  · rintro ⟨h0, h1⟩
    have hZlo : -(2 * (m : ℤ) - 1) ≤ Z := by omega
    have hZhi : Z ≤ 2 * (m : ℤ) - 3 := by omega
    refine ⟨((Z + (2 * (m : ℤ) - 1)) / 2).toNat, ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · split_ifs at h0 h1 <;> omega
    · split_ifs at h0 h1 <;> omega
  · rintro ⟨k, hk, rfl, ⟨hU1, hU2⟩, ⟨hV1, hV2⟩⟩
    refine ⟨?_, ?_⟩ <;> split_ifs <;> omega

private theorem FuzFinset_eq_biUnion_gaps (m : ℕ) :
    FuzFinset m = (Finset.range (2 * m - 1)).biUnion (fuzGapFinset m) := by
  ext ⟨U, V, Z⟩
  simp only [FuzFinset, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
    fuzGapFinset, Finset.mem_image, Finset.mem_product, Prod.mk.injEq, mem_oddIccStep]
  have hiff : ((U, V, Z) ∈ SFinset m ∧ (U + 2, V, Z) ∈ SFinset m ∧
      (U, V, Z + 2) ∈ SFinset m ∧ (U + 2, V, Z + 2) ∈ SFinset m) ↔
      ((U, V, Z) ∈ EzFinset m ∧ (U + 2, V, Z) ∈ EzFinset m) := by
    simp only [EzFinset, Finset.mem_filter]; tauto
  rw [hiff]
  constructor
  · rintro ⟨h0, h1⟩
    rw [mem_EzFinset_gap] at h0 h1
    rcases h0 with ⟨k, hk, hZ, hU, hV⟩
    rcases h1 with ⟨k', hk', hZ', hU', _⟩
    have hk_eq : k' = k := by omega
    rw [hk_eq] at hU'
    exact ⟨k, hk, (U, V), ⟨⟨hU, hU'⟩, hV⟩, rfl, rfl, hZ.symm⟩
  · rintro ⟨k, hk, ⟨u, v⟩, ⟨⟨hu1, hu2⟩, hv⟩, rfl, rfl, rfl⟩
    rw [mem_EzFinset_gap, mem_EzFinset_gap]
    exact ⟨⟨k, hk, rfl, hu1, hv⟩, ⟨k, hk, rfl, hu2, hv⟩⟩

private theorem FvzFinset_eq_biUnion_gaps (m : ℕ) :
    FvzFinset m = (Finset.range (2 * m - 1)).biUnion (fvzGapFinset m) := by
  ext ⟨U, V, Z⟩
  simp only [FvzFinset, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
    fvzGapFinset, Finset.mem_image, Finset.mem_product, Prod.mk.injEq, mem_evenIccStep]
  have hiff : ((U, V, Z) ∈ SFinset m ∧ (U, V + 2, Z) ∈ SFinset m ∧
      (U, V, Z + 2) ∈ SFinset m ∧ (U, V + 2, Z + 2) ∈ SFinset m) ↔
      ((U, V, Z) ∈ EzFinset m ∧ (U, V + 2, Z) ∈ EzFinset m) := by
    simp only [EzFinset, Finset.mem_filter]; tauto
  rw [hiff]
  constructor
  · rintro ⟨h0, h1⟩
    rw [mem_EzFinset_gap] at h0 h1
    rcases h0 with ⟨k, hk, hZ, hU, hV⟩
    rcases h1 with ⟨k', hk', hZ', _, hV'⟩
    have hk_eq : k' = k := by omega
    rw [hk_eq] at hV'
    exact ⟨k, hk, (U, V), ⟨hU, ⟨hV, hV'⟩⟩, rfl, rfl, hZ.symm⟩
  · rintro ⟨k, hk, ⟨u, v⟩, ⟨hu, ⟨hv1, hv2⟩⟩, rfl, rfl, rfl⟩
    rw [mem_EzFinset_gap, mem_EzFinset_gap]
    exact ⟨⟨k, hk, rfl, hu, hv1⟩, ⟨k, hk, rfl, hu, hv2⟩⟩

private theorem card_fuzGapFinset (m k : ℕ) :
    (fuzGapFinset m k).card =
      (2 * ((gapRadius m k + 1) / 2) - 1) * (2 * (gapRadius m k / 2) + 1) := by
  unfold fuzGapFinset
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_product, card_oddIccStep, card_evenIcc]
  · intro a b hab; simp only [Prod.mk.injEq] at hab; exact Prod.ext hab.1 hab.2.1

private theorem card_fvzGapFinset (m k : ℕ) :
    (fvzGapFinset m k).card =
      (2 * ((gapRadius m k + 1) / 2)) * (2 * (gapRadius m k / 2)) := by
  unfold fvzGapFinset
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_product, card_oddIcc, card_evenIccStep]
  · intro a b hab; simp only [Prod.mk.injEq] at hab; exact Prod.ext hab.1 hab.2.1

/-- On each gap of radius `r ≥ 1`: `fuz - fvz = (-1)^{r+1}` and `fuz + fvz = 2r² - 1`. -/
private theorem gap_fuz_fvz_sum_diff {r : ℕ} (hr : 1 ≤ r) :
    (2 * ((r + 1) / 2) - 1) * (2 * (r / 2) + 1) + (2 * ((r + 1) / 2)) * (2 * (r / 2)) =
      2 * r ^ 2 - 1 ∧
    (((2 * ((r + 1) / 2) - 1) * (2 * (r / 2) + 1) : ℕ) : ℤ) -
      (((2 * ((r + 1) / 2)) * (2 * (r / 2)) : ℕ) : ℤ) =
      if r % 2 = 1 then 1 else -1 := by
  rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have ht : 1 ≤ t := by omega
    have h1 : (t + t + 1) / 2 = t := by omega
    have h2 : (t + t) / 2 = t := by omega
    have hmod : (t + t) % 2 ≠ 1 := by omega
    rw [h1, h2, if_neg hmod]
    have h2t : 1 ≤ 2 * t := by omega
    have hsq : 1 ≤ 2 * (t + t) ^ 2 := by nlinarith
    constructor
    · zify [h2t, hsq]; ring
    · push_cast [Nat.cast_sub h2t]; ring
  · have h1 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
    have h2 : (2 * t + 1) / 2 = t := by omega
    have hmod : (2 * t + 1) % 2 = 1 := by omega
    rw [h1, h2, if_pos hmod]
    have h2t : 1 ≤ 2 * (t + 1) := by omega
    have hsq : 1 ≤ 2 * (2 * t + 1) ^ 2 := by nlinarith
    constructor
    · zify [h2t, hsq]; ring
    · push_cast [Nat.cast_sub h2t]; ring

private theorem sum_alt_odd_len (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n + 1), (if (k + 1) % 2 = 1 then (1 : ℤ) else -1) = 1 := by
  induction n with
  | zero => simp
  | succ j ih =>
    have h2 : 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h_even : (2 * j + 1 + 1) % 2 ≠ 1 := by omega
    have h_odd : (2 * j + 1 + 1 + 1) % 2 = 1 := by omega
    rw [if_neg h_even, if_pos h_odd]
    ring

/-- The m-independent invariant `|F_uz| = |F_vz| + 1` and exact cubic formulas for `F_uz`, `F_vz`. -/
theorem card_Fuz_Fvz (m : ℕ) (hm : 1 ≤ m) :
    (FuzFinset m).card = (FvzFinset m).card + 1 ∧
    3 * (FvzFinset m).card = 2 * (m - 1) * m * (m + 1) ∧
    3 * (FuzFinset m).card = 2 * (m - 1) * m * (m + 1) + 3 := by
  have hdisj_uz : Set.PairwiseDisjoint (↑(Finset.range (2 * m - 1)) : Set ℕ) (fuzGapFinset m) := by
    intro a _ b _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ⟨U, V, Z⟩ ha hb
    simp only [fuzGapFinset, Finset.mem_image, Prod.mk.injEq] at ha hb
    rcases ha with ⟨_, _, _, _, hZa⟩
    rcases hb with ⟨_, _, _, _, hZb⟩
    exact hne (by omega)
  have hdisj_vz : Set.PairwiseDisjoint (↑(Finset.range (2 * m - 1)) : Set ℕ) (fvzGapFinset m) := by
    intro a _ b _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ⟨U, V, Z⟩ ha hb
    simp only [fvzGapFinset, Finset.mem_image, Prod.mk.injEq] at ha hb
    rcases ha with ⟨_, _, _, _, hZa⟩
    rcases hb with ⟨_, _, _, _, hZb⟩
    exact hne (by omega)
  have hFuzCard : (FuzFinset m).card =
      ∑ k ∈ Finset.range (2 * m - 1),
        (2 * ((gapRadius m k + 1) / 2) - 1) * (2 * (gapRadius m k / 2) + 1) := by
    rw [FuzFinset_eq_biUnion_gaps, Finset.card_biUnion hdisj_uz]
    exact Finset.sum_congr rfl fun k _ => card_fuzGapFinset m k
  have hFvzCard : (FvzFinset m).card =
      ∑ k ∈ Finset.range (2 * m - 1),
        (2 * ((gapRadius m k + 1) / 2)) * (2 * (gapRadius m k / 2)) := by
    rw [FvzFinset_eq_biUnion_gaps, Finset.card_biUnion hdisj_vz]
    exact Finset.sum_congr rfl fun k _ => card_fvzGapFinset m k
  -- Difference = 1
  have hdiff : ((FuzFinset m).card : ℤ) - ((FvzFinset m).card : ℤ) = 1 := by
    rw [hFuzCard, hFvzCard, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    have hcongr : ∀ k ∈ Finset.range (2 * m - 1),
        (((2 * ((gapRadius m k + 1) / 2) - 1) * (2 * (gapRadius m k / 2) + 1) : ℕ) : ℤ) -
        (((2 * ((gapRadius m k + 1) / 2)) * (2 * (gapRadius m k / 2)) : ℕ) : ℤ) =
        if (k + 1) % 2 = 1 then 1 else -1 := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hr : 1 ≤ gapRadius m k := by unfold gapRadius; omega
      have hpar : gapRadius m k % 2 = (k + 1) % 2 := by unfold gapRadius; omega
      have hd := (gap_fuz_fvz_sum_diff hr).2
      rw [hpar] at hd
      exact hd
    rw [Finset.sum_congr rfl hcongr]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hlen : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    rw [hlen]
    exact sum_alt_odd_len j
  -- Sum: 3 * (Fuz + Fvz) = 4*(m-1)*m*(m+1) + 3
  have hsum : 3 * ((FuzFinset m).card + (FvzFinset m).card) = 4 * (m - 1) * m * (m + 1) + 3 := by
    rw [hFuzCard, hFvzCard, ← Finset.sum_add_distrib]
    have hcongr : ∀ k ∈ Finset.range (2 * m - 1),
        (2 * ((gapRadius m k + 1) / 2) - 1) * (2 * (gapRadius m k / 2) + 1) +
        (2 * ((gapRadius m k + 1) / 2)) * (2 * (gapRadius m k / 2)) =
        2 * (gapRadius m k) ^ 2 - 1 := by
      intro k hk
      rw [Finset.mem_range] at hk
      exact (gap_fuz_fvz_sum_diff (by unfold gapRadius; omega)).1
    rw [Finset.sum_congr rfl hcongr]
    -- Split `range (2m - 1)` into `k < m - 1`, `k = m - 1`, and `k > m - 1`
    have hgap_sum : ∀ n : ℕ, 1 ≤ n →
        3 * ∑ k ∈ Finset.range (2 * n - 1), (2 * (gapRadius n k) ^ 2 - 1) =
        4 * (n - 1) * n * (n + 1) + 3 := by
      intro n hn
      -- Rewrite sum of `(2 * r^2 - 1)` by splitting into two halves + middle!
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
      clear hn
      induction j with
      | zero => simp [gapRadius]
      | succ i ih =>
        -- Compare `n = i + 2` with `n = i + 1`:
        -- `gapRadius (i+2) k` for `k = 0..2i+2` is `[1, 2, ..., i+1, i+2, i+1, ..., 2, 1]`,
        -- whereas `gapRadius (i+1) k` for `k = 0..2i` is `[1, 2, ..., i+1, ..., 2, 1]`.
        -- Adding 2 elements: one `i+1` and one `i+2`!
        have hstep :
            ∑ k ∈ Finset.range (2 * (i + 2) - 1), (2 * (gapRadius (i + 2) k) ^ 2 - 1) =
            (∑ k ∈ Finset.range (2 * (i + 1) - 1), (2 * (gapRadius (i + 1) k) ^ 2 - 1)) +
            (2 * (i + 1) ^ 2 - 1) + (2 * (i + 2) ^ 2 - 1) := by
          -- Split both sums at their midpoints using `sum_range_add`
          have hL : ∀ t : ℕ,
              ∑ k ∈ Finset.range (2 * (t + 1) - 1), (2 * (gapRadius (t + 1) k) ^ 2 - 1) =
              2 * (∑ k ∈ Finset.range t, (2 * (k + 1) ^ 2 - 1)) + (2 * (t + 1) ^ 2 - 1) := by
            intro t
            have hlen : 2 * (t + 1) - 1 = (t + 1) + t := by omega
            rw [hlen, Finset.sum_range_add, Finset.sum_range_succ]
            have hleft : ∑ k ∈ Finset.range t, (2 * (gapRadius (t + 1) k) ^ 2 - 1) =
                ∑ k ∈ Finset.range t, (2 * (k + 1) ^ 2 - 1) := by
              refine Finset.sum_congr rfl fun k hk => ?_
              rw [Finset.mem_range] at hk
              unfold gapRadius; congr 3; omega
            have hmid : gapRadius (t + 1) t = t + 1 := by unfold gapRadius; omega
            have hright : ∑ k ∈ Finset.range t, (2 * (gapRadius (t + 1) (t + 1 + k)) ^ 2 - 1) =
                ∑ k ∈ Finset.range t, (2 * (k + 1) ^ 2 - 1) := by
              refine Finset.sum_nbij' (fun k => t - 1 - k) (fun k => t - 1 - k) ?_ ?_ ?_ ?_ ?_
              · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
              · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
              · intro k hk; rw [Finset.mem_range] at hk; omega
              · intro k hk; rw [Finset.mem_range] at hk; omega
              · intro k hk; rw [Finset.mem_range] at hk; unfold gapRadius; congr 3; omega
            rw [hleft, hmid, hright]
            ring
          rw [hL (i + 1), hL i, Finset.sum_range_succ]
          ring
        rw [hstep, Nat.mul_add, Nat.mul_add, ih]
        simp only [Nat.add_sub_cancel]
        have h1 : 1 ≤ 2 * (i + 1) ^ 2 := by nlinarith
        have h2 : 1 ≤ 2 * (i + 2) ^ 2 := by nlinarith
        zify [h1, h2]
        ring
    exact hgap_sum m hm
  have hdiff_nat : (FuzFinset m).card = (FvzFinset m).card + 1 := by omega
  refine ⟨hdiff_nat, ?_, ?_⟩ <;> linarith

theorem theorem3_cell_polynomials_proof (m : ℕ) (hm : 1 ≤ m) :
    3 * (SFinset m).card = 2 * m * (m + 1) * (2 * m + 1) ∧
    3 * (EuFinset m).card = 2 * m * (2 * m ^ 2 + 1) ∧
    3 * (EvFinset m).card = 4 * m * (m ^ 2 - 1) ∧
    3 * (EzFinset m).card = m * (m + 1) * (2 * m + 1) ∧
    3 * (EFinset m).card = m * (2 * m + 1) * (5 * m - 1) ∧
    3 * (FuvFinset m).card = 2 * (m - 1) * m * (2 * m - 1) ∧
    3 * (FvzFinset m).card = 2 * (m - 1) * m * (m + 1) ∧
    3 * (FuzFinset m).card = 2 * (m - 1) * m * (m + 1) + 3 ∧
    3 * (FFinset m).card = 2 * m * (m - 1) * (4 * m + 1) + 3 ∧
    3 * (CubesFinset m).card = (m - 1) * m * (2 * m - 1) := by
  have hS := three_mul_card_SFinset m
  have hEu := three_mul_card_EuFinset m
  have hEv := three_mul_card_EvFinset m
  have hEz := three_mul_card_EzFinset m
  have hFuv := three_mul_card_FuvFinset m hm
  obtain ⟨_, hFvz, hFuz⟩ := card_Fuz_Fvz m hm
  have hC := three_mul_card_CubesFinset m hm
  have hE : 3 * (EFinset m).card = m * (2 * m + 1) * (5 * m - 1) := by
    rw [card_EFinset, Nat.mul_add, Nat.mul_add, hEu, hEv, hEz]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hsq : (k + 1) ^ 2 - 1 = k * (k + 2) := by
      have : (k + 1) ^ 2 = k * (k + 2) + 1 := by ring
      omega
    have h5 : 5 * (k + 1) - 1 = 5 * k + 4 := by omega
    rw [hsq, h5]; ring
  have hF : 3 * (FFinset m).card = 2 * m * (m - 1) * (4 * m + 1) + 3 := by
    rw [card_FFinset, Nat.mul_add, Nat.mul_add, hFuv, hFuz, hFvz]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    simp only [Nat.add_sub_cancel, h2]
    ring
  exact ⟨hS, hEu, hEv, hEz, hE, hFuv, hFvz, hFuz, hF, hC⟩

theorem theorem3_rigid_invariants_proof (m : ℕ) (hm : 1 ≤ m) :
    (EuFinset m).card = (EvFinset m).card + 2 * m ∧
    (FuzFinset m).card = (FvzFinset m).card + 1 ∧
    ((SFinset m).card : ℤ) - (EFinset m).card + (FFinset m).card - (CubesFinset m).card = 1 := by
  obtain ⟨hS, hEu, hEv, _, hE, _, _, _, hF, hC⟩ := theorem3_cell_polynomials_proof m hm
  obtain ⟨hdiff, _, _⟩ := card_Fuz_Fvz m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hsq : (k + 1) ^ 2 - 1 = k * (k + 2) := by
    have : (k + 1) ^ 2 = k * (k + 2) + 1 := by ring
    omega
  have h5 : 5 * (k + 1) - 1 = 5 * k + 4 := by omega
  have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  simp only [Nat.add_sub_cancel, hsq, h5, h2] at hS hEu hEv hE hF hC
  refine ⟨?_, hdiff, ?_⟩
  · have hlin : 2 * (k + 1) * (2 * (k + 1) ^ 2 + 1) =
        4 * (k + 1) * (k * (k + 2)) + 3 * (2 * (k + 1)) := by ring
    omega
  · have hS' : (3 : ℤ) * (SFinset (k + 1)).card = 2 * (k + 1) * (k + 2) * (2 * k + 3) := by
      exact_mod_cast hS
    have hE' : (3 : ℤ) * (EFinset (k + 1)).card = (k + 1) * (2 * k + 3) * (5 * k + 4) := by
      exact_mod_cast hE
    have hF' : (3 : ℤ) * (FFinset (k + 1)).card = 2 * (k + 1) * k * (4 * k + 5) + 3 := by
      exact_mod_cast hF
    have hC' : (3 : ℤ) * (CubesFinset (k + 1)).card = k * (k + 1) * (2 * k + 1) := by
      exact_mod_cast hC
    linarith

end StellatedTower
