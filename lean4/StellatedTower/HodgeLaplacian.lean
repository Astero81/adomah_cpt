import StellatedTower.DefsV2
import StellatedTower.Lattice
import StellatedTower.MatrixSpectrum
import Mathlib.Tactic

/-!
# StellatedTower.HodgeLaplacian — Theorem 8: Full 3D Bipartiteness & Hodge `Δ₃` Symmetry

Proves both parts of Theorem 8:
  1. `theorem8_full_3D_bipartite_balance_proof`:
     - Every edge in `E_u ∪ E_v ∪ E_z` connects opposite `sublatticeColor` nodes.
     - Exact sublattice balance `|A_m| = |B_m|` via mirror involution `(U, V, Z) ↦ (-U, V, Z)`.
     - For every `g : ℝ`, `H_full m g` is Hermitian, anticommutes with `Γ_S m`,
       and has reflection-symmetric eigenvalue multiset `λ ↔ -λ`.
  2. `theorem8_hodge_L3_spectral_symmetry_proof`:
     - Exact matrix identity `L3 m = 6 • I - A_dualCube m`.
     - Strict bipartiteness of the dual cube graph via `sublatticeColor`.
     - `Γ_C m * L3 m * Γ_C m = 12 • I - L3 m` and exact spectral reflection symmetry
       `λ ↔ 12 - λ` for all `m ≥ 1`.
-/

namespace StellatedTower

open Matrix Polynomial

/-! ## General Spectral Reflection Lemma for Hermitian Matrices -/

/-- If `M` is a real Hermitian matrix and `Γ` is an involution (`Γ * Γ = 1`)
such that `Γ * M * Γ = c • 1 - M`, then the eigenvalue multiset of `M` is
strictly symmetric around `c / 2`: `λ ↦ c - λ` preserves the spectrum. -/
lemma hermitian_spectrum_reflection {α : Type*} [Fintype α] [DecidableEq α]
    {M Γ : Matrix α α ℝ} (hM : M.IsHermitian) (c : ℝ)
    (hΓ : Γ * Γ = 1) (hrefl : Γ * M * Γ = c • (1 : Matrix α α ℝ) - M) :
    (Finset.univ.val.map hM.eigenvalues).map (fun x => c - x) =
      Finset.univ.val.map hM.eigenvalues := by
  have hcp_eq : M.charpoly = (c • (1 : Matrix α α ℝ) - M).charpoly := by
    calc M.charpoly = (M * (Γ * Γ)).charpoly := by rw [hΓ, mul_one]
      _ = ((M * Γ) * Γ).charpoly := by rw [Matrix.mul_assoc]
      _ = (Γ * (M * Γ)).charpoly := Matrix.charpoly_mul_comm (M * Γ) Γ
      _ = (Γ * M * Γ).charpoly := by rw [Matrix.mul_assoc]
      _ = (c • (1 : Matrix α α ℝ) - M).charpoly := by rw [hrefl]
  -- Diagonalize `M` using its orthogonal eigenvector matrix `U = hM.eigenvectorUnitary`
  let U : Matrix α α ℝ := (hM.eigenvectorUnitary : Matrix α α ℝ)
  have hUU : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hM.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUtU : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hM.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hdiag : Uᵀ * M * U = Matrix.diagonal hM.eigenvalues := by
    have hspec := hM.spectral_theorem
    -- `hspec : M = U * diagonal (RCLike.ofReal ∘ eigenvalues) * star U`
    have h1 : M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hspec
    calc Uᵀ * M * U = Uᵀ * (U * Matrix.diagonal hM.eigenvalues * Uᵀ) * U := by conv_lhs => rw [h1]
      _ = (Uᵀ * U) * Matrix.diagonal hM.eigenvalues * (Uᵀ * U) := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal hM.eigenvalues := by rw [hUtU, one_mul, mul_one]
  have hdiag_refl : Uᵀ * (c • (1 : Matrix α α ℝ) - M) * U =
      Matrix.diagonal (fun i => c - hM.eigenvalues i) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUtU, hdiag]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> ring
  have hcp_refl : (c • (1 : Matrix α α ℝ) - M).charpoly =
      ∏ i : α, (Polynomial.X - Polynomial.C (c - hM.eigenvalues i)) := by
    calc (c • (1 : Matrix α α ℝ) - M).charpoly
        = ((c • (1 : Matrix α α ℝ) - M) * (U * Uᵀ)).charpoly := by rw [hUU, mul_one]
      _ = (((c • (1 : Matrix α α ℝ) - M) * U) * Uᵀ).charpoly := by rw [Matrix.mul_assoc]
      _ = (Uᵀ * ((c • (1 : Matrix α α ℝ) - M) * U)).charpoly := Matrix.charpoly_mul_comm _ Uᵀ
      _ = (Uᵀ * (c • (1 : Matrix α α ℝ) - M) * U).charpoly := by rw [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i => c - hM.eigenvalues i)).charpoly := by rw [hdiag_refl]
      _ = ∏ i : α, (Polynomial.X - Polynomial.C (c - hM.eigenvalues i)) := Matrix.charpoly_diagonal _
  have hroots_prod : (∏ i : α, (Polynomial.X - Polynomial.C (c - hM.eigenvalues i))).roots =
      Finset.univ.val.map (fun i => c - hM.eigenvalues i) := by
    rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  calc (Finset.univ.val.map hM.eigenvalues).map (fun x => c - x)
      = Finset.univ.val.map (fun i => c - hM.eigenvalues i) := by rw [Multiset.map_map]; rfl
    _ = (∏ i : α, (Polynomial.X - Polynomial.C (c - hM.eigenvalues i))).roots := hroots_prod.symm
    _ = (c • (1 : Matrix α α ℝ) - M).charpoly.roots := by rw [hcp_refl]
    _ = M.charpoly.roots := by rw [hcp_eq]
    _ = Finset.univ.val.map hM.eigenvalues := hM.roots_charpoly_eq_eigenvalues

/-! ## Part 1: Full 3D Bipartiteness, Sublattice Balance, and Chiral Symmetry of `H(g)` -/

private lemma sublatticeColor_shift_u (x : Coord) (heven : (x.1 + x.2.1 + x.2.2) % 2 = 0) :
    sublatticeColor x ≠ sublatticeColor (x.1 + 2, x.2.1, x.2.2) := by
  unfold sublatticeColor; simp only [ne_eq, decide_eq_decide]; omega

private lemma sublatticeColor_shift_v (x : Coord) (heven : (x.1 + x.2.1 + x.2.2) % 2 = 0) :
    sublatticeColor x ≠ sublatticeColor (x.1, x.2.1 + 2, x.2.2) := by
  unfold sublatticeColor; simp only [ne_eq, decide_eq_decide]; omega

private lemma sublatticeColor_shift_z (x : Coord) (heven : (x.1 + x.2.1 + x.2.2) % 2 = 0) :
    sublatticeColor x ≠ sublatticeColor (x.1, x.2.1, x.2.2 + 2) := by
  unfold sublatticeColor; simp only [ne_eq, decide_eq_decide]; omega

private lemma sum_coords_even_of_mem_SFinset {m : ℕ} {x : Coord} (hx : x ∈ SFinset m) :
    (x.1 + x.2.1 + x.2.2) % 2 = 0 := by
  rcases x with ⟨U, V, Z⟩
  rw [mem_SFinset_prop] at hx
  rcases hx with ⟨hU, hV, hZ, _, _⟩
  dsimp only
  omega

private lemma sublatticeColor_flip_abs_two {a b : Coord}
    (ha : (a.1 + a.2.1 + a.2.2) % 2 = 0)
    (hstep : (|a.1 - b.1| = 2 ∧ a.2.1 = b.2.1 ∧ a.2.2 = b.2.2) ∨
             (a.1 = b.1 ∧ |a.2.1 - b.2.1| = 2 ∧ a.2.2 = b.2.2) ∨
             (a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ |a.2.2 - b.2.2| = 2)) :
    sublatticeColor a ≠ sublatticeColor b := by
  unfold sublatticeColor; simp only [ne_eq, decide_eq_decide]
  rcases hstep with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    (rcases abs_eq (by norm_num : (0 : ℤ) ≤ 2) |>.mp (by assumption) with h | h <;> omega)

private lemma sublatticeSign_mul_self (x : Coord) :
    sublatticeSign x * sublatticeSign x = 1 := by
  unfold sublatticeSign; split_ifs <;> norm_num

private lemma sublatticeSign_mul_of_ne {a b : Coord} (hne : sublatticeColor a ≠ sublatticeColor b) :
    sublatticeSign a * sublatticeSign b = -1 := by
  unfold sublatticeSign
  cases ha : sublatticeColor a <;> cases hb : sublatticeColor b <;> simp_all

lemma mirrorU_mem_SFinset {m : ℕ} {x : Coord} (hx : x ∈ SFinset m) :
    (-x.1, x.2.1, x.2.2) ∈ SFinset m := by
  rw [mem_SFinset_prop] at hx ⊢
  rcases hx with ⟨hU, hV, hZ, hZb, hcond⟩
  refine ⟨by omega, hV, hZ, hZb, ?_⟩
  simp only [abs_neg]; exact hcond

lemma mirrorU_flips_color {m : ℕ} {x : Coord} (hx : x ∈ SFinset m) :
    sublatticeColor (-x.1, x.2.1, x.2.2) = !sublatticeColor x := by
  rw [mem_SFinset_prop] at hx
  rcases hx with ⟨hU, hV, hZ, _, _⟩
  unfold sublatticeColor
  cases h : decide (((x.1 + x.2.1 + x.2.2) / 2) % 2 = 0)
  · simp only [Bool.not_false, decide_eq_true_eq]
    simp only [decide_eq_false_iff_not] at h
    omega
  · simp only [Bool.not_true, decide_eq_false_iff_not]
    simp only [decide_eq_true_eq] at h
    omega

lemma H_u_isHermitian (m : ℕ) : (H_u m).IsHermitian := by
  ext a b
  simp only [conjTranspose_apply, star_trivial, H_u]
  have hiff : (|b.1.1 - a.1.1| = 2 ∧ b.1.2.1 = a.1.2.1 ∧ b.1.2.2 = a.1.2.2) ↔
      (|a.1.1 - b.1.1| = 2 ∧ a.1.2.1 = b.1.2.1 ∧ a.1.2.2 = b.1.2.2) := by
    rw [abs_sub_comm]; tauto
  simp only [hiff]

lemma H_v_isHermitian (m : ℕ) : (H_v m).IsHermitian := by
  ext a b
  simp only [conjTranspose_apply, star_trivial, H_v]
  have hiff : (b.1.1 = a.1.1 ∧ |b.1.2.1 - a.1.2.1| = 2 ∧ b.1.2.2 = a.1.2.2) ↔
      (a.1.1 = b.1.1 ∧ |a.1.2.1 - b.1.2.1| = 2 ∧ a.1.2.2 = b.1.2.2) := by
    rw [abs_sub_comm]; tauto
  simp only [hiff]

lemma H_full_isHermitian (m : ℕ) (g : ℝ) : (H_full m g).IsHermitian := by
  unfold H_full Matrix.IsHermitian
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    star_trivial, H_z_isHermitian m, H_u_isHermitian m, H_v_isHermitian m]

theorem theorem8_full_3D_bipartite_balance_proof (m : ℕ) (_hm : 1 ≤ m) :
    (∀ x ∈ EuFinset m, sublatticeColor x ≠ sublatticeColor (x.1 + 2, x.2.1, x.2.2)) ∧
    (∀ x ∈ EvFinset m, sublatticeColor x ≠ sublatticeColor (x.1, x.2.1 + 2, x.2.2)) ∧
    (∀ x ∈ EzFinset m, sublatticeColor x ≠ sublatticeColor (x.1, x.2.1, x.2.2 + 2)) ∧
    ((SFinset m).filter (fun x => sublatticeColor x = true)).card =
      ((SFinset m).filter (fun x => sublatticeColor x = false)).card ∧
    (∀ g : ℝ, ∃ (hH : (H_full m g).IsHermitian),
      chiralGradingS m * H_full m g * chiralGradingS m = -(H_full m g) ∧
      (Finset.univ.val.map hH.eigenvalues).map (fun x => -x) =
        Finset.univ.val.map hH.eigenvalues) := by
  refine ⟨fun x hx => sublatticeColor_shift_u x (sum_coords_even_of_mem_SFinset (Finset.mem_filter.mp hx).1),
    fun x hx => sublatticeColor_shift_v x (sum_coords_even_of_mem_SFinset (Finset.mem_filter.mp hx).1),
    fun x hx => sublatticeColor_shift_z x (sum_coords_even_of_mem_SFinset (Finset.mem_filter.mp hx).1),
    ?_, fun g => ?_⟩
  · refine Finset.card_nbij (fun x : Coord => (-x.1, x.2.1, x.2.2)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter] at hx ⊢
      exact ⟨mirrorU_mem_SFinset hx.1, by rw [mirrorU_flips_color hx.1, hx.2]; rfl⟩
    · intro x _ y _ hxy
      rcases x with ⟨u1, v1, z1⟩; rcases y with ⟨u2, v2, z2⟩
      simp only [Prod.mk.injEq] at hxy
      ext <;> dsimp <;> omega
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_filter] at hy
      refine ⟨(-y.1, y.2.1, y.2.2), ?_, by simp⟩
      simp only [Finset.mem_coe, Finset.mem_filter]
      exact ⟨mirrorU_mem_SFinset hy.1, by rw [mirrorU_flips_color hy.1, hy.2]; rfl⟩
  · have hanti : chiralGradingS m * H_full m g * chiralGradingS m = -(H_full m g) := by
      ext a b
      simp only [chiralGradingS, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply,
        H_full, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, H_z, H_u, H_v, of_apply, verticalAdj]
      have ha := sum_coords_even_of_mem_SFinset a.2
      have hmul : ∀ (P : Prop) [Decidable P],
          (P → sublatticeColor a.1 ≠ sublatticeColor b.1) →
          sublatticeSign a.1 * (if P then (1 : ℝ) else 0) * sublatticeSign b.1 =
            -(if P then (1 : ℝ) else 0) := by
        intro P _ hP
        by_cases hp : P
        · simp only [hp, ↓reduceIte, mul_one, sublatticeSign_mul_of_ne (hP hp)]
        · simp only [hp, ↓reduceIte]; ring
      have hz_ne : (a.1.1 = b.1.1 ∧ a.1.2.1 = b.1.2.1 ∧ (a.1.2.2 + 2 = b.1.2.2 ∨ b.1.2.2 + 2 = a.1.2.2)) →
          sublatticeColor a.1 ≠ sublatticeColor b.1 := fun h =>
        sublatticeColor_flip_abs_two ha (Or.inr (Or.inr ⟨h.1, h.2.1, by
          rcases h.2.2 with h' | h'
          · rw [show a.1.2.2 - b.1.2.2 = -2 by omega]; norm_num
          · rw [show a.1.2.2 - b.1.2.2 = 2 by omega]; norm_num⟩))
      have hu_ne : (|a.1.1 - b.1.1| = 2 ∧ a.1.2.1 = b.1.2.1 ∧ a.1.2.2 = b.1.2.2) →
          sublatticeColor a.1 ≠ sublatticeColor b.1 := fun h =>
        sublatticeColor_flip_abs_two ha (Or.inl h)
      have hv_ne : (a.1.1 = b.1.1 ∧ |a.1.2.1 - b.1.2.1| = 2 ∧ a.1.2.2 = b.1.2.2) →
          sublatticeColor a.1 ≠ sublatticeColor b.1 := fun h =>
        sublatticeColor_flip_abs_two ha (Or.inr (Or.inl h))
      have e1 := hmul _ hz_ne
      have e2 := hmul _ hu_ne
      have e3 := hmul _ hv_ne
      linear_combination e1 + g * e2 + g * e3
    refine ⟨H_full_isHermitian m g, hanti, ?_⟩
    have hΓ : chiralGradingS m * chiralGradingS m = 1 := by
      ext a b
      simp only [chiralGradingS, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
        Matrix.one_apply, sublatticeSign_mul_self]
    have hrefl : chiralGradingS m * H_full m g * chiralGradingS m =
        (0 : ℝ) • (1 : Matrix (SNode m) (SNode m) ℝ) - H_full m g := by
      rw [zero_smul, zero_sub]; exact hanti
    simpa using hermitian_spectrum_reflection (H_full_isHermitian m g) 0 hΓ hrefl

/-! ## Part 2: Top 3-Cell Hodge Laplacian `Δ₃ = 6 I - A_dualCube` & `λ ↔ 12 - λ` -/

/-- Every 3-cube `(u, v, z) ∈ CubesFinset m` has all 6 of its boundary 2-faces in `FFinset m`. -/
private lemma cube_six_faces_mem {m : ℕ} {c : Coord} (hc : c ∈ CubesFinset m) :
    (FaceDir.uv, c) ∈ FFinset m ∧
    (FaceDir.uv, (c.1, c.2.1, c.2.2 + 2)) ∈ FFinset m ∧
    (FaceDir.uz, c) ∈ FFinset m ∧
    (FaceDir.uz, (c.1, c.2.1 + 2, c.2.2)) ∈ FFinset m ∧
    (FaceDir.vz, c) ∈ FFinset m ∧
    (FaceDir.vz, (c.1 + 2, c.2.1, c.2.2)) ∈ FFinset m := by
  rcases c with ⟨u, v, z⟩
  simp only [CubesFinset, Finset.mem_filter, FuvFinset] at hc
  rcases hc with ⟨⟨h000, h100, h010, h110⟩, ⟨h001, h101, h011, h111⟩⟩
  have huv0 : (u, v, z) ∈ FuvFinset m := by
    simp only [FuvFinset, Finset.mem_filter]; exact ⟨h000, h100, h010, h110⟩
  have huv1 : (u, v, z + 2) ∈ FuvFinset m := by
    simp only [FuvFinset, Finset.mem_filter]; exact ⟨h001, h101, h011, h111⟩
  have huz0 : (u, v, z) ∈ FuzFinset m := by
    simp only [FuzFinset, Finset.mem_filter]; exact ⟨h000, h100, h001, h101⟩
  have huz1 : (u, v + 2, z) ∈ FuzFinset m := by
    simp only [FuzFinset, Finset.mem_filter]; exact ⟨h010, h110, h011, h111⟩
  have hvz0 : (u, v, z) ∈ FvzFinset m := by
    simp only [FvzFinset, Finset.mem_filter]; exact ⟨h000, h010, h001, h011⟩
  have hvz1 : (u + 2, v, z) ∈ FvzFinset m := by
    simp only [FvzFinset, Finset.mem_filter]; exact ⟨h100, h110, h101, h111⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [FFinset, Finset.mem_union, Finset.mem_image]
  · left; left; exact ⟨_, huv0, rfl⟩
  · left; left; exact ⟨_, huv1, rfl⟩
  · left; right; exact ⟨_, huz0, rfl⟩
  · left; right; exact ⟨_, huz1, rfl⟩
  · right; exact ⟨_, hvz0, rfl⟩
  · right; exact ⟨_, hvz1, rfl⟩

/-- Exact matrix identity `L3 m = 6 • 1 - A_dualCube m`. -/
lemma L3_eq_six_sub_A_dualCube (m : ℕ) :
    L3 m = (6 : ℝ) • (1 : Matrix (Cell3 m) (Cell3 m) ℝ) - A_dualCube m := by
  ext a b
  unfold L3
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, A_dualCube]
  -- Evaluate `∑ f : Cell2 m, d3Matrix m f a * d3Matrix m f b` by splitting over the 6 faces of `a`!
  have hfaces := cube_six_faces_mem a.2
  let f1 : Cell2 m := ⟨(FaceDir.uv, a.1), hfaces.1⟩
  let f2 : Cell2 m := ⟨(FaceDir.uv, (a.1.1, a.1.2.1, a.1.2.2 + 2)), hfaces.2.1⟩
  let f3 : Cell2 m := ⟨(FaceDir.uz, a.1), hfaces.2.2.1⟩
  let f4 : Cell2 m := ⟨(FaceDir.uz, (a.1.1, a.1.2.1 + 2, a.1.2.2)), hfaces.2.2.2.1⟩
  let f5 : Cell2 m := ⟨(FaceDir.vz, a.1), hfaces.2.2.2.2.1⟩
  let f6 : Cell2 m := ⟨(FaceDir.vz, (a.1.1 + 2, a.1.2.1, a.1.2.2)), hfaces.2.2.2.2.2⟩
  let S6 : Finset (Cell2 m) := {f1, f2, f3, f4, f5, f6}
  have hsupp : ∀ f : Cell2 m, f ∉ S6 → d3Matrix m f a * d3Matrix m f b = 0 := by
    intro f hf
    have hzero : d3Matrix m f a = 0 := by
      simp only [S6, Finset.mem_insert, Finset.mem_singleton, not_or] at hf
      rcases f with ⟨⟨dir, pos⟩, hfm⟩
      unfold d3Matrix; dsimp only
      cases dir
      · have h1 : pos ≠ (a.1.1, a.1.2.1, a.1.2.2 + 2) := fun heq => hf.2.1 (Subtype.ext (by simp [f2, heq]))
        have h2 : pos ≠ a.1 := fun heq => hf.1 (Subtype.ext (by simp [f1, heq]))
        simp [h1, h2]
      · have h1 : pos ≠ a.1 := fun heq => hf.2.2.1 (Subtype.ext (by simp [f3, heq]))
        have h2 : pos ≠ (a.1.1, a.1.2.1 + 2, a.1.2.2) := fun heq => hf.2.2.2.1 (Subtype.ext (by simp [f4, heq]))
        simp [h1, h2]
      · have h1 : pos ≠ (a.1.1 + 2, a.1.2.1, a.1.2.2) := fun heq => hf.2.2.2.2.2 (Subtype.ext (by simp [f6, heq]))
        have h2 : pos ≠ a.1 := fun heq => hf.2.2.2.2.1 (Subtype.ext (by simp [f5, heq]))
        simp [h1, h2]
    rw [hzero, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ S6) (fun f _ hf => hsupp f hf)]
  -- All 6 faces are distinct
  have hne12 : f1 ≠ f2 := fun h => by have := congrArg (fun x => x.1.2.2.2) h; dsimp [f1, f2] at this; omega
  have hne13 : f1 ≠ f3 := fun h => by have := congrArg (fun x => x.1.1) h; simp [f1, f3] at this
  have hne14 : f1 ≠ f4 := fun h => by have := congrArg (fun x => x.1.1) h; simp [f1, f4] at this
  have hne15 : f1 ≠ f5 := fun h => by have := congrArg (fun x => x.1.1) h; simp [f1, f5] at this
  have hne16 : f1 ≠ f6 := fun h => by have := congrArg (fun x => x.1.1) h; simp [f1, f6] at this
  have hne23 : f2 ≠ f3 := fun h => by have := congrArg (fun x => x.1.1) h; simp [f2, f3] at this
  have hne24 : f2 ≠ f4 := fun h => by have := congrArg (fun x => x.1.1) h; simp [f2, f4] at this
  have hne25 : f2 ≠ f5 := fun h => by have := congrArg (fun x => x.1.1) h; simp [f2, f5] at this
  have hne26 : f2 ≠ f6 := fun h => by have := congrArg (fun x => x.1.1) h; simp [f2, f6] at this
  have hne34 : f3 ≠ f4 := fun h => by have := congrArg (fun x => x.1.2.2.1) h; dsimp [f3, f4] at this; omega
  have hne35 : f3 ≠ f5 := fun h => by have := congrArg (fun x => x.1.1) h; simp [f3, f5] at this
  have hne36 : f3 ≠ f6 := fun h => by have := congrArg (fun x => x.1.1) h; simp [f3, f6] at this
  have hne45 : f4 ≠ f5 := fun h => by have := congrArg (fun x => x.1.1) h; simp [f4, f5] at this
  have hne46 : f4 ≠ f6 := fun h => by have := congrArg (fun x => x.1.1) h; simp [f4, f6] at this
  have hne56 : f5 ≠ f6 := fun h => by have := congrArg (fun x => x.1.2.1) h; dsimp [f5, f6] at this; omega
  simp only [S6, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    hne12, hne13, hne14, hne15, hne16, hne23, hne24, hne25, hne26, hne34, hne35, hne36,
    hne45, hne46, hne56, or_self, not_false_eq_true]
  -- Evaluate the 6 summands by comparing coordinates of `a` and `b`
  rcases a with ⟨⟨ua, va, za⟩, ha⟩
  rcases b with ⟨⟨ub, vb, zb⟩, hb⟩
  dsimp only [f1, f2, f3, f4, f5, f6, d3Matrix, dualCubeAdj, Subtype.mk.injEq, Prod.mk.injEq]
  have hn1 : ¬ ((ua, va, za) = (ua, va, za + 2)) := by intro h; simp at h
  have hn2 : ¬ ((ua, va, za + 2) = (ua, va, za)) := by intro h; simp at h
  have hn3 : ¬ ((ua, va, za) = (ua, va + 2, za)) := by intro h; simp at h
  have hn4 : ¬ ((ua, va + 2, za) = (ua, va, za)) := by intro h; simp at h
  have hn5 : ¬ ((ua, va, za) = (ua + 2, va, za)) := by intro h; simp at h
  have hn6 : ¬ ((ua + 2, va, za) = (ua, va, za)) := by intro h; simp at h
  simp only [hn1, hn2, hn3, hn4, hn5, hn6, ↓reduceIte, Subtype.mk.injEq, Prod.mk.injEq]
  by_cases heq : ua = ub ∧ va = vb ∧ za = zb
  · rcases heq with ⟨rfl, rfl, rfl⟩
    simp only [and_self, ↓reduceIte, sub_self, abs_zero]
    norm_num
  · have hneq : ¬ (ua = ub ∧ va = vb ∧ za = zb) := heq
    simp only [hneq, ↓reduceIte, mul_zero, zero_sub]
    -- Split by each of the 6 mutually exclusive neighbor cases!
    by_cases hzm : ua = ub ∧ va = vb ∧ za = zb + 2
    · rcases hzm with ⟨rfl, rfl, rfl⟩
      have h1 : |zb + 2 - zb| = 2 := by norm_num
      have h2 : ¬ (zb + 2 = zb) := by omega
      have h3 : ¬ (zb + 2 + 2 = zb + 2) := by omega
      have h4 : ¬ (zb + 2 + 2 = zb) := by omega
      have h5 : ¬ (zb = zb + 2) := by omega
      simp [h1, h2, h3, h4, h5]
    · by_cases hzp : ua = ub ∧ va = vb ∧ za + 2 = zb
      · rcases hzp with ⟨rfl, rfl, rfl⟩
        have h1 : |za - (za + 2)| = 2 := by norm_num
        have h2 : ¬ (za = za + 2 + 2) := by omega
        have h3 : ¬ (za = za + 2) := by omega
        have h4 : ¬ (za + 2 = za + 2 + 2) := by omega
        simp [h1, h2, h3, h4]
      · by_cases hvm : ua = ub ∧ va = vb + 2 ∧ za = zb
        · rcases hvm with ⟨rfl, rfl, rfl⟩
          have h1 : |vb + 2 - vb| = 2 := by norm_num
          have h2 : ¬ (vb + 2 = vb) := by omega
          have h3 : ¬ (vb + 2 + 2 = vb) := by omega
          simp [h1, h2, h3]
        · by_cases hvp : ua = ub ∧ va + 2 = vb ∧ za = zb
          · rcases hvp with ⟨rfl, rfl, rfl⟩
            have h1 : |va - (va + 2)| = 2 := by norm_num
            have h2 : ¬ (va = va + 2) := by omega
            have h3 : ¬ (va = va + 2 + 2) := by omega
            have h4 : ¬ (va + 2 = va + 2 + 2) := by omega
            simp [h1, h2, h3, h4]
          · by_cases hum : ua = ub + 2 ∧ va = vb ∧ za = zb
            · rcases hum with ⟨rfl, rfl, rfl⟩
              have h1 : |ub + 2 - ub| = 2 := by norm_num
              have h2 : ¬ (ub + 2 = ub) := by omega
              have h3 : ¬ (ub + 2 + 2 = ub) := by omega
              simp [h1, h2, h3]
            · by_cases hup : ua + 2 = ub ∧ va = vb ∧ za = zb
              · rcases hup with ⟨rfl, rfl, rfl⟩
                have h1 : |ua - (ua + 2)| = 2 := by norm_num
                have h2 : ¬ (ua = ua + 2) := by omega
                have h3 : ¬ (ua = ua + 2 + 2) := by omega
                have h4 : ¬ (ua + 2 = ua + 2 + 2) := by omega
                simp [h1, h2, h3, h4]
              · -- None of the 6 neighbors: both sides are 0!
                have hno_adj : ¬ ((|ua - ub| = 2 ∧ va = vb ∧ za = zb) ∨
                    (ua = ub ∧ |va - vb| = 2 ∧ za = zb) ∨
                    (ua = ub ∧ va = vb ∧ |za - zb| = 2)) := by
                  rintro (⟨h1, rfl, rfl⟩ | ⟨rfl, h1, rfl⟩ | ⟨rfl, rfl, h1⟩)
                  · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 2) |>.mp h1 with h | h
                    · exact hum ⟨by omega, rfl, rfl⟩
                    · exact hup ⟨by omega, rfl, rfl⟩
                  · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 2) |>.mp h1 with h | h
                    · exact hvm ⟨rfl, by omega, rfl⟩
                    · exact hvp ⟨rfl, by omega, rfl⟩
                  · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 2) |>.mp h1 with h | h
                    · exact hzm ⟨rfl, rfl, by omega⟩
                    · exact hzp ⟨rfl, rfl, by omega⟩
                have hn_a : ¬ (ua = ub ∧ va = vb ∧ za + 2 = zb + 2) := fun h => heq ⟨h.1, h.2.1, by omega⟩
                have hn_b : ¬ (ua = ub ∧ va + 2 = vb + 2 ∧ za = zb) := fun h => heq ⟨h.1, by omega, h.2.2⟩
                have hn_c : ¬ (ua + 2 = ub + 2 ∧ va = vb ∧ za = zb) := fun h => heq ⟨by omega, h.2.1, h.2.2⟩
                simp only [hno_adj, hzm, hzp, hvm, hvp, hum, hup, heq, hn_a, hn_b, hn_c, ↓reduceIte]
                norm_num

lemma L3_isHermitian (m : ℕ) : (L3 m).IsHermitian := by
  simp [L3, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

theorem theorem8_hodge_L3_spectral_symmetry_proof (m : ℕ) (_hm : 1 ≤ m) :
    L3 m = (6 : ℝ) • (1 : Matrix (Cell3 m) (Cell3 m) ℝ) - A_dualCube m ∧
    (∀ a b : Cell3 m, dualCubeAdj m a b → sublatticeColor a.1 ≠ sublatticeColor b.1) ∧
    ∃ (hL : (L3 m).IsHermitian),
      chiralGradingC m * L3 m * chiralGradingC m =
        (12 : ℝ) • (1 : Matrix (Cell3 m) (Cell3 m) ℝ) - L3 m ∧
      (Finset.univ.val.map hL.eigenvalues).map (fun x => 12 - x) =
        Finset.univ.val.map hL.eigenvalues := by
  have hL3 := L3_eq_six_sub_A_dualCube m
  have hbip : ∀ a b : Cell3 m, dualCubeAdj m a b → sublatticeColor a.1 ≠ sublatticeColor b.1 := by
    intro a b hadj
    have haS : a.1 ∈ SFinset m := by
      have h1 := (Finset.mem_filter.mp a.2).1
      exact (Finset.mem_filter.mp h1).1
    exact sublatticeColor_flip_abs_two (sum_coords_even_of_mem_SFinset haS) hadj
  have hΓ : chiralGradingC m * chiralGradingC m = 1 := by
    ext a b
    simp only [chiralGradingC, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply, sublatticeSign_mul_self]
  have hrefl : chiralGradingC m * L3 m * chiralGradingC m =
      (12 : ℝ) • (1 : Matrix (Cell3 m) (Cell3 m) ℝ) - L3 m := by
    rw [hL3]
    ext a b
    simp only [chiralGradingC, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, A_dualCube]
    by_cases hab : a = b
    · subst hab
      have hnot : ¬ dualCubeAdj m a a := by
        unfold dualCubeAdj; simp
      rw [if_pos rfl, if_neg hnot]
      have hs := sublatticeSign_mul_self a.1
      nlinarith
    · rw [if_neg hab]
      by_cases hadj : dualCubeAdj m a b
      · rw [if_pos hadj]
        have hs := sublatticeSign_mul_of_ne (hbip a b hadj)
        linarith
      · rw [if_neg hadj]; ring
  exact ⟨hL3, hbip, L3_isHermitian m, hrefl,
    hermitian_spectrum_reflection (L3_isHermitian m) 12 hΓ hrefl⟩

end StellatedTower
