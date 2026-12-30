import StellatedTower.QuantumEquiv

/-!
# StellatedTower.RenormDuality

Theorem 2:
1. Horizontal renormalization duality `D_uv : F_uv(m+1) ≃ S_{2m}` with exact
   quantum-number swap `n ↔ m_l`, parity inversion `p' = !p`, and block flip
   `l' = m - l`.
2. Volumetric duality `D_3D : Cubes(m+1) ≃ E_z(m)`.
-/

namespace StellatedTower

/-- Inverse map of `D_uv` (and `D_3D`): `(U', V', Z') ↦ (V' - 1, -U' - 1, Z')`. -/
def D_uv_inv (y : Coord) : Coord := (y.2.1 - 1, -y.1 - 1, y.2.2)

theorem D_uv_left_inv (x : Coord) : D_uv_inv (D_uv x) = x := by
  rcases x with ⟨U, V, Z⟩
  simp only [D_uv, D_uv_inv, Prod.mk.injEq, and_true]
  exact ⟨by omega, by omega⟩

theorem D_uv_right_inv (y : Coord) : D_uv (D_uv_inv y) = y := by
  rcases y with ⟨U, V, Z⟩
  simp only [D_uv, D_uv_inv, Prod.mk.injEq, and_true]
  exact ⟨by omega, by omega⟩

theorem D_uv_mem_SFinset {m : ℕ} {x : Coord} (hx : x ∈ FuvFinset (m + 1)) :
    D_uv x ∈ SFinset m := by
  rcases x with ⟨U, V, Z⟩
  simp only [FuvFinset, Finset.mem_filter] at hx
  rcases hx with ⟨h0, h1, h2, h3⟩
  rw [mem_SFinset_prop] at h0 h1 h2 h3
  unfold D_uv
  rw [mem_SFinset_prop]
  simp only [zabs] at h0 h1 h2 h3 ⊢
  split_ifs at h0 h1 h2 h3 ⊢ <;> omega

theorem D_uv_inv_mem_FuvFinset {m : ℕ} {y : Coord} (hy : y ∈ SFinset m) :
    D_uv_inv y ∈ FuvFinset (m + 1) := by
  rcases y with ⟨U, V, Z⟩
  rw [mem_SFinset_prop] at hy
  simp only [FuvFinset, Finset.mem_filter, D_uv_inv, mem_SFinset_prop, zabs]
  simp only [zabs] at hy
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs at hy ⊢ <;> omega

/-- Constructive equivalence `F_uv(m+1) ≃ S_{2m}` induced by `D_uv`. -/
def renormEquivUV (m : ℕ) :
    { x : Coord // x ∈ FuvFinset (m + 1) } ≃ SNode m where
  toFun x := ⟨D_uv x.1, D_uv_mem_SFinset x.2⟩
  invFun y := ⟨D_uv_inv y.1, D_uv_inv_mem_FuvFinset y.2⟩
  left_inv x := Subtype.ext (D_uv_left_inv x.1)
  right_inv y := Subtype.ext (D_uv_right_inv y.1)

/-- Cardinality consequence: `|F_uv(m+1)| = |S_{2m}|`. -/
theorem card_FuvFinset_succ (m : ℕ) : (FuvFinset (m + 1)).card = (SFinset m).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (renormEquivUV m)

/-- Exact quantum-number swap law under `D_uv`. -/
theorem D_uv_quantum_swap {m : ℕ} (q : QuantumState (m + 1)) (q' : QuantumState m)
    (_hFuv : quantumToCoord (m + 1) q ∈ FuvFinset (m + 1))
    (heq : D_uv (quantumToCoord (m + 1) q) = quantumToCoord m q') :
    q'.p = !q.p ∧ q'.l = m - q.l ∧
    2 * (q'.n : ℤ) - 2 * (m : ℤ) - 1 = 2 * q.ml + paritySign q.p ∧
    2 * q'.ml = -(2 * (q.n : ℤ) - 2 * (m : ℤ) - 3) - paritySign q.p := by
  rcases q with ⟨p, l, n, ml, hl, hn_lo, hn_hi, hml⟩
  rcases q' with ⟨p', l', n', ml', hl', hn_lo', hn_hi', hml'⟩
  simp only [D_uv, quantumToCoord, Prod.mk.injEq] at heq
  rcases heq with ⟨hU, hV, hZ⟩
  cases p <;> cases p'
  · simp only [paritySign_false, neg_one_mul, mul_neg, mul_one, Nat.cast_add, Nat.cast_one] at hU hV hZ
    omega
  · simp only [paritySign_false, paritySign_true, neg_one_mul, one_mul, mul_neg, mul_one,
      Nat.cast_add, Nat.cast_one, Bool.not_false, true_and] at hU hV hZ ⊢
    exact ⟨by omega, by omega, by omega⟩
  · simp only [paritySign_false, paritySign_true, neg_one_mul, one_mul, mul_neg, mul_one,
      Nat.cast_add, Nat.cast_one, Bool.not_true, true_and] at hU hV hZ ⊢
    exact ⟨by omega, by omega, by omega⟩
  · simp only [paritySign_true, one_mul, mul_one, Nat.cast_add, Nat.cast_one] at hU hV hZ
    omega

theorem theorem2_renorm_duality_uv_proof (m : ℕ) :
    (∀ x ∈ FuvFinset (m + 1), D_uv x ∈ SFinset m) ∧
    (∀ y ∈ SFinset m, ∃! x, x ∈ FuvFinset (m + 1) ∧ D_uv x = y) ∧
    (∀ q : QuantumState (m + 1), ∀ q' : QuantumState m,
      quantumToCoord (m + 1) q ∈ FuvFinset (m + 1) →
      D_uv (quantumToCoord (m + 1) q) = quantumToCoord m q' →
      q'.p = !q.p ∧ q'.l = m - q.l ∧
      2 * (q'.n : ℤ) - 2 * (m : ℤ) - 1 = 2 * q.ml + paritySign q.p ∧
      2 * q'.ml = -(2 * (q.n : ℤ) - 2 * (m : ℤ) - 3) - paritySign q.p) := by
  refine ⟨fun x hx => D_uv_mem_SFinset hx, ?_, fun q q' hF heq => D_uv_quantum_swap q q' hF heq⟩
  intro y hy
  refine ⟨D_uv_inv y, ⟨D_uv_inv_mem_FuvFinset hy, D_uv_right_inv y⟩, ?_⟩
  rintro x ⟨_, rfl⟩
  exact (D_uv_left_inv x).symm

/-- Volumetric duality `D_3D : Cubes(m+1) → E_z(m)`. -/
theorem D_3D_mem_EzFinset {m : ℕ} {x : Coord} (hx : x ∈ CubesFinset (m + 1)) :
    D_3D x ∈ EzFinset m := by
  rcases x with ⟨U, V, Z⟩
  simp only [CubesFinset, Finset.mem_filter] at hx
  rcases hx with ⟨h0, h1⟩
  have hm0 := D_uv_mem_SFinset h0
  have hm1 := D_uv_mem_SFinset h1
  simp only [D_3D, EzFinset, Finset.mem_filter]
  exact ⟨hm0, by simpa [D_uv] using hm1⟩

theorem D_uv_inv_mem_CubesFinset {m : ℕ} {y : Coord} (hy : y ∈ EzFinset m) :
    D_uv_inv y ∈ CubesFinset (m + 1) := by
  rcases y with ⟨U, V, Z⟩
  simp only [EzFinset, Finset.mem_filter] at hy
  rcases hy with ⟨h0, h1⟩
  have hm0 := D_uv_inv_mem_FuvFinset h0
  have hm1 := D_uv_inv_mem_FuvFinset h1
  simp only [CubesFinset, Finset.mem_filter]
  exact ⟨hm0, by simpa [D_uv_inv] using hm1⟩

/-- Constructive equivalence `Cubes(m+1) ≃ E_z(m)`. -/
def renormEquiv3D (m : ℕ) :
    { x : Coord // x ∈ CubesFinset (m + 1) } ≃ { y : Coord // y ∈ EzFinset m } where
  toFun x := ⟨D_3D x.1, D_3D_mem_EzFinset x.2⟩
  invFun y := ⟨D_uv_inv y.1, D_uv_inv_mem_CubesFinset y.2⟩
  left_inv x := Subtype.ext (D_uv_left_inv x.1)
  right_inv y := Subtype.ext (D_uv_right_inv y.1)

/-- Cardinality consequence: `|Cubes(m+1)| = |E_z(m)|`. -/
theorem card_CubesFinset_succ (m : ℕ) : (CubesFinset (m + 1)).card = (EzFinset m).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (renormEquiv3D m)

theorem theorem2_volumetric_duality_3D_proof (m : ℕ) :
    (∀ x ∈ CubesFinset (m + 1), D_3D x ∈ EzFinset m) ∧
    (∀ y ∈ EzFinset m, ∃! x, x ∈ CubesFinset (m + 1) ∧ D_3D x = y) := by
  refine ⟨fun x hx => D_3D_mem_EzFinset hx, ?_⟩
  intro y hy
  refine ⟨D_uv_inv y, ⟨D_uv_inv_mem_CubesFinset hy, D_uv_right_inv y⟩, ?_⟩
  rintro x ⟨_, rfl⟩
  exact (D_uv_left_inv x).symm

end StellatedTower
