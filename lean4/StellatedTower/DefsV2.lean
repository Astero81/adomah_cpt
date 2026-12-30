import StellatedTower.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
# StellatedTower.DefsV2 — Theorem-free definitions for v2.0 (Theorems 5–8)

This module extends `StellatedTower.Defs` (kept frozen for v1.0.0) with purely
constructive definitions for the v2.0 theorems:
  1. Higher-dimensional odd bipartite cubical tower `SFinsetHD q m` (d = 2q + 1),
     zones `CoreHD / FaceHD / RayHD`, vertical degree `vertDegHD`, and
     2q-plaquettes `FuvHD q m` + renormalization map `D_uvHD` (Theorem 5a–5c).
  2. Continuous regular d-simplex central-intersection volume fraction
     `simplexCoreVolFrac d : ℚ` (Theorem 5d).
  3. Horizontal Ray subgraph `rayHorizAdj`, Hermitian first-order perturbation
     operator `H_ray m`, canonical rectangular-grid union `RayGridIndex m`,
     and exact spectrum `rayGridSpectrum m` (Theorem 6).
  4. Vertical boundary sub-operators `d3_uv`, `d1_z` and vertical Hodge/dipole
     Laplacians `L3_uv`, `L1_z` (Theorem 7).
  5. Full 3D sublattice 2-coloring `sublatticeColor`, full 3D Hamiltonian
     `H_full m g = H_z m + g • (H_u m + H_v m)`, chiral grading `Γ_S`,
     top 3-cell Hodge Laplacian `L3 m`, and dual cube adjacency `A_dualCube m`
     (Theorem 8).
-/

namespace StellatedTower

open scoped BigOperators Matrix

/-! ## 1. Odd-Dimensional Bipartite Cubical Tower (d = 2q + 1) -/

/-- Ambient coordinate interval `[-B, B]` where `B = 2m - 1`. -/
def intBoxHD (m : ℕ) : Finset ℤ :=
  Finset.Icc (-(2 * (m : ℤ) - 1)) (2 * (m : ℤ) - 1)

/-- Pointwise linear-inequality membership in the `(2q + 1)`-dimensional
bipartite lattice `S_{2m}^{(2q+1)}`. At `q = 1` this agrees with `inS m`. -/
def inSHD (q m : ℕ) (x : (Fin q → ℤ) × (Fin q → ℤ) × ℤ) : Prop :=
  let B : ℤ := 2 * (m : ℤ) - 1
  let U := x.1
  let V := x.2.1
  let Z := x.2.2
  (∀ i, U i % 2 ≠ 0) ∧ (∀ j, V j % 2 = 0) ∧ Z % 2 ≠ 0 ∧ |Z| ≤ B ∧
  if (B - Z) % 4 = 0 then
    (∀ i, 2 * |U i| ≤ B + Z) ∧ (∀ j, 2 * |V j| ≤ B - Z)
  else
    (∀ i, 2 * |U i| ≤ B - Z) ∧ (∀ j, 2 * |V j| ≤ B + Z)

instance instDecidableInSHD (q m : ℕ) (x : (Fin q → ℤ) × (Fin q → ℤ) × ℤ) :
    Decidable (inSHD q m x) := by
  unfold inSHD
  infer_instance

/-- Ambient finite box `[-B, B]^q × [-B, B]^q × [-B, B]`. -/
def boxSHD (q m : ℕ) : Finset ((Fin q → ℤ) × (Fin q → ℤ) × ℤ) :=
  (Fintype.piFinset (fun (_ : Fin q) => intBoxHD m)) ×ˢ
  ((Fintype.piFinset (fun (_ : Fin q) => intBoxHD m)) ×ˢ intBoxHD m)

/-- Constructive `Finset` of all vertices in `S_{2m}^{(2q+1)}`. -/
def SFinsetHD (q m : ℕ) : Finset ((Fin q → ℤ) × (Fin q → ℤ) × ℤ) :=
  (boxSHD q m).filter (inSHD q m)

/-- Purely geometric Core predicate in dimension `d = 2q + 1`. -/
def inCoreHD (q m : ℕ) (x : (Fin q → ℤ) × (Fin q → ℤ) × ℤ) : Prop :=
  let B : ℤ := 2 * (m : ℤ) - 1
  (∀ i, 2 * |x.1 i| + |x.2.2| ≤ B) ∧ (∀ j, 2 * |x.2.1 j| + |x.2.2| ≤ B)

instance instDecidableInCoreHD (q m : ℕ) (x : (Fin q → ℤ) × (Fin q → ℤ) × ℤ) :
    Decidable (inCoreHD q m x) := by
  unfold inCoreHD; infer_instance

/-- Purely geometric Ray predicate in dimension `d = 2q + 1`. -/
def inRayHD (q m : ℕ) (x : (Fin q → ℤ) × (Fin q → ℤ) × ℤ) : Prop :=
  let B : ℤ := 2 * (m : ℤ) - 1
  (∃ i, 2 * |x.1 i| + |x.2.2| ≥ B + 4) ∨ (∃ j, 2 * |x.2.1 j| + |x.2.2| ≥ B + 4)

instance instDecidableInRayHD (q m : ℕ) (x : (Fin q → ℤ) × (Fin q → ℤ) × ℤ) :
    Decidable (inRayHD q m x) := by
  unfold inRayHD; infer_instance

/-- Purely geometric Face predicate in dimension `d = 2q + 1`. -/
def inFaceHD (q m : ℕ) (x : (Fin q → ℤ) × (Fin q → ℤ) × ℤ) : Prop :=
  ¬ inCoreHD q m x ∧ ¬ inRayHD q m x

instance instDecidableInFaceHD (q m : ℕ) (x : (Fin q → ℤ) × (Fin q → ℤ) × ℤ) :
    Decidable (inFaceHD q m x) := by
  unfold inFaceHD; infer_instance

def CoreFinsetHD (q m : ℕ) : Finset ((Fin q → ℤ) × (Fin q → ℤ) × ℤ) :=
  (SFinsetHD q m).filter (inCoreHD q m)

def FaceFinsetHD (q m : ℕ) : Finset ((Fin q → ℤ) × (Fin q → ℤ) × ℤ) :=
  (SFinsetHD q m).filter (inFaceHD q m)

def RayFinsetHD (q m : ℕ) : Finset ((Fin q → ℤ) × (Fin q → ℤ) × ℤ) :=
  (SFinsetHD q m).filter (inRayHD q m)

/-- Vertical dipole degree `N_MA(x) ∈ {0, 1, 2}` in dimension `d = 2q + 1`. -/
def vertDegHD (q m : ℕ) (x : (Fin q → ℤ) × (Fin q → ℤ) × ℤ) : ℕ :=
  (if (x.1, x.2.1, x.2.2 + 2) ∈ SFinsetHD q m then 1 else 0) +
  (if (x.1, x.2.1, x.2.2 - 2) ∈ SFinsetHD q m then 1 else 0)

/-- Constructive `Finset` of horizontal `2q`-dimensional hyper-plaquettes in
`S_{2m}^{(2q+1)}`: all `2^{2q}` shifted corners lie in `SFinsetHD q m`. -/
def FuvFinsetHD (q m : ℕ) : Finset ((Fin q → ℤ) × (Fin q → ℤ) × ℤ) :=
  (SFinsetHD q m).filter fun x =>
    ∀ (εU εV : Fin q → Bool),
      (fun i => x.1 i + if εU i then 2 else 0,
       fun j => x.2.1 j + if εV j then 2 else 0,
       x.2.2) ∈ SFinsetHD q m

/-- Higher-dimensional affine renormalization map `D_uvHD` rotating each
conjugate pair `(U_i, V_i)` by 90 degrees and centering the `2q`-plaquette. -/
def D_uvHD (q : ℕ) (x : (Fin q → ℤ) × (Fin q → ℤ) × ℤ) :
    (Fin q → ℤ) × (Fin q → ℤ) × ℤ :=
  (fun i => -(x.2.1 i + 1), fun j => x.1 j + 1, x.2.2)

/-- Exact volume fraction `Vol(T_+ ∩ (-T_+)) / Vol(T_+)` for two centrally
inverted regular `d`-simplices in `ℝ^d`, via inclusion-exclusion in barycentric
coordinates `{w ∈ Δ_d : ∀ i, w_i ≤ 2 / (d + 1)}`. -/
def simplexCoreVolFrac (d : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (d + 2),
    ((-1 : ℚ) ^ k) * (Nat.choose (d + 1) k : ℚ) *
      (max (0 : ℚ) (1 - (2 * (k : ℚ)) / ((d : ℚ) + 1))) ^ d

/-! ## 2. Horizontal Ray Subgraph & First-Order Perturbation Operator `H_ray` -/

/-- Vertex subtype of the Ray zone `Ray_m ⊂ S_{2m}`. -/
abbrev RayNode (m : ℕ) := { x : ℤ × ℤ × ℤ // x ∈ RayFinset m }

/-- Horizontal adjacency on `Ray_m` inherited from `E_u(m) ∪ E_v(m)`. -/
def rayHorizAdj (m : ℕ) (a b : RayNode m) : Prop :=
  a.1.2.2 = b.1.2.2 ∧
  ((|a.1.1 - b.1.1| = 2 ∧ a.1.2.1 = b.1.2.1) ∨
   (a.1.1 = b.1.1 ∧ |a.1.2.1 - b.1.2.1| = 2))

instance instDecidableRayHorizAdj (m : ℕ) (a b : RayNode m) :
    Decidable (rayHorizAdj m a b) := by
  unfold rayHorizAdj; infer_instance

/-- First-order degenerate perturbation Hamiltonian `H_ray m = P_Ray (H_u + H_v) P_Ray`. -/
noncomputable def H_ray (m : ℕ) : Matrix (RayNode m) (RayNode m) ℝ :=
  fun a b => if rayHorizAdj m a b then (1 : ℝ) else 0

/-- Canonical vertex index type of `4 ⊔_{a=1}^{m-1} (P_a □ P_{m-a})`.
Here `p_pos : Bool` selects matter/antimatter, `s_pos : Bool` selects the sign
of the overflowing coordinate, `a : Fin (m - 1)` represents side length `a.1 + 1`,
and `(i, j) : Fin (a.1 + 1) × Fin (m - 1 - a.1)` indexes the rectangular grid. -/
abbrev RayGridIndex (m : ℕ) :=
  Bool × Bool × Σ (a : Fin (m - 1)), Fin (a.1 + 1) × Fin (m - 1 - a.1)

/-- Exact Cartesian-product grid adjacency on `4 ⊔_{a=1}^{m-1} (P_a □ P_{m-a})`. -/
def rayGridAdj (m : ℕ) (x y : RayGridIndex m) : Prop :=
  x.1 = y.1 ∧ x.2.1 = y.2.1 ∧
  ∃ (h : x.2.2.1 = y.2.2.1),
    let p := x.2.2.2
    let q := h ▸ y.2.2.2
    ((p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1) ∧ p.2.1 = q.2.1) ∨
    (p.1.1 = q.1.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1))

/-- Exact eigenvalue multiset of a single rectangular grid `P_a □ P_b`:
`{ 2 cos(π i / (a+1)) + 2 cos(π j / (b+1)) | 1 ≤ i ≤ a, 1 ≤ j ≤ b }`. -/
noncomputable def rectGridSpectrum (a b : ℕ) : Multiset ℝ :=
  ((Finset.Icc 1 a) ×ˢ (Finset.Icc 1 b)).val.map fun p =>
    2 * Real.cos (Real.pi * (p.1 : ℝ) / ((a : ℝ) + 1)) +
    2 * Real.cos (Real.pi * (p.2 : ℝ) / ((b : ℝ) + 1))

/-- Theoretical complete eigenvalue multiset of `H_ray m`:
four copies of `rectGridSpectrum a (m - a)` summed over `a = 1 .. m - 1`. -/
noncomputable def rayGridSpectrum (m : ℕ) : Multiset ℝ :=
  (Finset.Icc 1 (m - 1)).val.bind fun a => 4 • rectGridSpectrum a (m - a)

/-! ## 3. Operator-Level Renormalization Duality (Vertical Boundary Sub-Operators) -/

abbrev FuvNode (m : ℕ) := { x : ℤ × ℤ × ℤ // x ∈ FuvFinset m }
abbrev EzNode (m : ℕ) := { x : ℤ × ℤ × ℤ // x ∈ EzFinset m }

/-- Vertical component of `∂₃ : C₃(K_m; R) → (FuvFinset m → R)`, retaining only
top/bottom horizontal plaquettes `FaceDir.uv`. -/
def d3_uv (m : ℕ) (R : Type*) [CommRing R] :
    Chain3 m R →ₗ[R] (FuvNode m → R) where
  toFun c f :=
    d3 m R c ⟨(FaceDir.uv, f.1), by
      simp only [FFinset, Finset.mem_union, Finset.mem_image]
      left; left; exact ⟨f.1, f.2, rfl⟩⟩
  map_add' c₁ c₂ := by ext f; simp [map_add]
  map_smul' r c := by ext f; simp [map_smul]

/-- Vertical component of `∂₁ : (EzFinset m → R) → C₀(K_m; R)`, restricting
`d1` to vertical matter-antimatter dipole edges `EdgeDir.z`. -/
def d1_z (m : ℕ) (R : Type*) [CommRing R] :
    (EzNode m → R) →ₗ[R] Chain0 m R where
  toFun e v :=
    (if h : (v.1.1, v.1.2.1, v.1.2.2 - 2) ∈ EzFinset m then e ⟨(v.1.1, v.1.2.1, v.1.2.2 - 2), h⟩ else 0) -
    (if h : v.1 ∈ EzFinset m then e ⟨v.1, h⟩ else 0)
  map_add' e₁ e₂ := by
    ext v; simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' r e := by
    ext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- Real incidence matrix of `∂₃|_{C → F_{uv}}` (`FuvNode m × Cell3 m`). -/
noncomputable def d3_uvMatrix (m : ℕ) : Matrix (FuvNode m) (Cell3 m) ℝ :=
  fun f c =>
    (if f.1 = (c.1.1, c.1.2.1, c.1.2.2 + 2) then (1 : ℝ) else 0) -
    (if f.1 = c.1 then (1 : ℝ) else 0)

/-- Real incidence matrix of `∂₁|_{E_z → V}` (`SNode m × EzNode m`). -/
noncomputable def d1_zMatrix (m : ℕ) : Matrix (SNode m) (EzNode m) ℝ :=
  fun v e =>
    (if v.1 = (e.1.1, e.1.2.1, e.1.2.2 + 2) then (1 : ℝ) else 0) -
    (if v.1 = e.1 then (1 : ℝ) else 0)

/-- Vertical 3-cell Hodge operator `L_{3,uv}(m) = ∂_{3,uv} ∂_{3,uv}^T` on `F_{uv}(m)`. -/
noncomputable def L3_uv (m : ℕ) : Matrix (FuvNode m) (FuvNode m) ℝ :=
  d3_uvMatrix m * (d3_uvMatrix m)ᵀ

/-- Vertical dipole Laplacian `L_{1,z}(m) = ∂_{1,z} ∂_{1,z}^T` on `S_{2m}`. -/
noncomputable def L1_z (m : ℕ) : Matrix (SNode m) (SNode m) ℝ :=
  d1_zMatrix m * (d1_zMatrix m)ᵀ

/-! ## 4. Full 3D Bipartite Hamiltonian `H(g)` & 3-Cell Hodge Laplacian `Δ₃` -/

/-- Canonical sublattice 2-coloring on the integer lattice:
`((U + V + Z) / 2) % 2 == 0`. Every axis-aligned step `±2` flips this color. -/
def sublatticeColor (x : ℤ × ℤ × ℤ) : Bool :=
  decide (((x.1 + x.2.1 + x.2.2) / 2) % 2 = 0)

/-- Chiral sign `±1` associated to `sublatticeColor`. -/
def sublatticeSign (x : ℤ × ℤ × ℤ) : ℝ :=
  if sublatticeColor x then 1 else -1

/-- Intra-layer `U`-direction adjacency matrix `H_u(m)`. -/
noncomputable def H_u (m : ℕ) : Matrix (SNode m) (SNode m) ℝ :=
  fun a b => if |a.1.1 - b.1.1| = 2 ∧ a.1.2.1 = b.1.2.1 ∧ a.1.2.2 = b.1.2.2 then 1 else 0

/-- Intra-layer `V`-direction adjacency matrix `H_v(m)`. -/
noncomputable def H_v (m : ℕ) : Matrix (SNode m) (SNode m) ℝ :=
  fun a b => if a.1.1 = b.1.1 ∧ |a.1.2.1 - b.1.2.1| = 2 ∧ a.1.2.2 = b.1.2.2 then 1 else 0

/-- Full 3D tight-binding Hamiltonian `H(g) = H_z + g (H_u + H_v)`. -/
noncomputable def H_full (m : ℕ) (g : ℝ) : Matrix (SNode m) (SNode m) ℝ :=
  H_z m + g • (H_u m + H_v m)

/-- Diagonal chiral grading matrix `Γ_S(m) = diag(sublatticeSign x)` on `S_{2m}`. -/
noncomputable def chiralGradingS (m : ℕ) : Matrix (SNode m) (SNode m) ℝ :=
  Matrix.diagonal (fun v => sublatticeSign v.1)

/-- Full 3-cell boundary incidence matrix `∂₃` (`Cell2 m × Cell3 m`) over `ℝ`. -/
noncomputable def d3Matrix (m : ℕ) : Matrix (Cell2 m) (Cell3 m) ℝ :=
  fun f c =>
    match f.1.1 with
    | FaceDir.uv =>
        (if f.1.2 = (c.1.1, c.1.2.1, c.1.2.2 + 2) then (1 : ℝ) else 0) -
        (if f.1.2 = c.1 then (1 : ℝ) else 0)
    | FaceDir.uz =>
        (if f.1.2 = c.1 then (1 : ℝ) else 0) -
        (if f.1.2 = (c.1.1, c.1.2.1 + 2, c.1.2.2) then (1 : ℝ) else 0)
    | FaceDir.vz =>
        (if f.1.2 = (c.1.1 + 2, c.1.2.1, c.1.2.2) then (1 : ℝ) else 0) -
        (if f.1.2 = c.1 then (1 : ℝ) else 0)

/-- Top 3-cell Hodge Laplacian `Δ₃(m) = ∂₃ᵀ ∂₃` on `Cell3 m`. -/
noncomputable def L3 (m : ℕ) : Matrix (Cell3 m) (Cell3 m) ℝ :=
  (d3Matrix m)ᵀ * d3Matrix m

/-- Dual adjacency of 3-cubes (sharing a 2-face, i.e., differing by `±2` along one axis). -/
def dualCubeAdj (m : ℕ) (a b : Cell3 m) : Prop :=
  (|a.1.1 - b.1.1| = 2 ∧ a.1.2.1 = b.1.2.1 ∧ a.1.2.2 = b.1.2.2) ∨
  (a.1.1 = b.1.1 ∧ |a.1.2.1 - b.1.2.1| = 2 ∧ a.1.2.2 = b.1.2.2) ∨
  (a.1.1 = b.1.1 ∧ a.1.2.1 = b.1.2.1 ∧ |a.1.2.2 - b.1.2.2| = 2)

instance instDecidableDualCubeAdj (m : ℕ) (a b : Cell3 m) :
    Decidable (dualCubeAdj m a b) := by
  unfold dualCubeAdj; infer_instance

/-- Dual adjacency matrix `A_dualCube(m)` on 3-cubes `Cell3 m`. -/
noncomputable def A_dualCube (m : ℕ) : Matrix (Cell3 m) (Cell3 m) ℝ :=
  fun a b => if dualCubeAdj m a b then (1 : ℝ) else 0

/-- Diagonal chiral grading matrix `Γ_C(m) = diag(sublatticeSign c)` on `Cell3 m`. -/
noncomputable def chiralGradingC (m : ℕ) : Matrix (Cell3 m) (Cell3 m) ℝ :=
  Matrix.diagonal (fun c => sublatticeSign c.1)

end StellatedTower
