import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# StellatedTower.Defs

Pure, constructive, audit-ready definitions for the bipartite CPT-stellated
octahedron cubical complex `K(S_{2m})` generalizing the dual ADOMAH periodic
table (`m = 4`).

This module is a **theorem-free definitions module** containing **zero `sorry`**
(only constructive definitions and minimal `LinearMap`/`Decidable` boilerplate). It is imported by
both `Challenge.lean` (the public specification) and `Results/All.lean` (the
verified proof assembly), guaranteeing bit-for-bit declaration identity under
`lake comparator --paranoid` with minimal human-auditable surface area.
-/

namespace StellatedTower

/-- Integer coordinates `(U, V, Z) = (2u, 2v, z_int)` in `ℤ³`. -/
abbrev Coord := ℤ × ℤ × ℤ

/-- Decidable membership predicate for the bipartite CPT-stellated octahedron
lattice `S_{2m}` of order `m`. -/
def inS (m : ℕ) (x : Coord) : Bool :=
  let U := x.1
  let V := x.2.1
  let Z := x.2.2
  let B : ℤ := 2 * (m : ℤ) - 1
  decide (U % 2 ≠ 0 ∧ V % 2 = 0 ∧ Z % 2 ≠ 0 ∧ |Z| ≤ B ∧
    if (B - Z) % 4 = 0 then
      2 * |U| ≤ B + Z ∧ 2 * |V| ≤ B - Z
    else
      2 * |U| ≤ B - Z ∧ 2 * |V| ≤ B + Z)

/-- Explicit finite bounding box containing `S_{2m}`. -/
def boxS (m : ℕ) : Finset Coord :=
  let B : ℤ := 2 * (m : ℤ) - 1
  Finset.Icc (-B) B ×ˢ (Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B)

/-- Constructive finite set of all vertices of `S_{2m}`. -/
def SFinset (m : ℕ) : Finset Coord :=
  (boxS m).filter (fun x => inS m x)

/-- Vertex subtype of `S_{2m}`. -/
abbrev SNode (m : ℕ) := { x : Coord // x ∈ SFinset m }

/-- Geometric octahedral Core predicate: `O_m = T_+ ∩ T_-` strictly inside. -/
def inCore (m : ℕ) (x : Coord) : Bool :=
  let B : ℤ := 2 * (m : ℤ) - 1
  inS m x && decide (2 * |x.1| + |x.2.2| ≤ B ∧ 2 * |x.2.1| + |x.2.2| ≤ B)

/-- Geometric protruding Rays predicate: strictly outside `O_m`. -/
def inRay (m : ℕ) (x : Coord) : Bool :=
  let B : ℤ := 2 * (m : ℤ) - 1
  inS m x && decide (2 * |x.1| + |x.2.2| ≥ B + 4 ∨ 2 * |x.2.1| + |x.2.2| ≥ B + 4)

/-- Geometric octahedral Face boundary predicate `∂O_m`. -/
def inFace (m : ℕ) (x : Coord) : Bool :=
  inS m x && !inCore m x && !inRay m x

/-- Constructive finite sets for the three geometric zones of `S_{2m}`. -/
def CoreFinset (m : ℕ) : Finset Coord := (SFinset m).filter (fun x => inCore m x)
def FaceFinset (m : ℕ) : Finset Coord := (SFinset m).filter (fun x => inFace m x)
def RayFinset  (m : ℕ) : Finset Coord := (SFinset m).filter (fun x => inRay m x)

/-- Number of nearest vertical matter–antimatter dipole bonds (`ΔZ = ±2`,
Euclidean length `1/√2`) incident to vertex `x` in `S_{2m}`. -/
def vertDeg (m : ℕ) (x : Coord) : ℕ :=
  (if (x.1, x.2.1, x.2.2 + 2) ∈ SFinset m then 1 else 0) +
  (if (x.1, x.2.1, x.2.2 - 2) ∈ SFinset m then 1 else 0)

/-- Atomic orbital quantum state `(p, l, n, m_l)` for an `N = 2m` period
CPT-extended periodic system (`p = true` matter, `p = false` antimatter). -/
structure QuantumState (m : ℕ) where
  p : Bool
  l : ℕ
  n : ℕ
  ml : ℤ
  hl : l < m
  hn_lo : l + 1 ≤ n
  hn_hi : n + l ≤ 2 * m
  hml : |ml| ≤ (l : ℤ)
deriving DecidableEq

/-- Sign `+1` for matter (`true`) and `-1` for antimatter (`false`). -/
def paritySign (p : Bool) : ℤ := if p then 1 else -1

/-- Embedding of atomic quantum numbers `(p, l, n, m_l)` into `S_{2m}`. -/
def quantumToCoord (m : ℕ) (q : QuantumState m) : Coord :=
  let s := paritySign q.p
  (s * (2 * (q.n : ℤ) - 2 * (m : ℤ) - 1),
   2 * s * q.ml,
   s * (2 * (m : ℤ) - 1 - 4 * (q.l : ℤ)))

/-- Spin-resolved atomic slot (2 spin states `m_s = ±1/2` per orbital). -/
structure SpinSlot (m : ℕ) where
  state : QuantumState m
  spin : Bool
deriving DecidableEq

/-- Axis directions for 1-cells and 2-cells of `K(S_{2m})`. -/
inductive EdgeDir | u | v | z deriving DecidableEq
inductive FaceDir | uv | uz | vz deriving DecidableEq

/-- Axis-aligned 1-cells (edges) of `K(S_{2m})`. -/
def EuFinset (m : ℕ) : Finset Coord :=
  (SFinset m).filter (fun x => (x.1 + 2, x.2.1, x.2.2) ∈ SFinset m)

def EvFinset (m : ℕ) : Finset Coord :=
  (SFinset m).filter (fun x => (x.1, x.2.1 + 2, x.2.2) ∈ SFinset m)

def EzFinset (m : ℕ) : Finset Coord :=
  (SFinset m).filter (fun x => (x.1, x.2.1, x.2.2 + 2) ∈ SFinset m)

/-- Combined finite set of all 1-cells of `K(S_{2m})`. -/
def EFinset (m : ℕ) : Finset (EdgeDir × Coord) :=
  (EuFinset m).image (EdgeDir.u, ·) ∪
  (EvFinset m).image (EdgeDir.v, ·) ∪
  (EzFinset m).image (EdgeDir.z, ·)

/-- Axis-aligned 2-cells (unit square plaquettes) of `K(S_{2m})`. -/
def FuvFinset (m : ℕ) : Finset Coord :=
  (SFinset m).filter (fun x =>
    (x.1 + 2, x.2.1, x.2.2) ∈ SFinset m ∧
    (x.1, x.2.1 + 2, x.2.2) ∈ SFinset m ∧
    (x.1 + 2, x.2.1 + 2, x.2.2) ∈ SFinset m)

def FuzFinset (m : ℕ) : Finset Coord :=
  (SFinset m).filter (fun x =>
    (x.1 + 2, x.2.1, x.2.2) ∈ SFinset m ∧
    (x.1, x.2.1, x.2.2 + 2) ∈ SFinset m ∧
    (x.1 + 2, x.2.1, x.2.2 + 2) ∈ SFinset m)

def FvzFinset (m : ℕ) : Finset Coord :=
  (SFinset m).filter (fun x =>
    (x.1, x.2.1 + 2, x.2.2) ∈ SFinset m ∧
    (x.1, x.2.1, x.2.2 + 2) ∈ SFinset m ∧
    (x.1, x.2.1 + 2, x.2.2 + 2) ∈ SFinset m)

/-- Combined finite set of all 2-cells of `K(S_{2m})`. -/
def FFinset (m : ℕ) : Finset (FaceDir × Coord) :=
  (FuvFinset m).image (FaceDir.uv, ·) ∪
  (FuzFinset m).image (FaceDir.uz, ·) ∪
  (FvzFinset m).image (FaceDir.vz, ·)

/-- 3-cells (elementary cubes of base `1×1` and height `1/√2`) of `K(S_{2m})`. -/
def CubesFinset (m : ℕ) : Finset Coord :=
  (FuvFinset m).filter (fun x => (x.1, x.2.1, x.2.2 + 2) ∈ FuvFinset m)

/-- Horizontal renormalization duality map `D_uv : F_uv(m+1) → S_{2m}`
(plaquette center followed by `90°` rotation `(u, v) ↦ (-v, u)` and C-flip). -/
def D_uv (x : Coord) : Coord := (-(x.2.1 + 1), x.1 + 1, x.2.2)

/-- Volumetric renormalization duality map `D_3D : C(m+1) → E_z(m)`. -/
def D_3D (x : Coord) : Coord := (-(x.2.1 + 1), x.1 + 1, x.2.2)

/-- Cell index types for the cubical chain complex `C_•(K(S_{2m}); R)`. -/
abbrev Cell0 (m : ℕ) := { x : Coord // x ∈ SFinset m }
abbrev Cell1 (m : ℕ) := { e : EdgeDir × Coord // e ∈ EFinset m }
abbrev Cell2 (m : ℕ) := { f : FaceDir × Coord // f ∈ FFinset m }
abbrev Cell3 (m : ℕ) := { c : Coord // c ∈ CubesFinset m }

abbrev Chain0 (m : ℕ) (R : Type*) := Cell0 m → R
abbrev Chain1 (m : ℕ) (R : Type*) := Cell1 m → R
abbrev Chain2 (m : ℕ) (R : Type*) := Cell2 m → R
abbrev Chain3 (m : ℕ) (R : Type*) := Cell3 m → R

section ChainMaps

variable (m : ℕ) (R : Type*) [CommRing R]

/-- Zero-extended evaluation helpers on chains. -/
def eval1 (f : Chain1 m R) (dir : EdgeDir) (x : Coord) : R :=
  if h : (dir, x) ∈ EFinset m then f ⟨(dir, x), h⟩ else 0

def eval2 (g : Chain2 m R) (dir : FaceDir) (x : Coord) : R :=
  if h : (dir, x) ∈ FFinset m then g ⟨(dir, x), h⟩ else 0

def eval3 (h : Chain3 m R) (x : Coord) : R :=
  if hx : x ∈ CubesFinset m then h ⟨x, hx⟩ else 0

private lemma eval1_add (f g : Chain1 m R) (dir : EdgeDir) (x : Coord) :
    eval1 m R (f + g) dir x = eval1 m R f dir x + eval1 m R g dir x := by
  unfold eval1; split_ifs <;> simp

private lemma eval1_smul (r : R) (f : Chain1 m R) (dir : EdgeDir) (x : Coord) :
    eval1 m R (r • f) dir x = r * eval1 m R f dir x := by
  unfold eval1; split_ifs <;> simp

private lemma eval2_add (f g : Chain2 m R) (dir : FaceDir) (x : Coord) :
    eval2 m R (f + g) dir x = eval2 m R f dir x + eval2 m R g dir x := by
  unfold eval2; split_ifs <;> simp

private lemma eval2_smul (r : R) (f : Chain2 m R) (dir : FaceDir) (x : Coord) :
    eval2 m R (r • f) dir x = r * eval2 m R f dir x := by
  unfold eval2; split_ifs <;> simp

private lemma eval3_add (f g : Chain3 m R) (x : Coord) :
    eval3 m R (f + g) x = eval3 m R f x + eval3 m R g x := by
  unfold eval3; split_ifs <;> simp

private lemma eval3_smul (r : R) (f : Chain3 m R) (x : Coord) :
    eval3 m R (r • f) x = r * eval3 m R f x := by
  unfold eval3; split_ifs <;> simp

/-- Cubical boundary map `∂₁ : C₁ → C₀`. -/
def d1 : Chain1 m R →ₗ[R] Chain0 m R where
  toFun f v :=
    let U := v.1.1; let V := v.1.2.1; let Z := v.1.2.2
    (eval1 m R f .u (U - 2, V, Z) - eval1 m R f .u (U, V, Z)) +
    (eval1 m R f .v (U, V - 2, Z) - eval1 m R f .v (U, V, Z)) +
    (eval1 m R f .z (U, V, Z - 2) - eval1 m R f .z (U, V, Z))
  map_add' f g := by
    funext v
    simp only [Pi.add_apply, eval1_add]
    ring
  map_smul' r f := by
    funext v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, eval1_smul]
    ring

/-- Cubical boundary map `∂₂ : C₂ → C₁`. -/
def d2 : Chain2 m R →ₗ[R] Chain1 m R where
  toFun g e :=
    let U := e.1.2.1; let V := e.1.2.2.1; let Z := e.1.2.2.2
    match e.1.1 with
    | .u =>
      (eval2 m R g .uv (U, V, Z) - eval2 m R g .uv (U, V - 2, Z)) +
      (eval2 m R g .uz (U, V, Z) - eval2 m R g .uz (U, V, Z - 2))
    | .v =>
      (eval2 m R g .uv (U - 2, V, Z) - eval2 m R g .uv (U, V, Z)) +
      (eval2 m R g .vz (U, V, Z) - eval2 m R g .vz (U, V, Z - 2))
    | .z =>
      (eval2 m R g .uz (U - 2, V, Z) - eval2 m R g .uz (U, V, Z)) +
      (eval2 m R g .vz (U, V - 2, Z) - eval2 m R g .vz (U, V, Z))
  map_add' f g := by
    funext ⟨⟨dir, ⟨U, V, Z⟩⟩, he⟩
    cases dir <;> simp only [Pi.add_apply, eval2_add] <;> ring
  map_smul' r f := by
    funext ⟨⟨dir, ⟨U, V, Z⟩⟩, he⟩
    cases dir <;> simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, eval2_smul] <;> ring

/-- Cubical boundary map `∂₃ : C₃ → C₂`. -/
def d3 : Chain3 m R →ₗ[R] Chain2 m R where
  toFun h f :=
    let U := f.1.2.1; let V := f.1.2.2.1; let Z := f.1.2.2.2
    match f.1.1 with
    | .uv => eval3 m R h (U, V, Z - 2) - eval3 m R h (U, V, Z)
    | .uz => eval3 m R h (U, V, Z) - eval3 m R h (U, V - 2, Z)
    | .vz => eval3 m R h (U - 2, V, Z) - eval3 m R h (U, V, Z)
  map_add' f g := by
    funext ⟨⟨dir, ⟨U, V, Z⟩⟩, hf⟩
    cases dir <;> simp only [Pi.add_apply, eval3_add] <;> ring
  map_smul' r f := by
    funext ⟨⟨dir, ⟨U, V, Z⟩⟩, hf⟩
    cases dir <;> simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, eval3_smul] <;> ring

/-- Augmentation map `ε : C₀ → R`, summing coefficients over all 0-cells. -/
def aug : Chain0 m R →ₗ[R] R where
  toFun f := ∑ v : Cell0 m, f v
  map_add' f g := by simp [Finset.sum_add_distrib]
  map_smul' r f := by simp [Finset.mul_sum]

end ChainMaps

/-- Rational cubical homology spaces `H_k(K(S_{2m}); ℚ)` for `k = 0, 1, 2, 3`. -/
abbrev H0 (m : ℕ) := Chain0 m ℚ ⧸ LinearMap.range (d1 m ℚ)
abbrev H1 (m : ℕ) :=
  LinearMap.ker (d1 m ℚ) ⧸ (LinearMap.range (d2 m ℚ)).comap (LinearMap.ker (d1 m ℚ)).subtype
abbrev H2 (m : ℕ) :=
  LinearMap.ker (d2 m ℚ) ⧸ (LinearMap.range (d3 m ℚ)).comap (LinearMap.ker (d2 m ℚ)).subtype
abbrev H3 (m : ℕ) := LinearMap.ker (d3 m ℚ)

/-- Vertical projection `π_{uv}(S_{2m})` onto the `(U, V)` plane. -/
def ProjUV (m : ℕ) : Finset (ℤ × ℤ) :=
  (SFinset m).image (fun x => (x.1, x.2.1))

/-- Adjacency predicate of the vertical M–A dipole graph `G_z(S_{2m})`. -/
def verticalAdj (a b : Coord) : Prop :=
  a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ (a.2.2 + 2 = b.2.2 ∨ b.2.2 + 2 = a.2.2)

instance : DecidableRel verticalAdj := fun a b => by
  unfold verticalAdj; infer_instance

/-- Real symmetric adjacency matrix (Dirac dipole operator) `H_z` of `G_z(S_{2m})`. -/
noncomputable def H_z (m : ℕ) : Matrix (SNode m) (SNode m) ℝ :=
  Matrix.of fun a b => if verticalAdj a.1 b.1 then 1 else 0

/-- Adjacency matrix `A(P_k)` of the `k`-vertex path graph `P_k`. -/
def pathAdjMatrix (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0

/-- Exact eigenvalue multiset of the path graph `P_k`:
`{2 cos(π j / (k + 1)) | j = 1, ..., k}`. -/
noncomputable def pathSpectrum (k : ℕ) : Multiset ℝ :=
  (Finset.range k).val.map fun j =>
    2 * Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi / ((k + 1 : ℕ) : ℝ))

/-- Closed-form Chebyshev eigenvalue multiset of `H_z(m)`:
`4·C(m+1, 3)` chiral zero modes on Rays plus `2(m+1-r)` copies of `Spec(P_{2r})`. -/
noncomputable def chebyshevSpectrum (m : ℕ) : Multiset ℝ :=
  Multiset.replicate (4 * Nat.choose (m + 1) 3) 0 +
  (Finset.Icc 1 m).sum fun r => (2 * (m + 1 - r)) • pathSpectrum (2 * r)

end StellatedTower
