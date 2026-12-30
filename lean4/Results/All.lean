import StellatedTower.Defs
import StellatedTower.QuantumEquiv
import StellatedTower.Equipartition
import StellatedTower.RenormDuality
import StellatedTower.Cardinality
import StellatedTower.ChainComplex
import StellatedTower.Contractibility
import StellatedTower.FiberDecomposition
import StellatedTower.MatrixSpectrum
import StellatedTower.WitnessM4

/-!
# Results.All

Verified solution module matching every theorem name and statement in
`Challenge.lean` with zero `sorry` and only the three standard Lean axioms
(`propext`, `Quot.sound`, `Classical.choice`).
-/

namespace Results

open StellatedTower

theorem theorem1_zone_degree_identity (m : ℕ) (x : Coord) (hx : x ∈ SFinset m) :
    (x ∈ CoreFinset m ↔ vertDeg m x = 2) ∧
    (x ∈ FaceFinset m ↔ vertDeg m x = 1) ∧
    (x ∈ RayFinset m ↔ vertDeg m x = 0) :=
  theorem1_zone_degree_identity_proof m x hx

theorem theorem1_zone_cardinalities (m : ℕ) :
    (CoreFinset m).card = 4 * Nat.choose (m + 1) 3 ∧
    (FaceFinset m).card = 2 * m * (m + 1) ∧
    (RayFinset m).card = 4 * Nat.choose (m + 1) 3 :=
  theorem1_zone_cardinalities_proof m

theorem theorem1_uniqueness_m_eq_4 (m : ℕ) (hm : 1 ≤ m) :
    ((CoreFinset m).card = (FaceFinset m).card ∧
     (FaceFinset m).card = (RayFinset m).card) ↔ m = 4 :=
  theorem1_uniqueness_m_eq_4_proof m hm

theorem theorem1_quantum_bijection (m : ℕ) :
    (∀ q : QuantumState m, quantumToCoord m q ∈ SFinset m) ∧
    (∀ x ∈ SFinset m, ∃! q : QuantumState m, quantumToCoord m q = x) ∧
    ∃ e : SpinSlot m ≃ Bool × SNode m,
      ∀ s : SpinSlot m, (e s).1 = s.spin ∧ (e s).2.1 = quantumToCoord m s.state :=
  theorem1_quantum_bijection_proof m

theorem theorem2_renorm_duality_uv (m : ℕ) :
    (∀ x ∈ FuvFinset (m + 1), D_uv x ∈ SFinset m) ∧
    (∀ y ∈ SFinset m, ∃! x, x ∈ FuvFinset (m + 1) ∧ D_uv x = y) ∧
    (∀ q : QuantumState (m + 1), ∀ q' : QuantumState m,
      quantumToCoord (m + 1) q ∈ FuvFinset (m + 1) →
      D_uv (quantumToCoord (m + 1) q) = quantumToCoord m q' →
      q'.p = !q.p ∧ q'.l = m - q.l ∧
      2 * (q'.n : ℤ) - 2 * (m : ℤ) - 1 = 2 * q.ml + paritySign q.p ∧
      2 * q'.ml = -(2 * (q.n : ℤ) - 2 * (m : ℤ) - 3) - paritySign q.p) :=
  theorem2_renorm_duality_uv_proof m

theorem theorem2_volumetric_duality_3D (m : ℕ) :
    (∀ x ∈ CubesFinset (m + 1), D_3D x ∈ EzFinset m) ∧
    (∀ y ∈ EzFinset m, ∃! x, x ∈ CubesFinset (m + 1) ∧ D_3D x = y) :=
  theorem2_volumetric_duality_3D_proof m

theorem theorem3_cell_polynomials (m : ℕ) (hm : 1 ≤ m) :
    3 * (SFinset m).card = 2 * m * (m + 1) * (2 * m + 1) ∧
    3 * (EuFinset m).card = 2 * m * (2 * m ^ 2 + 1) ∧
    3 * (EvFinset m).card = 4 * m * (m ^ 2 - 1) ∧
    3 * (EzFinset m).card = m * (m + 1) * (2 * m + 1) ∧
    3 * (EFinset m).card = m * (2 * m + 1) * (5 * m - 1) ∧
    3 * (FuvFinset m).card = 2 * (m - 1) * m * (2 * m - 1) ∧
    3 * (FvzFinset m).card = 2 * (m - 1) * m * (m + 1) ∧
    3 * (FuzFinset m).card = 2 * (m - 1) * m * (m + 1) + 3 ∧
    3 * (FFinset m).card = 2 * m * (m - 1) * (4 * m + 1) + 3 ∧
    3 * (CubesFinset m).card = (m - 1) * m * (2 * m - 1) :=
  theorem3_cell_polynomials_proof m hm

theorem theorem3_rigid_invariants (m : ℕ) (hm : 1 ≤ m) :
    (EuFinset m).card = (EvFinset m).card + 2 * m ∧
    (FuzFinset m).card = (FvzFinset m).card + 1 ∧
    ((SFinset m).card : ℤ) - (EFinset m).card + (FFinset m).card - (CubesFinset m).card = 1 :=
  theorem3_rigid_invariants_proof m hm

theorem theorem3_chain_complex_axioms (m : ℕ) (R : Type*) [CommRing R] :
    (d1 m R).comp (d2 m R) = 0 ∧
    (d2 m R).comp (d3 m R) = 0 ∧
    (aug m R).comp (d1 m R) = 0 :=
  theorem3_chain_complex_axioms_proof m R

theorem theorem3_integral_contractibility (m : ℕ) (hm : 1 ≤ m) (R : Type*) [CommRing R] :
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
  theorem3_integral_contractibility_proof m hm R

theorem theorem3_rational_betti (m : ℕ) (hm : 1 ≤ m) :
    Module.finrank ℚ (H0 m) = 1 ∧
    Module.finrank ℚ (H1 m) = 0 ∧
    Module.finrank ℚ (H2 m) = 0 ∧
    Module.finrank ℚ (H3 m) = 0 :=
  theorem3_rational_betti_proof m hm

theorem theorem4_bohr_projection (m : ℕ) :
    (ProjUV m).card = 2 * m ^ 2 :=
  card_ProjUV m

theorem theorem4_fiber_decomposition (m : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
      (len : I → ℕ)
      (e : SNode m ≃ Σ i : I, Fin (len i)),
      (∀ a b : SNode m,
        verticalAdj a.1 b.1 ↔
        (e a).1 = (e b).1 ∧
          ((e a).2.1 + 1 = (e b).2.1 ∨ (e b).2.1 + 1 = (e a).2.1)) ∧
      (Finset.univ.filter fun i : I => len i = 1).card = 4 * Nat.choose (m + 1) 3 ∧
      (∀ r ∈ Finset.Icc 1 m,
        (Finset.univ.filter fun i : I => len i = 2 * r).card = 2 * (m + 1 - r)) ∧
      (∀ i : I, len i = 1 ∨ ∃ r ∈ Finset.Icc 1 m, len i = 2 * r) :=
  theorem4_fiber_decomposition_proof m

theorem theorem4_chebyshev_spectrum (m : ℕ) :
    ∃ hH : (H_z m).IsHermitian,
      Finset.univ.val.map hH.eigenvalues = chebyshevSpectrum m ∧
      (H_z m).charpoly =
        Polynomial.X ^ (4 * Nat.choose (m + 1) 3) *
          ∏ r ∈ Finset.Icc 1 m, (Polynomial.Chebyshev.S ℝ (2 * r)) ^ (2 * (m + 1 - r)) ∧
      ∀ r ∈ Finset.Icc 1 m, ∀ j ∈ Finset.range (2 * r),
        (Polynomial.Chebyshev.U ℝ (2 * r)).eval
          (Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi / ((2 * r + 1 : ℕ) : ℝ))) = 0 :=
  theorem4_chebyshev_spectrum_proof m

theorem witness_m4_anchors :
    (SFinset 4).card = 120 ∧
    (CoreFinset 4).card = 40 ∧
    (FaceFinset 4).card = 40 ∧
    (RayFinset 4).card = 40 ∧
    (EuFinset 4).card = 88 ∧
    (EvFinset 4).card = 80 ∧
    (EzFinset 4).card = 60 ∧
    (EFinset 4).card = 228 ∧
    (FuvFinset 4).card = 56 ∧
    (FuzFinset 4).card = 41 ∧
    (FvzFinset 4).card = 40 ∧
    (FFinset 4).card = 137 ∧
    (CubesFinset 4).card = 28 ∧
    (CubesFinset 5).card = 60 ∧
    (ProjUV 4).card = 32 ∧
    (chebyshevSpectrum 4).count 0 = 40 ∧
    (chebyshevSpectrum 4).count ((1 + Real.sqrt 5) / 2) = 6 ∧
    (chebyshevSpectrum 4).count (-((1 + Real.sqrt 5) / 2)) = 6 ∧
    (chebyshevSpectrum 4).count ((Real.sqrt 5 - 1) / 2) = 6 ∧
    (chebyshevSpectrum 4).count (-((Real.sqrt 5 - 1) / 2)) = 6 :=
  witness_m4_anchors_proof

end Results
