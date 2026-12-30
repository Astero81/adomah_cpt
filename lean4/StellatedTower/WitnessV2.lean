import StellatedTower.HigherDim
import StellatedTower.RayPerturbation
import StellatedTower.OperatorDuality
import StellatedTower.HodgeLaplacian
import StellatedTower.WitnessM4

/-!
# StellatedTower.WitnessV2 — Concrete Anti-Definition-Drift Anchors for v2.0
-/

namespace StellatedTower

theorem witness_v2_anchors_proof :
    (FaceFinsetHD 2 4).card = 800 ∧
    (CoreFinsetHD 2 4).card = 368 ∧
    (RayFinsetHD 2 4).card = 800 ∧
    Multiset.count (0 : ℝ) (rayGridSpectrum 3) = 0 ∧
    Multiset.count (0 : ℝ) (rayGridSpectrum 4) = 16 ∧
    Multiset.count (0 : ℝ) (rayGridSpectrum 5) = 0 ∧
    (FuvFinset 5).card = 120 ∧
    (CubesFinset 5).card = 60 := by
  have hface : (FaceFinsetHD 2 4).card = 800 := by
    rw [card_FaceFinsetHD 2 4 (by omega) (by omega)]; norm_num
  have hcore : (CoreFinsetHD 2 4).card = 368 := by
    rw [card_CoreFinsetHD 2 4]; decide
  have hS : (SFinsetHD 2 4).card = 1968 := by
    rw [card_SFinsetHD 2 4]; decide
  have hpart := card_zone_partition_HD 2 4 (by omega) (by omega)
  have hray : (RayFinsetHD 2 4).card = 800 := by omega
  have hr3 : Multiset.count (0 : ℝ) (rayGridSpectrum 3) = 0 := by
    rw [count_zero_rayGridSpectrum]; decide
  have hr4 : Multiset.count (0 : ℝ) (rayGridSpectrum 4) = 16 := by
    rw [count_zero_rayGridSpectrum]; decide
  have hr5 : Multiset.count (0 : ℝ) (rayGridSpectrum 5) = 0 := by
    rw [count_zero_rayGridSpectrum]; decide
  have hfuv5 : (FuvFinset 5).card = 120 := by
    rw [card_FuvFinset_succ 4, (witness_m4_anchors_proof).1]
  have hc5 : (CubesFinset 5).card = 60 := (witness_m4_anchors_proof).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨hface, hcore, hray, hr3, hr4, hr5, hfuv5, hc5⟩

end StellatedTower
