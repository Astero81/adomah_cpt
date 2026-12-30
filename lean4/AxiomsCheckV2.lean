import Results.AllV2
import Lean

open Lean

elab "#check_clean_axioms_v2 " id:ident : command => do
  let env ← getEnv
  let name := id.getId
  unless env.contains name do
    throwError "Declaration {name} not found in environment!"
  let axioms ← Lean.collectAxioms name
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  for ax in axioms do
    if ax ∉ allowed then
      throwError "FORBIDDEN AXIOM '{ax}' used in {name}!"
  logInfo m!"[OK] {name} uses only allowed axioms: {axioms.toList}"

#check_clean_axioms_v2 ResultsV2.theorem5_hd_zone_formulas
#check_clean_axioms_v2 ResultsV2.theorem5_hd_renorm_duality
#check_clean_axioms_v2 ResultsV2.theorem5_double_uniqueness_d3_m4
#check_clean_axioms_v2 ResultsV2.theorem5_continuous_simplex_uniqueness
#check_clean_axioms_v2 ResultsV2.theorem6_ray_grid_decomposition
#check_clean_axioms_v2 ResultsV2.theorem6_ray_spectrum_and_pillai
#check_clean_axioms_v2 ResultsV2.theorem6_prime_lifting_iff
#check_clean_axioms_v2 ResultsV2.theorem7_operator_renorm_duality
#check_clean_axioms_v2 ResultsV2.theorem8_full_3D_bipartite_balance
#check_clean_axioms_v2 ResultsV2.theorem8_hodge_L3_spectral_symmetry
#check_clean_axioms_v2 ResultsV2.witness_v2_anchors
