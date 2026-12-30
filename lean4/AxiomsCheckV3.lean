import Results.AllV3
import Lean

open Lean

elab "#check_clean_axioms_v3 " id:ident : command => do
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

#check_clean_axioms_v3 ResultsV3.theorem9_geometry_integrality_and_reflexivity
#check_clean_axioms_v3 ResultsV3.theorem9_ehrhart_reciprocity_and_palindromicity
#check_clean_axioms_v3 ResultsV3.theorem10_Q_centered_and_ehrhart_positivity
#check_clean_axioms_v3 ResultsV3.theorem11_semi_infinite_pencil
#check_clean_axioms_v3 ResultsV3.theorem11_stellated_simplex_real_rooted_and_gamma_pos
#check_clean_axioms_v3 ResultsV3.theorem11_protruding_ray_real_rooted_and_gamma_pos
#check_clean_axioms_v3 ResultsV3.theorem12a_quantitative_dominance_and_volume_decay
#check_clean_axioms_v3 ResultsV3.theorem12b_gamma_top_sign_from_root_signature
#check_clean_axioms_v3 ResultsV3.theorem12c_two_sided_asymptotic_phase_transition
#check_clean_axioms_v3 ResultsV3.witness_v3_ehrhart_anchors
