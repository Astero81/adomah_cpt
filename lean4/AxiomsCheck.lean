import Results.All

/-!
# AxiomsCheck

Strict compile-time axiom audit for all 15 theorems listed in `comparator.json`.
Prints axioms used by every theorem and fails compilation if `sorryAx`,
`Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom axiom appears.
-/

open Lean Elab Command in
elab "#check_clean_axioms " id:ident : command => do
  let name ← resolveGlobalConstNoOverload id
  let axioms ← Lean.collectAxioms name
  let allowed : Array Name := #[``propext, ``Quot.sound, ``Classical.choice]
  for ax in axioms do
    if !allowed.contains ax then
      throwError "Forbidden axiom `{ax}` detected in `{name}`!"
  logInfo m!"[OK] {name} uses only allowed axioms: {axioms.toList}"

#check_clean_axioms Results.theorem1_zone_degree_identity
#check_clean_axioms Results.theorem1_zone_cardinalities
#check_clean_axioms Results.theorem1_uniqueness_m_eq_4
#check_clean_axioms Results.theorem1_quantum_bijection
#check_clean_axioms Results.theorem2_renorm_duality_uv
#check_clean_axioms Results.theorem2_volumetric_duality_3D
#check_clean_axioms Results.theorem3_cell_polynomials
#check_clean_axioms Results.theorem3_rigid_invariants
#check_clean_axioms Results.theorem3_chain_complex_axioms
#check_clean_axioms Results.theorem3_integral_contractibility
#check_clean_axioms Results.theorem3_rational_betti
#check_clean_axioms Results.theorem4_bohr_projection
#check_clean_axioms Results.theorem4_fiber_decomposition
#check_clean_axioms Results.theorem4_chebyshev_spectrum
#check_clean_axioms Results.witness_m4_anchors
