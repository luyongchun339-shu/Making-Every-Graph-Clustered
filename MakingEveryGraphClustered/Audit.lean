import ClusterAnalysis
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Check the transitive axioms of every declaration saved in a project proof
module, including private declarations, generated lemmas, and dependencies
reached through imported libraries. -/
open Lean Elab Command in
elab "#audit_project" : command => do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut declared : Nat := 0
  let mut theorems : Nat := 0
  let mut observed : NameSet := {}
  for modName in env.header.moduleNames, data in env.header.moduleData do
    unless (`Clustered).isPrefixOf modName || (`ClusterAnalysis).isPrefixOf modName do continue
    for nm in data.constNames, ci in data.constants do
      if let .axiomInfo _ := ci then throwError "Project axiom declaration: {nm}"
      declared := declared + 1
      if let .thmInfo _ := ci then theorems := theorems + 1
      for ax in (← collectAxioms nm) do
        unless allowed.contains ax do throwError "{nm} depends on unexpected axiom {ax}"
        observed := observed.insert ax
  if theorems == 0 then throwError "No project theorems found"
  logInfo m!"Audited {declared} project declarations, including {theorems} theorem declarations."
  logInfo m!"Transitive axioms: {observed.toList}."

#audit_project
#print axioms ClusterAnalysis.finite_inequality
#print axioms ClusterAnalysis.best_real_constant
#print axioms ClusterAnalysis.deterministic_algorithm
#print axioms ClusterAnalysis.finite_structure_iff
#print axioms ClusterAnalysis.structure_necessity
#print axioms ClusterAnalysis.exists_optimal
#print axioms ClusterAnalysis.graphon_counting_identity
#print axioms ClusterAnalysis.graphon_no_blocks
#print axioms ClusterAnalysis.positive_equality_partition
#print axioms ClusterAnalysis.cutDistance_iff_propertyQ
#print axioms ClusterAnalysis.extremalPathDensity_equality_iff
#print axioms Graphon.compact
#print axioms Graphon.homDensity_sub_le_of_cutDistance

#print axioms ClusterAnalysis.varying_graphon_compact
#print axioms ClusterAnalysis.homDensity_common_cut
#print axioms ClusterAnalysis.densities_common_cut
#print axioms ClusterAnalysis.balanced_graphon_values_and_distance
#print axioms ClusterAnalysis.unequal_union_limits
#print axioms ClusterAnalysis.Random.random_ratio_limit
#print axioms ClusterAnalysis.proposed_profile_upper
#print axioms Clustered.Graph.solveEdits_spec
#print axioms ClusterAnalysis.Completion.exists_optimal_completed_square
#print axioms ClusterAnalysis.Completion.rigidity_completed_square
