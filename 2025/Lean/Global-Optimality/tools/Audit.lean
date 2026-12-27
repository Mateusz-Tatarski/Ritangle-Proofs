import GlobalOptimality

open GlobalOptimality

#print axioms approaching_limit
#print axioms lower_bound
#print axioms Arrangement.score_le_uniform
#print axioms card_le_28
#print axioms card_le_321
#print axioms Arrangement.exists_radius_lt_38
#print axioms Arrangement.small_radius
#print axioms Arrangement.candidate
#print axioms Candidate.small_lt_of_large
#print axioms Candidate.large_radius_case
#print axioms Candidate.straight
#print axioms Candidate.upper_460
#print axioms Candidate.middle_upper
#print axioms SiteCap.packing_25
#print axioms Classes.initial_14
#print axioms initial_reduction
#print axioms Classes.near_density
#print axioms Classes.near_arc
#print axioms Classes.critical_short
#print axioms Classes.critical_long
#print axioms MovingArc.bin_geometry
#print axioms Classes.near_arc_from_bins
#print axioms Arrangement.saturated_packing
#print axioms Candidate.packing_extension
#print axioms MeshCount.card_le_32_critical
#print axioms MeshCount.middle_rate
#print axioms DiscFourier.disk_decay
#print axioms DiscFourier.full_coefficient_bound
#print axioms DiscFourier.discrepancy
#print axioms Arrangement.equal_radius_areaFraction
#print axioms Arrangement.cellArea_le_window_average
#print axioms Arrangement.site_count_of_average
#print axioms exists_grid_in_strip
#print axioms Arrangement.final_clearance
#print axioms ShortFace.trapped
#print axioms ShortFace.sum_losses
#print axioms FinalDensity.band200_checked
#print axioms FinalDensity.band300_checked
#print axioms FinalDensity.band330_checked
#print axioms FinalDensity.band340_checked
#print axioms FinalDensity.exclude_arrangement
#print axioms FinalDensity.from_local_estimates
#print axioms FinalDensity.voronoi_fan
#print axioms FinalDensity.voronoi_degree
#print axioms FinalDensity.exclude_local
#print axioms FinalDensity.exclude_grants
#print axioms FinalDensity.unused_charge
#print axioms FinalDensity.reservedBy_sum
#print axioms global_optimality_of_estimates
#print axioms global_optimality_of_cases
#print axioms global_optimality_of_local_estimates
#print axioms Initial.tables_of_checks
#print axioms Initial.boundary_of_checks
#print axioms Critical.tally
#print axioms Critical.pair_limit
#print axioms Critical.common_limits
#print axioms Critical.proposition_8_1
#print axioms Critical.square_limits
#print axioms Critical.SquareLimits.cost
#print axioms Critical.critical_margins
#print axioms Critical.exclude_critical
#print axioms Interior.lemma_9_1
#print axioms Interior.lemma_9_2
#print axioms Interior.lemma_9_3
#print axioms ShortFace.lemma_13_1
#print axioms Repairs.faceTests
#print axioms Repairs.MarkedChecks.weighted
#print axioms Pricing.tables
#print axioms Candidate.final_range
#print axioms FinalDensity.PaperChecks.triangles
#print axioms FinalDensity.TriangleChecks.faces
#print axioms packedBoundedCounts
#print axioms residualCounts
#print axioms MeshCount.discrepancy_75_23
#print axioms MeshCount.ratioMesh
#print axioms MovingArc.PackedTicks.ordinary
#print axioms Collar.two_large
#print axioms Florian.verified
#print axioms FourIndices.Arc.verified
#print axioms FourDirections.Certificate.sound
#print axioms FourDirections.cert269_valid
#print axioms Initial.verified
#print axioms Initial.largest_gt_75
#print axioms proposition_4_1
#print axioms proposition_5_1
#print axioms translated_disc_bounds
#print axioms Critical.lemma_6_1_density
#print axioms proposition_6_2
#print axioms radius_reduction
#print axioms Arrangement.radius_reduction
#print axioms proposition_2_1
#print axioms SquareDensity.orbit_limit
#print axioms AdmissibleFamily.density_limit
#print axioms AdmissibleFamily.score_eq_of_discs_eq
#print axioms Cells.marked
#print axioms Candidate.exclude_two
#print axioms Prices.Tables.areas
#print axioms Prices.Tables.chord
#print axioms proposition_10_1
#print axioms proposition_12_1
#print axioms Prices.Tables.exclude
#print axioms Prices.verified
#print axioms Prices.region_inventory
#print axioms Prices.inventory
#print axioms Cells.WeightedCases.inventory
#print axioms family_scores
#print axioms family_densities
#print axioms AdmissibleFamily.discs_recovered
#print axioms bound_decimal
#print axioms global_optimality
#print axioms theorem_1_1
#print axioms density_optimality
#print axioms family_optimality
#print axioms family_density_optimality

#print GlobalClaim
#check global_optimality
#check theorem_1_1
#check Pstar_eq
#check Arrangement.exists_better
#check proposition_2_1
#check AdmissibleFamily.density_limit
#check proposition_4_1
#check proposition_5_1
#check translated_disc_bounds
#check Critical.lemma_6_1_density
#check proposition_6_2
#check radius_reduction
#check Critical.proposition_8_1
#check Critical.critical_margins
#check proposition_10_1
#check proposition_12_1
#check Prices.inventory
#check Cells.WeightedCases.inventory
#check bound_decimal
#check density_optimality
#check family_optimality
#check family_density_optimality

-- Type-check the precise conclusions without any extra data or hypotheses.
example : GlobalClaim := global_optimality

example :
    (∀ F : AdmissibleFamily, F.score < 30 / (1 - Real.pi / (2 * Real.sqrt 3))) ∧
    (∀ p : ℝ, p < 30 / (1 - Real.pi / (2 * Real.sqrt 3)) →
      ∃ F : AdmissibleFamily, p < F.score) ∧
    IsLUB (Set.range AdmissibleFamily.score) bound ∧
    sSup (Set.range AdmissibleFamily.score) = bound ∧
    bound ∉ Set.range AdmissibleFamily.score := family_optimality

example : sInf (Set.range AdmissibleFamily.density) = (1 - Real.pi / (2 * Real.sqrt 3)) / 30 :=
  family_density_optimality.2.2.2.1

-- Inspect all declarations belonging to the imported project modules.
-- This includes helpers and certificate proofs as well as the main results.
open Lean in
set_option maxHeartbeats 20000000 in
run_cmd do
  let permitted := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`GlobalOptimality).isPrefixOf name || (`Achievability).isPrefixOf name then
      modules := modules + 1
      for ci in data.constants do
        if ci.isTheorem then theorems := theorems + 1
        declarations := declarations + 1
        for ax in ← collectAxioms ci.name do
          unless permitted.contains ax do
            throwError "Unexpected axiom {ax} in {ci.name} from {name}"
  unless modules > 0 && theorems > 0 do
    throwError "No project theorems found"
  logInfo m!"Axiom check passed for {declarations} declarations ({theorems} theorems) in {modules} project modules."
