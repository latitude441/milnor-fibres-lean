/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorSteps.TurnCongr
import MilnorFibres.ShortProofs.WallFunctions
import Library.MilnorSteps.FacetBasis
import Library.MilnorTools.PeriodOdd
import MilnorFibres.ShortProofs.Criterion
import MilnorFibres.ShortProofs.EvenMap
import MilnorFibres.ShortProofs.Degrees
import MilnorFibres.ShortProofs.RootSets
import MilnorFibres.ShortProofs.HalfPlanes
import MilnorFibres.ShortProofs.Folding
import MilnorFibres.ShortProofs.WindowStars
import MilnorFibres.ShortProofs.FlatCoordinates
import MilnorFibres.ShortProofs.BaseComplements
import MilnorFibres.ShortProofs.BaseLoops
import MilnorFibres.ShortProofs.PeriodMap
import MilnorFibres.ShortProofs.LoopProjection
import Library.MilnorSteps.LemHBall
import Library.MilnorSteps.LemHPz
import Library.MilnorSteps.CKApply
import Library.MilnorSteps.DimTwo
import Library.MilnorSteps.EvenRetraction
import Library.MilnorSteps.EvenPeriodRetraction
import MilnorFibres.ShortProofs.EvenLevels
import Library.MilnorSteps.ParkingSystem
import Library.MilnorSteps.ConjugationActions
import Library.MilnorSteps.RealLevelSets
import MilnorFibres.ShortProofs.ConjugationExamples
import Library.MilnorSteps.MainLevels
import Library.MilnorSteps.OddLevels
import Library.MilnorSteps.StageLemma
import Library.MilnorSteps.FixedPlanes
import MilnorFibres.ShortProofs.PlaneOrbits
import Library.MilnorSteps.TwoFreeSummands
import Library.MilnorSteps.CancelLemma
import MilnorFibres.ShortProofs.HighStages
import MilnorFibres.ShortProofs.SingularPoints
import MilnorFibres.ShortProofs.InvariantForms
import MilnorFibres.ShortProofs.Diagrams
import Library.MilnorSteps.OddPositiveSigma
import Library.MilnorSteps.OddRetraction
import MilnorFibres.ShortProofs.FlatIntegrals
import Library.MilnorSteps.PowEqZeroIffOfPos
import Library.MilnorSteps.MemPiSetOfPiA
import Library.MilnorSteps.PeriodBounds
import Library.MilnorSteps.ResSingle
import Library.MilnorSteps.UpComplNull
import Library.MilnorSteps.SquareLemma
import Library.MilnorSteps.PositiveCore
import MilnorFibres.ShortProofs.FoldingExamples
import MilnorFibres.ShortProofs.MainTheorem
import MilnorFibres.ShortProofs.EvenLevelsTheorem
import MilnorFibres.ShortProofs.RankTwoComplex
import MilnorFibres.ShortProofs.RankTwoForm
import MilnorFibres.ShortProofs.EulerFibre
import MilnorFibres.ShortProofs.RankTwoQuotient
import MilnorFibres.ShortProofs.RankTwoGraph
import MilnorFibres.ShortProofs.RankTwoDiscs
import MilnorFibres.ShortProofs.RankTwoEven
import MilnorFibres.ShortProofs.GenusOfSurface
import MilnorFibres.ShortProofs.Fan
import Library.MilnorTools.ColOmOther
import MilnorFibres.ShortProofs.RankOne
import MilnorFibres.ShortProofs.Sectors
import MilnorFibres.ShortProofs.GoodForms
import MilnorFibres.ShortProofs.Gradients
import MilnorFibres.ShortProofs.FiniteType
import MilnorFibres.ShortProofs.PeriodExistence
import MilnorFibres.ShortProofs.RealLocus
import MilnorFibres.ShortProofs.PeriodCone
import MilnorFibres.ShortProofs.Existence
import MilnorFibres.ShortProofs.ClassicalForms
import MilnorFibres.ShortProofs.IntegralPhase
import MilnorFibres.ShortProofs.QuotientByW
import MilnorFibres.ShortProofs.QuotientFibre
import MilnorFibres.ShortProofs.ClusterCount
import MilnorFibres.ShortProofs.SpheresAndClusters
import Library.MilnorLevels.ReflectionFibres
import Library.MilnorLevels.LevelOneFree
import MilnorFibres.ShortProofs.LevelOneRankTwo
import MilnorFibres.ShortProofs.LevelOneSteps
import MilnorFibres.ShortProofs.LevelOneFan
import MilnorFibres.ShortProofs.PuncturedSurface
import Library.MilnorLevels.ShapeFibres
import Library.MilnorLevels.KeptFacets
import MilnorFibres.ShortProofs.TrivialActions
import Library.MilnorLevels.FixedSetDiagram
import Library.MilnorLevels.FibreDiagram
import Library.MilnorLevels.ParabolicShapes
import MilnorFibres.ShortProofs.ShapesOfSThree
import MilnorFibres.ShortProofs.SphereQuotient
import Library.MilnorSteps.FanSigns
import Library.MilnorSteps.LinkedFan
import Library.MilnorSteps.FanFacts
import MilnorFibres.ShortProofs.PeriodAppendix
import MilnorFibres.ShortProofs.StarProjection
import MilnorFibres.ShortProofs.FlatMap
import MilnorFibres.ShortProofs.RankTwoFlat
import MilnorFibres.ShortProofs.TypeATwo
import MilnorFibres.ShortProofs.ProductOfReflections
import MilnorFibres.ShortProofs.SThreeFixed
import MilnorFibres.ShortProofs.SThreeAnnulus
import MilnorFibres.ShortProofs.InverseBranches
import MilnorFibres.ShortProofs.PeriodicPoints
import MilnorFibres.ShortProofs.FixedCounts
import MilnorFibres.ShortProofs.PeriodicPointsSigns
import MilnorFibres.ShortProofs.PeriodicCountsSigns
import MilnorFibres.ShortProofs.SmallDimensions
import MilnorFibres.ShortProofs.EffectiveQuotient
import MilnorFibres.ShortProofs.OddUniform
import MilnorFibres.ShortProofs.PeriodStages
import MilnorFibres.ShortProofs.ShapeQuotientSphere
import MilnorFibres.ShortProofs.LevelOnePlaces
import MilnorFibres.ShortProofs.FibreByInvariants
import MilnorFibres.ShortProofs.FacetDescriptions
import MilnorFibres.ShortProofs.ClosedSurface
import MilnorFibres.ShortProofs.ShearProduct
import MilnorFibres.ShortProofs.FixedSetMaps
import MilnorFibres.ShortProofs.RealQuadric
import MilnorFibres.ShortProofs.Integrable
import MilnorFibres.ShortProofs.RankOneMap
import MilnorFibres.ShortProofs.FixedLine
import MilnorFibres.ShortProofs.PiSymmetry
import MilnorFibres.ShortProofs.MarkedFaceText
import MilnorFibres.ShortProofs.GraphQuotient
import MilnorFibres.ShortProofs.PlaneGraph
import MilnorFibres.ShortProofs.PlaneFaces
import MilnorFibres.ShortProofs.Translations
import MilnorFibres.ShortProofs.SphereComplex
import MilnorFibres.ShortProofs.FlatVectors
import MilnorFibres.ShortProofs.FixedSetLine
import MilnorFibres.ShortProofs.ConeSeparation
import MilnorFibres.ShortProofs.IterateRetraction
import MilnorFibres.ShortProofs.ProjectiveComplement
import MilnorFibres.ShortProofs.EvenDiscFaces
import MilnorFibres.ShortProofs.FixedShapes
import MilnorFibres.ShortProofs.IterateComplex
import MilnorFibres.ShortProofs.RotationQuotient
import MilnorFibres.ShortProofs.TwoTerm
import MilnorFibres.ShortProofs.UniqueLift
import MilnorFibres.ShortProofs.ChainsInFamily
import MilnorFibres.ShortProofs.EvenMapRemarks
import MilnorFibres.ShortProofs.TypeAMap
import MilnorFibres.ShortProofs.KeptExample
import MilnorFibres.ShortProofs.ShearMirrors
import MilnorFibres.ShortProofs.FlatScaling
import MilnorFibres.ShortProofs.StageEmbedding
import MilnorFibres.ShortProofs.LineFibre
import MilnorFibres.ShortProofs.FlatSymmetries
import MilnorFibres.ShortProofs.ChartContinuation
import MilnorFibres.ShortProofs.CoxeterSphere
import MilnorFibres.ShortProofs.CriterionPrinted
import MilnorFibres.ShortProofs.SmallFacts
import MilnorFibres.ShortProofs.RankOneFlat
import MilnorFibres.ShortProofs.EvenConj
import MilnorFibres.ShortProofs.ReversibleFamilies
import MilnorFibres.ShortProofs.IteratesJoint
import MilnorFibres.ShortProofs.ClosedSubgroups
import MilnorFibres.ShortProofs.OddFormula
import MilnorFibres.ShortProofs.AreaSteps
import MilnorFibres.ShortProofs.PositiveFormTest
import MilnorFibres.ShortProofs.FreeSummands
import MilnorFibres.ShortProofs.CellCount
import MilnorFibres.ShortProofs.QuadricCotangent
import MilnorFibres.ShortProofs.RealHypersurface
import MilnorFibres.ShortProofs.RealGoodForms
import MilnorFibres.ShortProofs.NoSymmetricForm
import MilnorFibres.ShortProofs.LocalSystem
import MilnorFibres.ShortProofs.CrassMap
import MilnorFibres.ShortProofs.PreimageOfSphere
import MilnorFibres.ShortProofs.PlaneGraphQuotient
import MilnorFibres.ShortProofs.CoefficientForms
import MilnorFibres.ShortProofs.HeightGraph
import MilnorFibres.ShortProofs.CountsForSThree
import MilnorFibres.ShortProofs.GradientMap
import MilnorFibres.ShortProofs.PlaceLink
import MilnorFibres.ShortProofs.ParkingRemark
import MilnorFibres.ShortProofs.OnePolytope
import MilnorFibres.ShortProofs.BranchSeries
import MilnorFibres.ShortProofs.QuotedCycles
import MilnorFibres.ShortProofs.EmbeddedRetract
import MilnorFibres.ShortProofs.RotationArcs
import MilnorFibres.ShortProofs.SignRule
import MilnorFibres.ShortProofs.PeriodAllLevels
import MilnorFibres.ShortProofs.LevelOneTypes
import MilnorFibres.ShortProofs.LevelOneIdentity
import MilnorFibres.ShortProofs.AppendixAllLevels
import MilnorFibres.ShortProofs.RealFlatFunctions
import MilnorFibres.ShortProofs.RetractAllLevels
import MilnorFibres.ShortProofs.EvenEveryForm
import MilnorFibres.ShortProofs.FanFactsAllLevels
import MilnorFibres.ShortProofs.LinkedFanAllLevels
import MilnorFibres.ShortProofs.NearPosAllLevels
import MilnorFibres.ShortProofs.RotationAllLevels
import MilnorFibres.ShortProofs.OddFormulaAllLevels
import MilnorFibres.ShortProofs.TwoTermAllLevels
import MilnorFibres.ShortProofs.LinkedLifts
import MilnorFibres.ShortProofs.SymmetriesAllLevels
import AuditExtra.Solution
import AuditExtra.SolutionFaces

/-!
# The listed statements of the paper

This file imports the modules with the theorems that `CLAIMS.tsv` names, and it has no theorem of its own. The number in the paper and the Lean names:

  1.1: MilnorFibres.AuditSolution.printed_1_1, MilnorFibres.AuditSolution.theorem_1_1, MilnorFibres.AuditSolution.theorem_1_1_colouring, MilnorFibres.MainTheorem.main, PLUF.odd_level, MilnorFibres.OddUniform.uniform
  1.1 (after): MilnorFibres.FixedSetMaps.main_fixed, MilnorFibres.FixedSetMaps.fixed_sets
  1.2: MilnorFibres.AuditSolution.theorem_1_2, MilnorFibres.EvenLevels.even_levels, PLDIH.dihev
  1.2 (after): MilnorFibres.RealQuadric.least_degree, MilnorFibres.RealQuadric.sphere_retract, MilnorFibres.SphereComplex.sphere_complex, MilnorFibres.CoxeterSphere.coxeter_sphere
  1.2 (after): MilnorFibres.EvenEveryForm.even_every_form, LV1.RetractLevelOne.retract_families
  1.3: MilnorFibres.RankTwoComplex.complex_graph, MilnorFibres.RankTwoForm.form_and_types, MilnorFibres.RankTwoEuler.euler_48, MilnorFibres.RankTwoQuotient.quotient_picture, MilnorFibres.RankTwoGraph.graph, MilnorFibres.RankTwoDiscs.discs, MilnorFibres.RankTwoEven.even_picture, MilnorFibres.GenusOfSurface.genus_twentyone, MilnorFibres.ClosedSurface.closed_surface, MilnorFibres.ClosedSurface.smooth_curve, MilnorFibres.PlaceLink.place_link, MilnorFibres.PlaceLink.complex_counts, MilnorFibres.TypeATwo.isRefl_iff, MilnorFibres.PlaneCurveHomology.curve_homology, MilnorFibres.AuditSolution.homology_of_curve
  2.1: MilnorFibres.LevelOneFan.fan_level, MilnorFibres.Fan.fan, FUSSPL.unitProof_FUSSPL
  Section 2.2: MilnorFibres.FacetDescriptions.described
  Section 2.2: MilnorFibres.SmallFacts.cluster_card, MilnorFibres.SmallFacts.coordinates
  2.2: MilnorFibres.Fan.fixcomplex, MilnorFibres.LevelOneFan.fixed_level_one
  2.3: MilnorFibres.RankOne.rank_one
  2.4: MilnorFibres.Sectors.good_form
  2.5: MilnorFibres.GoodForms.restrict
  2.6: MilnorFibres.Sectors.pencil
  2.7: MilnorFibres.Gradients.good_diffeo, MilnorFibres.Gradients.fix_crit, MilnorFibres.Gradients.gradient_remark, MilnorFibres.GradientMap.gradient_map
  2.8: MilnorFibres.GoodForms.wedge, MilnorFibres.GoodForms.wedge_fix
  2.9: MilnorFibres.GoodForms.complex_group
  2.10: MilnorFibres.GoodForms.halfspace, MilnorFibres.FiniteType.level_cw
  3.1: MilnorFibres.Sectors.sector
  Section 3.1: MilnorFibres.Integrable.integrable, MilnorFibres.Integrable.scalar_on_component, MilnorFibres.Integrable.commutes, MilnorFibres.Integrable.sum_projections, MilnorFibres.Integrable.flat_function, MilnorFibres.Integrable.homogeneous, MilnorFibres.FlatVectors.flat_iff, MilnorFibres.FlatVectors.flat_solution, BOUNDM.of_flat, PLZ5.euler_at, PLZ5.sol_one, MilnorFibres.FlatScaling.scaling, MilnorFibres.FlatScaling.branch_ex, MilnorFibres.RankOneFlat.rank_one_flat, MilnorFibres.LocalSystem.local_system
  3.2: Z3Wall.lem_wall, MilnorFibres.PeriodExistence.real_form
  3.3: MilnorFibres.Sectors.sig_sector
  3.4: MilnorFibres.RealLocus.sig_closed_stable
  3.5: K1.Z3Per.thm_period, Z3Per.thm_period, MPO.period, MilnorFibres.PeriodExistence.period_map
  3.6: MilnorFibres.PeriodCone.period_cone, LV1.MilnorFibres.PeriodCone.period_cone
  3.7: MilnorFibres.PeriodCone.period_cone, LV1.MilnorFibres.PeriodCone.period_cone
  3.7: K1.LevelOneForms.cone_sig
  4.1: MilnorFibres.CriterionPrinted.criterion_printed, MilnorFibres.CriterionPrinted.criterion_all, LV1.MilnorFibres.CriterionPrinted.criterion_printed, LV1.MilnorFibres.CriterionPrinted.criterion_all
  Section 4.1: MILROT.arc, MILROT.circ, CONESEP.separation, CONESEP.fp_rot, CONESEP.rot_split, CONESEP.two_term, MilnorFibres.RotationAllLevels.arc_all, MilnorFibres.RotationAllLevels.circ_all, MilnorFibres.RotationAllLevels.separation_all, MilnorFibres.RotationAllLevels.first_part_all, MilnorFibres.RotationArcs.arc, MilnorFibres.TwoTermAllLevels.two_term_all, MilnorFibres.TwoTermAllLevels.stable_all
  4.2: MilnorFibres.GoodForms.retract, LV1.MilnorFibres.GoodForms.retract
  4.3: MilnorFibres.GoodForms.hopf
  4.4: MilnorFibres.GoodForms.near_all, MilnorFibres.GoodForms.near_pos, MilnorFibres.NearPosAllLevels.near_pos_all
  5.1: MilnorFibres.Existence.exists_good
  5.2: MilnorFibres.Existence.singular_polynomials
  5.3: MilnorFibres.ClassicalForms.classical_forms
  6.1: MilnorFibres.EvenMap.qmap_new
  6.2: Z2EVEN.even, Z3EvPer.even_period, MilnorFibres.PeriodExistence.even_exists
  6.3: MilnorFibres.EvenLevels.retraction_fixed
  6.4: QLINK.unitProof_QLINK, QLINK.iso_iff_reduced, MilnorFibres.EvenLevels.two_sets, MilnorFibres.PeriodicPoints.periodic_points, MilnorFibres.ParkingRemark.gradient_can_fail, MilnorFibres.ParkingRemark.mirrors_and_complex
  6.5: MilnorFibres.EvenLevels.rank_one_level_two, MilnorFibres.EvenLevels.rank_one_level_one, MilnorFibres.EvenLevels.monodromy_odd
  6.6: PLDIH.dihall, MilnorFibres.PeriodExistence.conj_exists, MilnorFibres.PeriodStages.stages
  6.6 (after): MilnorFibres.RankOneMap.rank_one_map, MilnorFibres.RankOneMap.rank_one, MilnorFibres.EvenConj.even_conj
  6.7: MilnorFibres.ConjugationExamples.real_level_sets, MilnorFibres.ConjugationExamples.even_example, MilnorFibres.ConjugationExamples.odd_example, PLDIH.dihev
  6.8: MilnorFibres.PeriodicPoints.periodic_points_printed, MilnorFibres.PeriodicPoints.periodic_points
  6.9: MilnorFibres.EvenMapRemarks.projective_map, MilnorFibres.EvenMapRemarks.iterate_euler, MilnorFibres.TypeAMap.type_a, MilnorFibres.CrassMap.crass_map, MilnorFibres.QuotedCycles.cycles, MilnorFibres.QuotedCycles.induced_pcf, MilnorFibres.QuotedCycles.postcrit_eq, MilnorFibres.QuotedCycles.lift_periodic
  6.10: MilnorFibres.EvenMapRemarks.line, MilnorFibres.EvenMapRemarks.quasi_invariant
  6.11: MilnorFibres.PeriodicPoints.subgroup_counts_printed, MilnorFibres.PeriodicPoints.subgroup_counts
  6.12 (before): MilnorFibres.ReversibleFamilies.family_regular, MilnorFibres.ReversibleFamilies.sigma_family
  6.12: ITRETRACT.gen_lift, ITRETRACT.Fam.lift, ITRETRACT.family_lift_unique
  6.13: ITRETRACT.iterates
  6.13 (after): MilnorFibres.IterateComplex.iterate_complex, MilnorFibres.IteratesJoint.iterates_joint, MilnorFibres.PreimageOfSphere.preimage_one, MilnorFibres.PeriodicPoints.periodic_points
  7.1: PLZ1M.main_thm, PLUF.odd_level, MilnorFibres.OddUniform.odd_uniform
  7.2: Z3Stage.lem_stages
  Section 7.1: MilnorFibres.FixedLine.cone_meets, MilnorFibres.FixedLine.scalars, MilnorFibres.FixedLine.line, MilnorFibres.FixedSetLine.fixed_rays, MilnorFibres.FixedSetLine.fixed_line, MilnorFibres.PlaneGraph.cpf_ray, MilnorFibres.PlaneGraph.sd_inj, MilnorFibres.PlaneGraph.sd_surj, MilnorFibres.StageEmbedding.embedding, MilnorFibres.StageEmbedding.fixed_subcomplexes, MilnorFibres.LineFibre.line_stage, MilnorFibres.ClosedSubgroups.closed_subgroups
  Section 7.2: MilnorFibres.PlaneGraph.plane_graph, MilnorFibres.PlaneGraph.graph_quot, MilnorFibres.PlaneGraph.face_card, MilnorFibres.PlaneGraph.face_disc, MilnorFibres.PeriodExistence.onezero_exists, MilnorFibres.EvenDiscFaces.face_disc_even, MilnorFibres.EvenDiscFaces.face_disc_even_exists, MilnorFibres.PlaneGraphQuotient.lines_quotient, MilnorFibres.FixedLine.scalars, MilnorFibres.PlaneGraph.schoenflies_faces, MilnorFibres.AuditSolution.faces_of_graphs
  7.3: Z3Planes.lem_onezero, MilnorFibres.PeriodExistence.onezero_exists, MilnorFibres.PeriodStages.stages
  7.4: Z3Planes.lem_special, MilnorFibres.PeriodExistence.special_exists, MilnorFibres.PeriodStages.stages
  7.5: Z3Planes.prop_plane
  7.6: Z3Planes.lem_planestage, MilnorFibres.PeriodExistence.planestage_exists, MilnorFibres.PeriodStages.stages
  7.7: MilnorFibres.PlaneOrbits.plane_orbits
  7.8: PLZ4.straighten
  7.9: PLUNI.cancel_target
  7.10: MilnorFibres.HighStages.high_stage
  7.11: MilnorFibres.HighStages.local_summand
  7.12: MilnorFibres.SingularPoints.make_a3
  7.13: MilnorFibres.Degrees.degrees
  7.14: MilnorFibres.InvariantForms.irreducible_form
  Section 7.5: CRGFIB.basic_zero
  7.15: MilnorFibres.InvariantForms.invariant_form
  7.16: MilnorFibres.RootSets.rootset
  7.17: MilnorFibres.Diagrams.fourcases
  8.1: K1.LevelOneForms.form_ex, PLZ1S.oddpos_sig, MilnorFibres.PeriodExistence.oddpos_exists
  8.1 (after): MilnorFibres.OddFormula.odd_formula, MilnorFibres.OddFormulaAllLevels.odd_formula_all, MilnorFibres.OddFormulaAllLevels.level_one_formula
  8.2: PLF5.unit_sdrodd, LV1.RetractLevelOne.retract_families
  8.3: MilnorFibres.FlatIntegrals.integrals_A, MilnorFibres.FlatIntegrals.integrals_D, MilnorFibres.FlatIntegrals.integrals_loop
  8.4: PLZ1.PiSet
  Section 8.1: MilnorFibres.PiSymmetry.scale, MilnorFibres.PiSymmetry.pi_scale, MilnorFibres.PiSymmetry.pi_signed
  8.5: PLZ1.PiSet_isClosed
  8.6: PLZ1S.per_sig, PLZ1.per, MilnorFibres.PeriodExistence.phases_exist, MilnorFibres.IntegralPhase.integral_phases, MilnorFibres.IntegralPhase.integral_phase
  Section 8.2: MilnorFibres.AreaSteps.coefficients, MilnorFibres.CoefficientForms.coefficient_forms, MilnorFibres.BranchSeries.branch_infty, MilnorFibres.BranchSeries.branch_zero, MilnorFibres.BranchSeries.pole_orders, PLZ1.ends_infty, PLZ1.ends_zero
  Section 8.2: MilnorFibres.PiSymmetry.residues_real
  8.7: PLZ1.lemA0
  Section 8.2: MilnorFibres.AreaSteps.height, MilnorFibres.HeightGraph.height_graph
  8.8: MilnorFibres.HalfPlanes.half_new
  8.9: PLZ1.area
  8.10: PLZ1.square
  8.11: PLZ1.core
  8.12: MilnorFibres.Folding.fold_new, MilnorFibres.Folding.sigma_new
  8.13: MilnorFibres.FoldingExamples.fold_exceptional
  9.1: MilnorFibres.QuotientByW.quotient_equivalence, MilnorFibres.QuotientByW.face_translate, MilnorFibres.QuotientByW.complex_mod_W, MilnorFibres.QuotientFibre.fibre_mod_W, MilnorFibres.QuotientFibre.number_of_spheres, MilnorFibres.QuotientFibre.product_eq, MilnorFibres.QuotientFibre.degrees_symmetric, MilnorFibres.ClusterCount.number_of_lower_clusters, MilnorFibres.ClusterCount.number_of_clusters, MilnorFibres.SpheresAndClusters.spheres_are_clusters, MilnorFibres.SpheresAndClusters.matrix_group, MilnorFibres.FibreByInvariants.fibre_quotient, PROJQ.projective_complement, PROJQ.homeo, PROJQ.rotation_quotient, PROJQ.complement_equivalence, PROJQ.example_s3
  9.2: PLZ4.prop_crg, PLZ4.prop_crg_irr
  9.3: MilnorFibres.LevelOneFree.level_one, MilnorFibres.LevelOneRankTwo.level_one_positive, MilnorFibres.LevelOneSteps.rank_two_steps, MilnorFibres.LevelOneFan.good_level_one, MilnorFibres.LevelOneFan.fan_level, MilnorFibres.LevelOneFan.fixed_level_one, MilnorFibres.PuncturedSurface.good_forms_level_one, MilnorFibres.LevelOnePlaces.places, MilnorFibres.EmbeddedRetract.embedded_retract, MilnorFibres.EmbeddedRetract.rank_two, MilnorFibres.EmbeddedRetract.first_part, MilnorFibres.RotationArcs.self_cone, MilnorFibres.RotationArcs.arc
  9.4: LVONEID.no_form
  9.5: K1.LevelOneForms.level_one_types
  10.1: CONN.main, CONN.all_levels
  10.1 (after): MilnorFibres.TrivialActions.minus_one_fixes
  10.2: CONN.subgroup_diagram, CONN.nodes, CONN.Small.marked_small, CONN.Small.Family.marked_three
  10.2 (after): CONN.fibre_diagram, CONN.Small.fixed_shapes
  10.2 (after): MilnorFibres.MarkedFaceText.second_face, MilnorFibres.MarkedFaceText.second_face_one, MilnorFibres.MarkedFaceText.res_comp
  10.3: CONN.parabolic, CONN.Small.parabolic_small
  10.3 (after): MilnorFibres.TrivialActions.parabolic_trivial
  10.4: MilnorFibres.TypeATwo.example_shapes, MilnorFibres.SphereQuotient.annulus_over_sphere, MilnorFibres.PuncturedSurface.surface, MilnorFibres.GenusOfSurface.genus_twentyone, MilnorFibres.ShapeQuotientSphere.shape_quotient, MilnorFibres.ClosedSurface.closed_surface, MilnorFibres.OnePolytope.one_polytope, MilnorFibres.TypeATwo.isRefl_iff, MilnorFibres.TypeATwo.rf_rf, MilnorFibres.TypeATwo.product_of_two_reflections, MilnorFibres.TypeATwo.fix_type
  10.5: CONN.kept
  10.5 (after): MilnorFibres.MarkedFaceText.lift_quotient, MilnorFibres.MarkedFaceText.lift_action
  10.6: CONN.Quot4.effective_quotient, MilnorFibres.KeptExample.example_c4
  Section 11 (1): MilnorFibres.PositiveFormTest.positive_form_iff
  Section 11 (5): MilnorFibres.FreeSummands.character_bound
  Section 11 (7): MilnorFibres.CellCount.cells, MilnorFibres.CountsForSThree.counts, MilnorFibres.PlaceLink.complex_counts, MilnorFibres.RankTwoFlat.flat_eq
  Section 11 (8): MilnorFibres.QuadricCotangent.quadric_cotangent
  Section 11 (9): MilnorFibres.RealGoodForms.good_forms_hypersurface, MilnorFibres.RealHypersurface.hypersurface
  Section 11 (11): MilnorFibres.NoSymmetricForm.no_symmetric_form
  A.0 (signs): PLZ5.sign_rules, PLZ5.pair_gamma, PLZ5.compat_iff, PLZ5.window_independent, PLZ5.root_clock, PLZ5.positive_times, PLZ5.positive_times_shifted
  A.0 (F1): PLZ5.linked_fan, MilnorFibres.LinkedFanAllLevels.linked_fan_all, MilnorFibres.LinkedLifts.linked_lifts
  A.0 (F2): PLZ5.linked_matrices, MilnorFibres.FanFactsAllLevels.linked_matrices_all
  A.0 (F3): PLZ5.next_complement, MilnorFibres.FacetDescriptions.next_facet, SignRule.next_facet, MilnorFibres.FanFactsAllLevels.next_complement_all
  A.0 (F4): SignRule.linked_flip, SignRule.sign_rule, PLZ5.linked_flip
  A.2: SignRule.wall_place
  A.3: SignRule.coefficient_sign
  A.0 (F4): SignRule.near_next
  A.4: SignRule.kernel
  A.1: MilnorFibres.PeriodAppendix.normal_coordinate
  A.5: MilnorFibres.PeriodAppendix.local_fans, AllLevels.local_fans
  A.6: MilnorFibres.WindowStars.star_new, MilnorFibres.PeriodAppendix.star_lemma
  A.7: MilnorFibres.SmallFacts.cluster_card, VIII11M.card_le
  A.8: MilnorFibres.PeriodAppendix.wall_roots, AllLevels.wall_roots
  A.9: MilnorFibres.PeriodAppendix.mirror_criterion, AllLevels.mirror_criterion
  A.10: MilnorFibres.FlatCoordinates.flatchart_new, MilnorFibres.PeriodAppendix.flat_chart, AllLevels.flat_chart, LV1.MilnorFibres.FlatCoordinates.flatchart_new
  Section A.6: MilnorFibres.ShearProduct.shear_product, MilnorFibres.Translations.translations, MilnorFibres.ShearMirrors.shears_keep, MilnorFibres.ShearMirrors.rotation_group, MilnorFibres.FlatSymmetries.translation_affine, MilnorFibres.FlatSymmetries.rotation_continued, MilnorFibres.ChartContinuation.continued_chart, MilnorFibres.SymmetriesAllLevels.shear_product_all, MilnorFibres.SymmetriesAllLevels.shears_keep_all, MilnorFibres.SymmetriesAllLevels.rotation_group_all, MilnorFibres.SymmetriesAllLevels.rotation_continued_all, MilnorFibres.SymmetriesAllLevels.continued_chart_all, MilnorFibres.SymmetriesAllLevels.translations_all, MilnorFibres.SymmetriesAllLevels.translation_affine_all
  A.11: MilnorFibres.PeriodAppendix.tilt_flat, AllLevels.tilt_flat
  A.12: MilnorFibres.BaseComplements.base_new, MilnorFibres.PeriodAppendix.base_complements
  A.13: MilnorFibres.BaseLoops.full_loops_new, MilnorFibres.BaseLoops.full_c_new, MilnorFibres.BaseLoops.qc_path_new, MilnorFibres.BaseLoops.loopO_new, MilnorFibres.BaseLoops.loop_mono_new, MilnorFibres.BaseLoops.hf_dj_new, MilnorFibres.PeriodAppendix.full_period_map, RealForms.full_period_map_real, AllLevels.full_period_map, LV1.MilnorFibres.BaseLoops.full_loops_new, LV1.MilnorFibres.BaseLoops.full_c_new, LV1.MilnorFibres.BaseLoops.qc_path_new, LV1.MilnorFibres.BaseLoops.loopO_new, LV1.MilnorFibres.BaseLoops.loop_mono_new
  A.14: MilnorFibres.LoopProjection.proj_full_new, MilnorFibres.LoopProjection.projW_new, MilnorFibres.LoopProjection.loops_exist_new, PLZ5.vertex_projection, LV1.MilnorFibres.LoopProjection.proj_full_new, LV1.MilnorFibres.LoopProjection.projW_new, LV1.MilnorFibres.LoopProjection.loops_exist_new, LV1.PLZ5.vertex_projection
  A.15: PLZ5.lem_h_ball, PLZ5.lem_h, PLZ5.height_function, LV1.PLZ5.lem_h_ball, LV1.PLZ5.lem_h, LV1.PLZ5.height_function
  A.16: PLZ5.mfd, MilnorFibres.PeriodAppendix.complex_structure, AllLevels.complex_structure, LV1.PLZ5.mfd
  A.17: PLZ5.Pk, MilnorFibres.PeriodAppendix.quotient_projective, AllLevels.quotient_projective, LV1.PLZ5.Pk

`CORRESPONDENCE.md` has the printed text of each statement and the differences.
-/
