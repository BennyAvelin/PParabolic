/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Coefficient.Capacity.Characterization
public import PParabolic.Coefficient.Capacity.CompactPotential
public import PParabolic.Coefficient.Capacity.CompactPotentialCharacterization
public import PParabolic.Coefficient.Capacity.Cutoffs
public import PParabolic.Coefficient.Capacity.ExistsUniqueCompactPotential
public import PParabolic.Coefficient.Capacity.ExistsUniqueParabolicCapacity
public import PParabolic.Coefficient.Capacity.ParabolicCapacity
public import PParabolic.Coefficient.Capacity.ParabolicCapacityCharacterization
public import PParabolic.Coefficient.Capacity.Reference
public import PParabolic.Coefficient.Comparison.FittedCover
public import PParabolic.Coefficient.Comparison.FittedGeometry
public import PParabolic.Coefficient.Comparison.Localization
public import PParabolic.Coefficient.Comparison.StoppedCylinders
public import PParabolic.Coefficient.Comparison.StoppedLocalization
public import PParabolic.Coefficient.Comparison.StoppedSlab
public import PParabolic.Coefficient.Dirichlet.BoundaryData
public import PParabolic.Coefficient.Dirichlet.ContinuousData
public import PParabolic.Coefficient.Equation.EnergyPathReflection
public import PParabolic.Coefficient.Equation.EnergyPaths
public import PParabolic.Coefficient.Equation.Evolution
public import PParabolic.Coefficient.Equation.Levels
public import PParabolic.Coefficient.Equation.MixedSlab
public import PParabolic.Coefficient.Equation.Reaction
public import PParabolic.Coefficient.Equation.Riesz
public import PParabolic.Coefficient.Equation.Scaling
public import PParabolic.Coefficient.Equation.SlabEnergy
public import PParabolic.Coefficient.Equation.SourceRestriction
public import PParabolic.Coefficient.Equation.ZeroExtension
public import PParabolic.Coefficient.Foundations.AffineReference
public import PParabolic.Coefficient.Foundations.FieldExtension
public import PParabolic.Coefficient.Foundations.Geometry
public import PParabolic.Coefficient.Foundations.Obstacle
public import PParabolic.Coefficient.Foundations.Representatives
public import PParabolic.Coefficient.Foundations.ShiftedField
public import PParabolic.Coefficient.Foundations.WienerSeries
public import PParabolic.Coefficient.Obstacle.Approximation
public import PParabolic.Coefficient.Obstacle.BoundedLimit
public import PParabolic.Coefficient.Obstacle.FluxCompactness
public import PParabolic.Coefficient.Obstacle.LowerPoisson
public import PParabolic.Coefficient.Obstacle.Removal
public import PParabolic.Coefficient.Obstacle.Schwarz
public import PParabolic.Coefficient.Penalty.Approximation
public import PParabolic.Coefficient.Penalty.Basic
public import PParabolic.Coefficient.Penalty.Definitions
public import PParabolic.Coefficient.Penalty.ExteriorPropagation
public import PParabolic.Coefficient.Penalty.Limit
public import PParabolic.Coefficient.Penalty.RieszBounds
public import PParabolic.Coefficient.Reception.Approximation
public import PParabolic.Coefficient.Reception.OuterObstacles
public import PParabolic.Coefficient.Regularity.FamilyModulus
public import PParabolic.Coefficient.Regularity.InteriorModulus
public import PParabolic.Coefficient.Regularity.Lateral
public import PParabolic.Coefficient.Regularity.LocalEstimates
public import PParabolic.Coefficient.Regularity.SingularPositivity
public import PParabolic.Coefficient.Regularity.SingularReceiver
public import PParabolic.Coefficient.Resolutivity.Compactness
public import PParabolic.Coefficient.Resolutivity.CorrectionLimits
public import PParabolic.Coefficient.Resolutivity.Corrections
public import PParabolic.Coefficient.Resolutivity.Envelope
public import PParabolic.Coefficient.Resolutivity.Estimates
public import PParabolic.Coefficient.Resolutivity.Geometry
public import PParabolic.Coefficient.Resolutivity.IsResolutive
public import PParabolic.Coefficient.Resolutivity.IsResolutiveOfLocal
public import PParabolic.Coefficient.Resolutivity.Limits
public import PParabolic.Coefficient.Resolutivity.Perron
public import PParabolic.Coefficient.Resolutivity.Solve
public import PParabolic.Coefficient.Vocabulary
public import PParabolic.Coefficient.WholeSpace.Basic
public import PParabolic.Coefficient.WholeSpace.Bounds
public import PParabolic.Coefficient.WholeSpace.Exhaustion
public import PParabolic.Coefficient.WholeSpace.ExhaustionProofs
public import PParabolic.Coefficient.WholeSpace.Flux
public import PParabolic.Coefficient.WholeSpace.Geometry
public import PParabolic.Coefficient.WholeSpace.Growth
public import PParabolic.Coefficient.WholeSpace.Identification
public import PParabolic.Coefficient.WholeSpace.Neighborhoods
public import PParabolic.Coefficient.WholeSpace.Restoration
public import PParabolic.Coefficient.Wiener.Assembly
public import PParabolic.Coefficient.Wiener.Condensers.IntrinsicCapacityData
public import PParabolic.Coefficient.Wiener.Condensers.ReceivingRadius
public import PParabolic.Coefficient.Wiener.Condensers.ReceivingSliceData
public import PParabolic.Coefficient.Wiener.Condensers.ReceivingUnionData
public import PParabolic.Coefficient.Wiener.Criterion.WienerCriterion
public import PParabolic.Coefficient.Wiener.Criterion.WienerCriterionCapacityDifference
public import PParabolic.Coefficient.Wiener.Criterion.WienerCriterionIntrinsic
public import PParabolic.Coefficient.Wiener.Definitions
public import PParabolic.Coefficient.Wiener.Interior
public import PParabolic.Coefficient.Wiener.IntrinsicWitness
public import PParabolic.Coefficient.Wiener.Necessity
public import PParabolic.Coefficient.Wiener.Series
public import PParabolic.Coefficient.Wiener.SharedWitness
public import PParabolic.Coefficient.Wiener.Singular.Definitions
public import PParabolic.Coefficient.Wiener.Singular.Excess
public import PParabolic.Coefficient.Wiener.Singular.Iteration
public import PParabolic.Coefficient.Wiener.Singular.Obstacles
public import PParabolic.Coefficient.Wiener.Singular.Perron
public import PParabolic.Coefficient.Wiener.Singular.Scales
public import PParabolic.Coefficient.Wiener.Singular.Trials
public import PParabolic.Coefficient.Wiener.Singular.Upper
public import PParabolic.Coefficient.Wiener.SliceTransfer
public import PParabolic.Coefficient.Wiener.SourceObjects
public import PParabolic.Coefficient.Wiener.Statements
public import PParabolic.Coefficient.Wiener.Structural
public import PParabolic.Coefficient.Wiener.Sufficiency.Difference
public import PParabolic.Coefficient.Wiener.Sufficiency.DifferenceProofs
public import PParabolic.Coefficient.Wiener.Sufficiency.Interpolation
public import PParabolic.Coefficient.Wiener.Sufficiency.Perron
public import PParabolic.Coefficient.Wiener.Sufficiency.PerronCompetitor
public import PParabolic.Coefficient.Wiener.Sufficiency.Saturation
public import PParabolic.Coefficient.Wiener.Sufficiency.Selection
public import PParabolic.Coefficient.Wiener.Sufficiency.SelectionProofs
public import PParabolic.Coefficient.Wiener.Sufficiency.Upper
public import PParabolic.Coefficient.Wiener.Terms
public import PParabolic.Coefficient.Wiener.Terms.CapacityDifferenceWienerTerm
public import PParabolic.Coefficient.Wiener.Terms.DivergesWienerSeries
public import PParabolic.Coefficient.Wiener.Terms.IntrinsicWienerTerm
public import PParabolic.Coefficient.Wiener.Terms.PotentialWienerTerm

/-! # Measurable coefficients

This module aggregates the measurable-coefficient development for parabolic equations,
including the Wiener criterion and resolutivity.
-/
