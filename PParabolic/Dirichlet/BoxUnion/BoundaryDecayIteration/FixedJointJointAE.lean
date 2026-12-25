/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.LocalCylinder
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import Mathlib.Tactic
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.FixedJointAE
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
open Set MeasureTheory Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
open Classical

/-- Joint fixed-cylinder estimate with a jointly measurable representative. -/
alias _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_source_local_facts_fixed_joint_joint_ae := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_source_local_facts_fixed_joint_ae

/-- The almost-everywhere representative estimate follows from the joint
representative estimate. -/
alias _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_source_local_facts_fixed_joint_ae_joint_compat := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_source_local_facts_fixed_joint_joint_ae
end Wiener.Resolutivity.Dirichlet
