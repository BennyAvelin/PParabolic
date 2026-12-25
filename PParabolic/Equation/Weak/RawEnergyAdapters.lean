/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.RawOpen
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import PParabolic.Equation.Operator.FluxLpContinuity
import Mathlib.Topology.Order.Compact
import PParabolic.Equation.Weak.WeakMinLimit
import PParabolic.Analysis.SmoothCompactCutoff
public import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Equation.Weak.ResidualSource
import PParabolic.Analysis.TestFunctions.CommonCompactMassLimit
public import PParabolic.Analysis.Exponent
public import Mathlib.MeasureTheory.Function.UniformIntegrable
import PParabolic.Analysis.ConjugateExponent
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import PParabolic.Equation.Operator.Euler.FluxCalculus
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Compactness.SigmaCompact
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Raw
end Wiener.LocalEnergy.Weak.Raw
namespace Wiener.LocalEnergy.Weak.Raw.HasEnergyOnOpen
end Wiener.LocalEnergy.Weak.Raw.HasEnergyOnOpen

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Weak
/-- Assuming `hu : Raw.HasEnergyOnOpen p U u G`, the designated physical
gradient defines a coherent spatial gradient. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.coherent {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G := by
  refine ⟨hu.2.1,?_⟩
  intro D hD a b hab hc hs
  have heq : closure (PParabolic.spaceTimeCylinder D a b) = closure D ×ˢ Icc a b := by
    rw [PParabolic.spaceTimeCylinder,closure_prod_eq,closure_Ioo hab.ne]
  have hDc : IsCompact (closure D) := by
    have hh := hc.image continuous_fst
    rw [heq,Set.fst_image_prod _ (nonempty_Icc.mpr hab.le)] at hh
    exact hh
  exact hu.2.2 D hD hDc a b hab (heq ▸ hs)
/-- Assuming `hu : Raw.HasEnergyOnOpen p U u G`, raw Sobolev membership gives
the Bochner interpretation. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.localBochnerSobolev {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) :
    PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U u := by
  refine ⟨hu.1,?_⟩
  intro D hD a b hab hc hs
  have hE := hu.coherent.2 D hD a b hab hc hs
  have hDbounded : Bornology.IsBounded D := by
    have heq : closure (PParabolic.spaceTimeCylinder D a b) = closure D ×ˢ Icc a b := by
      rw [PParabolic.spaceTimeCylinder,closure_prod_eq,closure_Ioo hab.ne]
    have hh := hc.image continuous_fst
    rw [heq,Set.fst_image_prod _ (nonempty_Icc.mpr hab.le)] at hh
    exact hh.isBounded.subset subset_closure
  exact (PParabolic.Equation.Internal.SobolevFoundations.local_profile_iff_energy p hD hDbounded a b u hE.value_memLp.aestronglyMeasurable).mpr
    ⟨G,hE⟩
/-- Integrability of every original signed weak test follows from raw energy alone. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.integrable_weakIntegrand {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) (φ : PParabolic.Analysis.smoothTestSubmodule U) :
    Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ) (volume.restrict U) := by
  obtain ⟨_,_,_,_,huniq⟩ := PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hU u hu.localBochnerSobolev
  exact ((huniq G hu.coherent.1 hu.coherent.2).2 φ φ.property.1 φ.property.2.1 φ.property.2.2).1
end Wiener.LocalEnergy.Weak
