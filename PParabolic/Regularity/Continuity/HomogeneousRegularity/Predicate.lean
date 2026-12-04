/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Singular.RawOscillationSource
public import PParabolic.Regularity.Degenerate.GeneralPositiveSetExpansion
public import PParabolic.Regularity.Degenerate.InitialTraceQuarterExpansion
public import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
public import PParabolic.Regularity.Continuity.LocalSourceBounds
public import PParabolic.Equation.Weak.Trace.LocalPath
public import PParabolic.FunctionSpaces.TimeDependent.StandardAnalysis
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.IsWeakSolutionOn
end Wiener.LocalEnergy.Weak.IsWeakSolutionOn
namespace Wiener.LocalEnergy.Weak.Raw
end Wiener.LocalEnergy.Weak.Raw

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Weak

/-- Literal homogeneous equation with the original measurable value/gradient pair. -/
@[expose] def _root_.PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) : Prop :=
  PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G ∧
  ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
    Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ) (volume.restrict U) ∧
    (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z ∂volume.restrict U) = 0

/-- No continuity, energy-path or selected gradient hypothesis on the public source input. -/
theorem _root_.PParabolic.IsWeakSolution.Internal.exists_raw_homogeneous {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (_hu : PParabolic.IsWeakSolution p U u) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U u G := by
  rcases _hu with ⟨hLocal, G, hG, hEquation⟩
  have hRawEnergy : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G := by
    refine ⟨hLocal.1, hG.1, ?_⟩
    intro D hD hDc a b hab hDU
    have hclosed : closure (PParabolic.spaceTimeCylinder D a b) = closure D ×ˢ Icc a b := by
      rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hab.ne]
    have hcyl : IsCompact (closure (PParabolic.spaceTimeCylinder D a b)) := by
      rw [hclosed]
      exact hDc.prod isCompact_Icc
    have hsub : closure (PParabolic.spaceTimeCylinder D a b) ⊆ U := by
      rw [hclosed]
      exact hDU
    exact hG.2 D hD a b hab hcyl hsub
  obtain ⟨G₀, hG₀, _hG₀energy, _hG₀integral, hGuniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p _hU u hLocal
  have hpair := hGuniq G hG.1 (fun D hD a b hab hc hs =>
    hG.2 D hD a b hab hc hs)
  refine ⟨G, hRawEnergy, ?_⟩
  intro φ
  have hφ := hpair.2 φ φ.property.1 φ.property.2.1 φ.property.2.2
  exact ⟨hφ.1, hEquation φ⟩

end Wiener.LocalEnergy.Weak
