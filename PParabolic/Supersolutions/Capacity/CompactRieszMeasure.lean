/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.RieszMeasure.CarrierApplication
import PParabolic.Equation.Weak.LocalSobolevCoherence
namespace Wiener
end Wiener
namespace Wiener.Capacity
end Wiener.Capacity

public section
noncomputable section
open MeasureTheory
namespace Wiener.Capacity

theorem _root_.PParabolic.existsUnique_rieszMeasure {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u) :
    ∃! μ : Measure U, IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ) (volume.restrict U) ∧
          (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) =
            ∫ z : U, φ.val z.val ∂μ := by
  classical
  obtain ⟨G₀, hG₀, hG₀i, T, hT, _, hμ⟩ :=
    PParabolic.Supersolutions.Internal.PotentialTheory.source_supersolution_carrier_application p U hU u hu
  obtain ⟨μ, hμprop, hμuniq⟩ := hμ
  obtain ⟨Gc, hGcm, hGcE, hGci, hGcPair⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hU u hu.1
  have hgradient_integrals (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (hH : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u H)
      (φ : PParabolic.Analysis.smoothTestSubmodule U) :
      (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G₀ φ z) =
        ∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ z := by
    obtain ⟨_, hpair₀⟩ := hGcPair G₀ hG₀.1 hG₀.2
    obtain ⟨_, hpairH⟩ := hGcPair H hH.1 hH.2
    exact ((hpair₀ φ.val φ.property.1 φ.property.2.1 φ.property.2.2).2.2).symm.trans
      ((hpairH φ.val φ.property.1 φ.property.2.1 φ.property.2.2).2.2)
  refine ⟨μ, ⟨hμprop.1, hμprop.2.1, G₀, hG₀, fun φ => ⟨hG₀i φ, hμprop.2.2 φ⟩⟩, ?_⟩
  intro ν hν
  obtain ⟨Gν, hGν, hνi⟩ := hν.2.2
  apply hμuniq ν
  refine ⟨hν.1, hν.2.1, ?_⟩
  intro φ
  exact (hgradient_integrals Gν hGν φ).trans (hνi φ).2

end Wiener.Capacity
