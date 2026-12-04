/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.OpenDomain
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

public section
noncomputable section
open Set MeasureTheory Filter
namespace Wiener.LocalEnergy.Weak

theorem _root_.PParabolic.Dirichlet.Internal.LocalEnergy.Weak.subsolution_inequality_of_coherent_gradient {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hu : PParabolic.IsWeakSubsolution p U u)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G)
    (φ : PParabolic.Analysis.smoothTestSubmodule U) (hφ : ∀ z, 0 ≤ φ.val z) :
    (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) ≤ 0 := by
  obtain ⟨G0,hG0,hsub⟩ := hu.2
  obtain ⟨_C,_hCm,_hCE,_hCi,huniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hU u hu.1
  have hGG : G0 =ᵐ[volume.restrict U] G :=
    (huniq G0 hG0.1 hG0.2).1.symm.trans (huniq G hG.1 hG.2).1
  have he : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val =ᵐ[volume.restrict U] PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G0 φ.val := by
    filter_upwards [hGG] with z hz
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hz]
  rw [integral_congr_ae he]
  exact hsub φ hφ
end Wiener.LocalEnergy.Weak
end
