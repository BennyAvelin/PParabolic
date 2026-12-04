/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Supersolutions.API.RieszMeasureAndTruncation
import PParabolic.Equation.Weak.LocalSobolevCoherence
import PParabolic.Equation.Weak.CarrierAdapters
import PParabolic.Analysis.TestFunctions.TestCarrier
import PParabolic.Boundary.Necessity.RemovalRetainedObstacleComposition

/-! # Height mass cutoff pairings

Proof-specific signed cutoff estimates used by the fixed-height capacity comparison.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter

namespace PParabolic.Internal.TierC.ParabolicCapacityEqSup

theorem height_mass_cutoff_pairing_le {n : ℕ} (p : PParabolic.Exponent)
    (U V E : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U)
    (v w : PParabolic.Space n × ℝ → ℝ)
    (hwWeak : PParabolic.IsWeakSupersolution p U w)
    (horder : ∀ z ∈ U, w z ≤ v z)
    (hSpace : EqOn v w V) (hEarly : EqOn v w E)
    (μ σ : Measure U)
    (hμ : PParabolic.IsRieszMeasure p U v μ)
    (hσ : PParabolic.IsRieszMeasure p U w σ)
    (ζ : PParabolic.Analysis.smoothTestSubmodule U)
    (hDx : ∀ z ∈ U, z ∉ V →
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ.val z = 0)
    (hDt : ∀ z ∈ U, z ∉ E →
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ.val z ≤ 0) :
    (∫ z : U, ζ.val z.val ∂σ) ≤ ∫ z : U, ζ.val z.val ∂μ := by
  classical
  obtain ⟨_, _, Gv, hGv, hμrep⟩ := hμ
  obtain ⟨_, _, Gw, hGw, hσrep⟩ := hσ
  have hwV := PParabolic.IsWeakSupersolution.restrict_open p U V hU hV hVU w hwWeak
  have hGvV : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V v Gv := by
    refine ⟨hGv.1.mono_measure (Measure.restrict_mono hVU le_rfl), ?_⟩
    intro D hD a b hab hc hsub
    exact hGv.2 D hD a b hab hc (hsub.trans hVU)
  have hGwV : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V w Gw := by
    refine ⟨hGw.1.mono_measure (Measure.restrict_mono hVU le_rfl), ?_⟩
    intro D hD a b hab hc hsub
    exact hGw.2 D hD a b hab hc (hsub.trans hVU)
  have hGvAsW := Wiener.Capacity.coherent_gradient_congr_on_open p V hV v w hSpace Gv hGvV
  obtain ⟨G, _hGm, _hGE, _hGi, huniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient
      p hV w hwV.1
  have hgradV : Gw =ᵐ[volume.restrict V] Gv :=
    (huniq Gw hGwV.1 hGwV.2).1.symm.trans (huniq Gv hGvAsW.1 hGvAsW.2).1
  have hgrad : ∀ᵐ z ∂volume.restrict U, z ∈ V → Gw z = Gv z := by
    have hgrad' : Gw =ᵐ[(volume.restrict U).restrict V] Gv := by
      rw [Measure.restrict_restrict_of_subset hVU]
      exact hgradV
    exact (ae_restrict_iff' hV.measurableSet).mp hgrad'
  have hmono : ∀ᵐ z ∂volume.restrict U,
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w Gw ζ.val z ≤
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv ζ.val z := by
    filter_upwards [hgrad, ae_restrict_mem hU.measurableSet] with z hz hzU
    by_cases hzV : z ∈ V
    · have hpair :
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w Gw ζ.val z =
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv ζ.val z := by
        simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,
          ← hSpace hzV, hz hzV]
      exact hpair.le
    · have hspatial := hDx z hzU hzV
      by_cases hzE : z ∈ E
      · have hearly := hEarly hzE
        have hpair :
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w Gw ζ.val z =
              PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv ζ.val z := by
          simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,
            ← hearly, hspatial, inner_zero_right]
        exact hpair.le
      · have htime := hDt z hzU hzE
        have horderz := horder z hzU
        have htimepair :
            -(w z) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ.val z ≤
              -(v z) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ.val z := by
          have hmul := mul_le_mul_of_nonpos_right horderz htime
          simpa only [neg_mul] using neg_le_neg hmul
        simpa only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,
          hspatial, inner_zero_right, add_zero] using htimepair
  calc
    (∫ z : U, ζ.val z.val ∂σ) =
        ∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w Gw ζ.val z :=
      (hσrep ζ).2.symm
    _ ≤ ∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv ζ.val z :=
      integral_mono_ae (hσrep ζ).1 (hμrep ζ).1 hmono
    _ = ∫ z : U, ζ.val z.val ∂μ := (hμrep ζ).2

end PParabolic.Internal.TierC.ParabolicCapacityEqSup

end
