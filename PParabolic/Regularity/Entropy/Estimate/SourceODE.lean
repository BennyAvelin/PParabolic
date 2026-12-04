/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Entropy.Estimate.SourcePath
public import PParabolic.Regularity.Entropy.Estimate.ProductionEstimate
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Entropy
end Wiener.LocalEnergy.Entropy
namespace Wiener.LocalEnergy.Entropy.Estimate
end Wiener.LocalEnergy.Entropy.Estimate


/-! The sublinear entropy differential estimate from literal original local data. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace Wiener.LocalEnergy.Entropy.Estimate
open Evolution

/-- All differential-estimate constants are fixed before the source solution,
its finite height, and its initial data. The path, test, balance, regularity and
Young/Holder estimate are each produced inside the original-data consumer. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.exists_source_entropy_ode_constants {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hp2 : p.val < 2)
    {D : Set (PParabolic.Space n)} (U : Set (PParabolic.Space n)) (hU : IsOpen U)
    (hcU : IsCompact (closure U)) (hUD : closure U ⊆ D)
    (η : PParabolic.Space n → ℝ) (hη : ContDiff ℝ ∞ η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ U) (hη01 : ∀ x, η x ∈ Icc 0 1)
    {K : ℝ} (hK : 0 ≤ K) (hgrad : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ ≤ K)
    (ξ : PParabolic.Space n → ℝ) (hξ : ContDiff ℝ ∞ ξ)
    (hcξ : HasCompactSupport ξ) (hsξ : tsupport ξ ⊆ U)
    (hξ01 : ∀ x, ξ x ∈ Icc 0 1)
    (hplateau : ∀ᶠ x in 𝓝ˢ (tsupport η), ξ x = 1) :
    ∃ C D₁ : ℝ, 1 ≤ C ∧ 0 ≤ D₁ ∧
      ∀ (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (M : ℝ),
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D 0 1 V G → 0 ≤ M →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 1, |V y| ≤ M) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 1, 0 ≤ V y) →
      ∃ (P : C(PParabolic.FunctionSpaces.Evolution.Time 0 1, PParabolic.FunctionSpaces.ValueLp U)) (Y : ℝ → ℝ),
        (∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 1, Y t.val = ∫ x, η x^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val)*
          PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (P t x) ∂PParabolic.FunctionSpaces.spatialMeasure U) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.Time 0 1, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 0 ≤ P t x ∧ P t x ≤ M) ∧
        (∀ w : {ac : ℝ × ℝ // 0 < ac.1 ∧ ac.1 < ac.2 ∧ ac.2 < 1},
          ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure w.val.1 w.val.2,
            (P ⟨t.val, w.property.1.trans t.property.1,
              t.property.2.trans w.property.2.2⟩ : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U]
                fun x => ξ x*V (x,t.val)) ∧
        (∀ s t : ℝ, 0 < s → s ≤ t → t < 1 → AbsolutelyContinuousOnInterval Y s t) ∧
        (∀ᵐ r : ℝ, r ∈ Ioo (0 : ℝ) 1 → deriv Y r ≤ D₁*(Y r+C)^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.alpha p.val)) ∧
        (∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) 1), Y r =
          ∫ x, η x^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val)*PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (V (x,r)) ∂PParabolic.FunctionSpaces.spatialMeasure U) := by
  have hbU := hcU.isBounded.subset (show U ⊆ closure U from subset_closure)
  have : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure U) := isFiniteMeasure_restrict.mpr hbU.measure_lt_top.ne
  obtain ⟨C, D₁, hC, hD₁, hproduction⟩ := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.exists_entropy_production_constants
    (μ := PParabolic.FunctionSpaces.spatialMeasure U) p hp2 η hη hη01 hK hgrad
  refine ⟨C, D₁, hC, hD₁, ?_⟩
  intro V G M h hM hbound hnonneg
  have hk0 : 0 < PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val := lt_of_lt_of_le (by norm_num)
    (PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower_two_le p.one_lt hp2)
  have hsφ := (PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.tsupport_cutoff_pow_subset η hk0).trans hsη
  have hφ01 := (PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.cutoff_pow_bounds hη hη01 hgrad (PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val)).1
  have hplateauφ : ∀ᶠ x in 𝓝ˢ (tsupport (fun x => η x^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val))), ξ x = 1 :=
    hplateau.filter_mono (nhdsSet_mono (PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.tsupport_cutoff_pow_subset η hk0))
  obtain ⟨P, Y, hYE, hRange, hPraw, hAC, hder, hYraw⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.exists_source_entropy_path hn hp hp2 h hM hbound hnonneg U hU hcU hUD
      ξ hξ hcξ hsξ hξ01 (fun x => η x^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val))
      ((hη.pow _).of_le (by norm_num)) (PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.hasCompactSupport_cutoff_pow hcη hk0)
      hsφ hφ01 hplateauφ
  refine ⟨P, Y, hYE, hRange, hPraw, hAC, ?_, hYraw⟩
  have hprod : ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) 1),
      -(∫ x, PParabolic.Regularity.Internal.LocalEnergy.Entropy.curvature (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (V (x,r))*‖G (x,r)‖^p.val*
          η x^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val) ∂PParabolic.FunctionSpaces.spatialMeasure U) -
        (∫ x, PParabolic.Regularity.Internal.LocalEnergy.Entropy.slope (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (V (x,r))*inner ℝ (PParabolic.Equation.pFlux p (G (x,r)))
          (PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => η y^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val)) x) ∂PParabolic.FunctionSpaces.spatialMeasure U) ≤
      D₁*(Y r+C)^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.alpha p.val) := by
    apply PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.ae_on_unit_of_time_windows
    intro w
    obtain ⟨z, _, hz⟩ := h.toHasLocalEnergy.exists_time_profile U hU hcU hUD
      w.val.1 w.val.2 w.property.1 w.property.2.1 w.property.2.2
    have hnnU : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U w.val.1 w.val.2, 0 ≤ V y :=
      ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_closure.trans hUD)
        (fun _ ht => ⟨w.property.1.trans ht.1, ht.2.trans w.property.2.2⟩)) hnonneg
    have hnn : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure w.val.1 w.val.2,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 0 ≤ V (x,t.val) :=
      (ae_restrict_iff_subtype measurableSet_Ioo).mp (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hnnU)
    have hwsub : Ioo w.val.1 w.val.2 ⊆ Ioo (0 : ℝ) 1 :=
      fun _ ht => ⟨w.property.1.trans ht.1, ht.2.trans w.property.2.2⟩
    have hYw : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure w.val.1 w.val.2, Y t.val =
        ∫ x, η x^(PParabolic.Regularity.Internal.LocalEnergy.Entropy.cutoffPower p.val)*PParabolic.Regularity.Internal.LocalEnergy.Entropy.entropy (PParabolic.Regularity.Internal.LocalEnergy.Entropy.epsilon p.val) (V (x,t.val)) ∂PParabolic.FunctionSpaces.spatialMeasure U :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr (ae_restrict_of_ae_restrict_of_subset hwsub hYraw)
    filter_upwards [hz, hnn, hYw] with t ht hnt hYt
    have hVm : MemLp (fun x => V (x,t.val)) p.q (PParabolic.FunctionSpaces.spatialMeasure U) :=
      (memLp_congr_ae ht.1).mp (Lp.memLp (z t).val.fst)
    have hGm : MemLp (fun x => G (x,t.val)) p.q (PParabolic.FunctionSpaces.spatialMeasure U) :=
      (memLp_congr_ae ht.2).mp (Lp.memLp (z t).val.snd)
    have hest := hproduction (fun x => V (x,t.val)) (fun x => G (x,t.val))
      (hVm.integrable p.q_one_lt.le) hnt hGm
    rw [← hYt] at hest
    exact hest
  have hprod' := (ae_restrict_iff' measurableSet_Ioo).mp hprod
  filter_upwards [hder, hprod'] with r hdr hpr hr
  rw [hdr hr]
  exact hpr hr

end Wiener.LocalEnergy.Entropy.Estimate
