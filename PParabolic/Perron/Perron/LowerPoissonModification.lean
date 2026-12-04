/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Analysis.Euclidean
import PParabolic.Analysis.Exponent
import Mathlib.Data.Real.Basic
public import PParabolic.Supersolutions.Classes
import PParabolic.Supersolutions.Comparison.BoundaryMetricMinorants
import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Equation.Weak.Basic.Restriction
import PParabolic.Perron.Perron
import PParabolic.Obstacle.Resolutivity.Perron.ContinuousDirichletInterface
import PParabolic.Perron.Perron.ReplacementPatch
import PParabolic.Perron.Perron.ReplacementComparison
import PParabolic.Perron.Perron.LocalBoxPoissonModification
import PParabolic.Obstacle.Resolutivity.Perron.BoundedMonotoneSolutionLimit
import PParabolic.Perron.Perron.InfConvolution
import PParabolic.Perron.Perron.ReplacementLimit
import Mathlib.Topology.ContinuousMap.Basic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Perron
end Wiener.Resolutivity.Perron

public section
noncomputable section
open Set Filter MeasureTheory Wiener Wiener.Comparison Wiener.LocalEnergy.Weak
open scoped Topology
namespace Wiener.Resolutivity.Perron

/-- The full lower Poisson modification operator, with the enlargement fixed
    independently of every input function. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Perron.lower_poisson_modification
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (a d : PParabolic.Space n) (had : ∀ i, a i < d i)
    (s b : ℝ) (hsb : s < b)
    (hQ : closure (PParabolic.Analysis.Comparison.comparisonBox a d s b) ⊆ U)
    :
∃ P : {u : PParabolic.Space n × ℝ → ℝ //
        PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)) ∧
        (∃ M : ℝ, ∀ z ∈ U, |u z| ≤ M)} → PParabolic.Space n × ℝ → ℝ,
      (∀ w,
        PParabolic.IsSuperparabolic p U (fun z => (P w z : EReal)) ∧
        (∃ M : ℝ, ∀ z ∈ U, |P w z| ≤ M) ∧
        (∀ z ∈ U, P w z ≤ w.val z) ∧
        (∀ z ∈ U, z ∉ (PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b) → P w z = w.val z) ∧
        PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s b) (P w)) ∧
      (∀ w v, (∀ z ∈ U, w.val z ≤ v.val z) →
        ∀ z ∈ U, P w z ≤ P v z) ∧
      (Bornology.IsBounded U → ∀ f : ContinuousMap (frontier U) ℝ, ∀ w,
        (PParabolic.IsSuperparabolic p U (fun z => (w.val z : EReal)) ∧
          (∃ m : ℝ, ∀ z ∈ U, (m : EReal) ≤ (w.val z : EReal)) ∧
          ∀ ζ : frontier U,
            Filter.liminf (fun z : PParabolic.Space n × ℝ => (w.val z : EReal))
              (𝓝[U] (ζ : PParabolic.Space n × ℝ)) ≥ (f ζ : EReal)) →
        PParabolic.IsSuperparabolic p U (fun z => (P w z : EReal)) ∧
          (∃ m : ℝ, ∀ z ∈ U, (m : EReal) ≤ (P w z : EReal)) ∧
          ∀ ζ : frontier U,
            Filter.liminf (fun z : PParabolic.Space n × ℝ => (P w z : EReal))
              (𝓝[U] (ζ : PParabolic.Space n × ℝ)) ≥ (f ζ : EReal)) ∧
      (∀ w x, x ∈ PParabolic.Analysis.Comparison.spatialBox a d →
        Tendsto (fun t : ℝ => P w (x,t)) (𝓝[Iio b] b)
          (𝓝 (P w (x,b)))) := by
  classical
  have hPatch :=
    PParabolic.Perron.Internal.Resolutivity.Perron.replacement_patch_operator (hn := hn) p U hU a d had s b hsb hQ
  have _hComparisonUse :=
    PParabolic.Perron.Internal.Resolutivity.Perron.replacement_comparison_from_patch hn p U hU a d had s b hsb hQ
  rcases hPatch with ⟨c, hbc, hsc, hCU, hne, P, hForall, hOrder⟩
  let C : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.comparisonBox a d s c
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.comparisonBox a d s b
  let A : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b
  have hQsubC : Q ⊆ C := by
    intro z hz
    rcases z with ⟨x,t⟩
    rcases hz with ⟨hx,hst,htb⟩
    exact ⟨hx,hst,lt_trans htb hbc⟩
  have hAsubC : A ⊆ C := by
    intro z hz
    rcases z with ⟨x,t⟩
    rcases hz with ⟨hx,hst,htb⟩
    exact ⟨hx,hst,lt_of_le_of_lt htb hbc⟩
  have hQopen : IsOpen Q := (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen a d).prod isOpen_Ioo
  have hCopen : IsOpen C := (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen a d).prod isOpen_Ioo
  have hBoundaryU : PParabolic.Analysis.Comparison.comparisonBoundary a d s c ⊆ U := by
    intro z hz
    apply hCU
    rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a d hsc]
    rcases z with ⟨x,t⟩
    rcases hz with hbot | hside
    · rcases hbot with ⟨hx,ht⟩
      simp only [Set.mem_singleton_iff] at ht
      subst t
      exact ⟨hx, le_rfl, hsc.le⟩
    · rcases hside with ⟨hx,ht⟩
      exact ⟨frontier_subset_closure hx,ht⟩
  have hAclosureU : closure A ⊆ U :=
    (closure_mono hAsubC).trans hCU
  refine ⟨P, ?_⟩
  constructor
  · intro w
    rcases hForall w with
      ⟨hlower,seq,h,hseqData,_hUnique,hpar,hsup,hseqLe,hLe,hpatchEq,
        _hTopLe,_hTopIn,_hseqTopLe,_hCont,_hPtopLe,_hBoundary,_hLsc,
        hsuper,hUpperClass,hbound,_hBoundaryEq⟩
    have hlimLe : ∀ z, z ∈ C → h z ≤ w.val z := by
      intro z hz
      apply EReal.coe_le_coe_iff.mp
      rw [hsup z hz]
      apply iSup_le
      intro k
      exact EReal.coe_le_coe_iff.mpr (hseqLe k z hz)
    have hPle : ∀ z ∈ U, P w z ≤ w.val z := by
      intro z hz
      rw [hpatchEq z]
      by_cases ha : z ∈ A
      · have hActive : z ∈ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b := by simpa [A] using ha
        unfold PParabolic.Perron.Internal.Resolutivity.Perron.replacementPatch
        rw [if_pos hActive]
        exact hlimLe z (hAsubC ha)
      · have hNotActive : z ∉ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b := by simpa [A] using ha
        unfold PParabolic.Perron.Internal.Resolutivity.Perron.replacementPatch
        rw [if_neg hNotActive]
    have hAgree : ∀ z ∈ U, z ∉ A → P w z = w.val z := by
      intro z hz hnot
      rw [hpatchEq z]
      have hNotActive : z ∉ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b := by simpa [A] using hnot
      unfold PParabolic.Perron.Internal.Resolutivity.Perron.replacementPatch
      rw [if_neg hNotActive]
    have hEqOnQ : ∀ z, z ∈ Q → P w z = h z := by
      intro z hz
      rcases z with ⟨x,t⟩
      rcases hz with ⟨hx,hst,htb⟩
      have ha : (x,t) ∈ A := ⟨hx,hst,le_of_lt htb⟩
      rw [hpatchEq (x,t)]
      have hActive : (x,t) ∈ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b := by simpa [A] using ha
      unfold PParabolic.Perron.Internal.Resolutivity.Perron.replacementPatch
      rw [if_pos hActive]
    have hParH : PParabolic.IsPParabolic p C h := hpar
    rcases hParH.2 with ⟨hLocal,G,hG,hWeakEqC⟩
    have hEqAEQ : P w =ᵐ[volume.restrict Q] h := by
      filter_upwards [ae_restrict_mem hQopen.measurableSet] with z hz
      exact hEqOnQ z hz
    have hLocalP : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q (P w) := by
      refine ⟨?_, ?_⟩
      · have hMeasH : AEStronglyMeasurable h (volume.restrict Q) :=
          hLocal.1.mono_measure (Measure.restrict_mono hQsubC le_rfl)
        exact hMeasH.congr hEqAEQ.symm
      · intro D hD t₀ t₁ ht hcompact hsub
        obtain ⟨profile,hprofile,hsection⟩ :=
          hLocal.2 D hD t₀ t₁ ht hcompact (hsub.trans hQsubC)
        refine ⟨profile,hprofile,?_⟩
        filter_upwards [hsection, ae_restrict_mem isOpen_Ioo.measurableSet] with t hprofilet htIoo
        have hsectionEq :
            (fun x => h (x,t)) =ᵐ[volume.restrict D] (fun x => P w (x,t)) := by
          filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
          have hxt : (x,t) ∈ closure (PParabolic.spaceTimeCylinder D t₀ t₁) :=
            subset_closure ⟨hx,htIoo⟩
          exact (hEqOnQ (x,t) (hsub hxt)).symm
        exact hprofilet.trans hsectionEq
    have hCoherentP : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q (P w) G := by
      refine ⟨hG.1.mono_measure (Measure.restrict_mono hQsubC le_rfl), ?_⟩
      intro D hD t₀ t₁ ht hcompact hsub
      have hEnergy := hG.2 D hD t₀ t₁ ht hcompact (hsub.trans hQsubC)
      have hCylOpen : IsOpen (PParabolic.spaceTimeCylinder D t₀ t₁) := hD.prod isOpen_Ioo
      have hEqCylinder : h =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D t₀ t₁] P w := by
        have hEqRestrict : h =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder D t₀ t₁)] P w := by
          filter_upwards [ae_restrict_mem hCylOpen.measurableSet] with z hz
          exact (hEqOnQ z (hsub (subset_closure hz))).symm
        have hMeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D t₀ t₁ =
            (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D t₀ t₁) := by
          change (volume.restrict D).prod (volume.restrict (Ioo t₀ t₁)) =
            (volume : Measure (PParabolic.Space n × ℝ)).restrict (D ×ˢ Ioo t₀ t₁)
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        rw [hMeasure]
        exact hEqRestrict
      exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := hEnergy) hEqCylinder EventuallyEq.rfl)
    have hWeakP : PParabolic.IsWeakSolution p Q (P w) := by
      refine ⟨hLocalP,G,hCoherentP,?_⟩
      intro φ
      have hSupportQ : tsupport (φ : PParabolic.Space n × ℝ → ℝ) ⊆ Q := φ.property.2.2
      have hSupportC : tsupport (φ : PParabolic.Space n × ℝ → ℝ) ⊆ C := hSupportQ.trans hQsubC
      let ψ : PParabolic.Analysis.smoothTestSubmodule C :=
        ⟨φ.val,φ.property.1,φ.property.2.1,hSupportC⟩
      have hMeasureQ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.Analysis.Comparison.spatialBox a d) s b =
          (volume : Measure (PParabolic.Space n × ℝ)).restrict Q := by
        change (volume.restrict (PParabolic.Analysis.Comparison.spatialBox a d)).prod (volume.restrict (Ioo s b)) =
          (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioo s b)
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have hMeasureC : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.Analysis.Comparison.spatialBox a d) s c =
          (volume : Measure (PParabolic.Space n × ℝ)).restrict C := by
        change (volume.restrict (PParabolic.Analysis.Comparison.spatialBox a d)).prod (volume.restrict (Ioo s c)) =
          (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioo s c)
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have hIntP :
          (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (P w) G φ z) =
            ∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p h G φ z := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hQopen.measurableSet] with z hz
        simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand]
        rw [hEqOnQ z hz]
      have hIntQFull :
          (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p h G φ z) =
            ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p h G φ z ∂(volume.prod volume) := by
        rw [← hMeasureQ]
        exact PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_eq_integral p h G hSupportQ
      have hIntCFull :
          (∫ z in C, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p h G ψ z) =
            ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p h G ψ z ∂(volume.prod volume) := by
        rw [← hMeasureC]
        exact PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_eq_integral p h G hSupportC
      have hIntQtoC :
          (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p h G φ z) =
            ∫ z in C, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p h G ψ z := by
        calc
          _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p h G φ z ∂(volume.prod volume) := hIntQFull
          _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p h G ψ z ∂(volume.prod volume) := rfl
          _ = _ := hIntCFull.symm
      calc
        (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (P w) G φ z) =
            ∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p h G φ z := hIntP
        _ = ∫ z in C, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p h G ψ z := hIntQtoC
        _ = 0 := hWeakEqC ψ
    have hPParabolic : PParabolic.IsPParabolic p Q (P w) :=
      ⟨(hParH.1.mono hQsubC).congr (fun z hz => hEqOnQ z hz), hWeakP⟩
    exact ⟨hsuper, hbound, hPle, hAgree, hPParabolic⟩
  · constructor
    · intro w v horder z hz
      exact (hOrder w v horder).2 z hz
    · constructor
      · intro _hUbounded f w hClass
        rcases hForall w with
          ⟨hlower,seq,h,hseqData,_hUnique,hpar,hsup,_hseqLe,hLe,hpatchEq,
            _hTopLe,_hTopIn,_hseqTopLe,hCont,_hPtopLe,_hBoundary,_hLsc,
            hsuper,hUpperClass,hbound,_hBoundaryEq⟩
        exact hUpperClass f hClass
      · intro w x hx
        rcases hForall w with
          ⟨hlower,seq,h,hseqData,_hUnique,hpar,hsup,_hseqLe,hLe,hpatchEq,
            _hTopLe,_hTopIn,_hseqTopLe,hCont,_hPtopLe,_hBoundary,_hLsc,
            hsuper,hUpperClass,hbound,_hBoundaryEq⟩
        have hxC : (x,b) ∈ C := ⟨hx,hsb,hbc⟩
        have hAtTop : P w (x,b) = h (x,b) := by
          have ha : (x,b) ∈ A := ⟨hx,hsb,le_rfl⟩
          rw [hpatchEq (x,b)]
          have hActive : (x,b) ∈ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b := by simpa [A] using ha
          unfold PParabolic.Perron.Internal.Resolutivity.Perron.replacementPatch
          rw [if_pos hActive]
        have hContAt : ContinuousAt h (x,b) :=
          (hpar.1 (x,b) hxC).continuousAt (hCopen.mem_nhds hxC)
        have hMap : ContinuousAt (fun t : ℝ => (x,t)) b := by fun_prop
        have hMapWithin : Tendsto (fun t : ℝ => (x,t)) (𝓝[Iio b] b) (𝓝 (x,b)) :=
          hMap.tendsto.mono_left nhdsWithin_le_nhds
        have hTraceH : Tendsto (fun t : ℝ => h (x,t)) (𝓝[Iio b] b) (𝓝 (h (x,b))) :=
          hContAt.tendsto.comp hMapWithin
        have hTimeFull : ∀ᶠ t : ℝ in 𝓝 b, s < t := Ioi_mem_nhds hsb
        have hTimeNear : ∀ᶠ t in 𝓝[Iio b] b, s < t :=
          hTimeFull.filter_mono nhdsWithin_le_nhds
        have hLeftNear : ∀ᶠ t in 𝓝[Iio b] b, t < b := self_mem_nhdsWithin
        have hTraceEq :
            (fun t : ℝ => P w (x,t)) =ᶠ[𝓝[Iio b] b] (fun t => h (x,t)) := by
          filter_upwards [hTimeNear,hLeftNear] with t hst htb
          have ha : (x,t) ∈ A := ⟨hx,hst,le_of_lt htb⟩
          rw [hpatchEq (x,t)]
          have hActive : (x,t) ∈ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b := by simpa [A] using ha
          unfold PParabolic.Perron.Internal.Resolutivity.Perron.replacementPatch
          rw [if_pos hActive]
        have hTraceP := hTraceH.congr' hTraceEq.symm
        simpa only [hAtTop] using hTraceP

end Wiener.Resolutivity.Perron
end
