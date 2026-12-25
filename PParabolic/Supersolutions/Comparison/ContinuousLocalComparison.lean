/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
public import PParabolic.Supersolutions.Classes
public import PParabolic.Equation.Weak.Affine.AddConstant
public import PParabolic.Equation.Weak.TruncatedEnergy
public import PParabolic.Equation.Weak.WeakTruncation
public import PParabolic.Equation.Operator.Euler.FluxCalculus
public import PParabolic.Supersolutions.Majorants
public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.DirichletComparison
public import PParabolic.Equation.Weak.Trace.LocalPath
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal NNReal
namespace Wiener.Comparison

/-- Positive discrepancy is compact and lies strictly away from the bottom and lateral boundary. -/
theorem _root_.PParabolic.Supersolutions.Internal.Comparison.positive_discrepancy_compact {n : ℕ}
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (a b : ℝ) (v u : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b))
    (huC : ContinuousOn u (closure D ×ˢ Icc a b))
    (hbd : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), v z ≤ u z)
    (ε : ℝ) (hε : 0 < ε) :
    let K := (closure D ×ˢ Icc a b) ∩ (fun z => v z-u z) ⁻¹' Ici ε
    IsCompact K ∧ K ⊆ D ×ˢ Ioi a := by
  have hC := hb.isCompact_closure.prod (isCompact_Icc (a := a) (b := b))
  refine ⟨hC.of_isClosed_subset
    ((hvC.sub huC).preimage_isClosed_of_isClosed hC.isClosed isClosed_Ici)
    inter_subset_left,?_⟩
  rintro z ⟨hz,hhigh⟩
  have hnot : z ∉ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b) := by
    intro hmem
    have hle := hbd z hmem
    change ε ≤ v z-u z at hhigh
    linarith only [hle,hhigh,hε]
  have ht : a < z.2 := by
    apply lt_of_le_of_ne hz.2.1
    intro heq
    exact hnot (Or.inl ⟨hz.1,heq.symm⟩)
  have hx : z.1 ∈ D := by
    by_contra hx
    apply hnot
    apply Or.inr
    exact ⟨by rw [ho.frontier_eq]; exact ⟨hz.1,hx⟩,hz.2⟩
  exact ⟨hx,ht⟩

/-- The original continuous boundary data supply an interior cutoff equal to one
on every point whose discrepancy is at least epsilon. -/
private theorem exists_positive_discrepancy_spatial_cutoff {n : ℕ}
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (a b : ℝ) (v u : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b))
    (huC : ContinuousOn u (closure D ×ˢ Icc a b))
    (hbd : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), v z ≤ u z)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (χ : PParabolic.Space n → ℝ) (L : ℝ≥0), LipschitzWith L χ ∧
      HasCompactSupport χ ∧ tsupport χ ⊆ D ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      ∀ z ∈ closure D ×ˢ Icc a b, ε ≤ v z-u z → χ =ᶠ[𝓝 z.1] (fun _ => 1) := by
  obtain ⟨hK,hKD⟩ := PParabolic.Supersolutions.Internal.Comparison.positive_discrepancy_compact D ho hb a b v u hvC huC hbd ε hε
  let K := (closure D ×ˢ Icc a b) ∩ (fun z => v z-u z) ⁻¹' Ici ε
  obtain ⟨χ,L,hχ,hχc,hχs,hχ01,hχone⟩ := PParabolic.Supersolutions.Internal.Comparison.compact_spatial_cutoff
    (hK.image continuous_fst) ho (by
      rintro x ⟨z,hz,rfl⟩
      exact (hKD hz).1)
  refine ⟨χ,L,hχ,hχc,hχs,hχ01,?_⟩
  intro z hz hhigh
  exact hχone z.1 ⟨z,⟨hz,hhigh⟩,rfl⟩

/-- The original sub/supersolution pair produces the genuine difference residual.
The flux remains A(Gu)-A(Gv); it is never replaced by A(Gu-Gv). -/
private theorem exists_two_source_difference_residual {n : ℕ} (p : PParabolic.Exponent)
    (Ω : Set (PParabolic.Space n × ℝ)) (hΩ : IsOpen Ω) (u v : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSubsolution p Ω u)
    (hv : PParabolic.IsWeakSupersolution p Ω v) :
    ∃ Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω u Gu ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω v Gv ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω, (∀ z, 0 ≤ φ.val z) →
        Integrable (fun z => -(u z-v z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z+
          inner ℝ (PParabolic.Equation.pFlux p (Gu z)-PParabolic.Equation.pFlux p (Gv z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) (volume.restrict Ω) ∧
        (∫ z in Ω, -(u z-v z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z+
          inner ℝ (PParabolic.Equation.pFlux p (Gu z)-PParabolic.Equation.pFlux p (Gv z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) ≤ 0 := by
  obtain ⟨Gu,hGu,hqu⟩ := hu.2
  obtain ⟨Gv,hGv,hqv⟩ := hv.2
  obtain ⟨_Hu,_hHum,_hHuE,_hHuW,huniqu⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hΩ u hu.1
  obtain ⟨_Hv,_hHvm,_hHvE,_hHvW,huniqv⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hΩ v hv.1
  refine ⟨Gu,Gv,hGu,hGv,?_⟩
  intro φ hφ
  have hiu := ((huniqu Gu hGu.1 hGu.2).2 φ φ.property.1 φ.property.2.1 φ.property.2.2).1
  have hiv := ((huniqv Gv hGv.1 hGv.2).2 φ φ.property.1 φ.property.2.1 φ.property.2.2).1
  have he (z : PParabolic.Space n × ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u Gu φ.val z-PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv φ.val z =
        -(u z-v z)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z+
          inner ℝ (PParabolic.Equation.pFlux p (Gu z)-PParabolic.Equation.pFlux p (Gv z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) := by
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,inner_sub_left]
    ring
  refine ⟨(hiu.sub hiv).congr (Eventually.of_forall he),?_⟩
  rw [← integral_congr_ae (Eventually.of_forall he),integral_sub hiu hiv]
  exact sub_nonpos.mpr ((hqu φ hφ).trans (hqv φ hφ))

open LocalEnergy.Weak

/-- Both original PDEs admit the SAME bounded positive-difference test after
forward regularization. Its energy, support and spatial distribution are derived. -/
private theorem paired_forward_positive_cap_tests {n : ℕ} {p : PParabolic.Exponent}
    {Ω : Set (PParabolic.Space n × ℝ)} {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hc : IsCompact (closure D))
    {a b h ε : ℝ} (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ Ω)
    {u v : PParabolic.Space n × ℝ → ℝ} {Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (Hu : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D a b u Gu) (Hv : PParabolic.IsWeakSupersolutionWith p Ω v Gv)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u Gu) (hh : 0 < h) (hε : 0 < ε)
    (η : PParabolic.Space n × ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a (b-h)) (hη01 : ∀ z, 0 ≤ η z ∧ η z ≤ 1) :
    let W := fun z => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (0-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b (fun y => v y-u y) z)
    let H := fun z => if 0-ε < PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b (fun y => v y-u y) z ∧
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b (fun y => v y-u y) z < 0 then
        -PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a b (fun y => Gv y-Gu y) z else 0
    let f := fun z => η z*W z
    let g := fun z => η z • H z+W z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z
    let μ := (volume.restrict D).prod (volume : Measure ℝ)
    let Qu := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b u)
    let Qv := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b v)
    let Fu := fun i z => PParabolic.Analysis.Internal.movingTimeAverage h
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun y => PParabolic.Equation.pFlux p (Gu y) i) (z.1,t)) z.2
    let Fv := fun i z => PParabolic.Analysis.Internal.movingTimeAverage h
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun y => PParabolic.Equation.pFlux p (Gv y) i) (z.1,t)) z.2
    (Integrable (fun z => Qu z*f z) μ ∧
      (∀ i, Integrable (fun z => Fu i z*g z i) μ) ∧
      (∫ z, Qu z*f z+∑ i, Fu i z*g z i ∂μ) ≤ 0) ∧
    (Integrable (fun z => Qv z*f z) μ ∧
      (∀ i, Integrable (fun z => Fv i z*g z i) μ) ∧
      0 ≤ (∫ z, Qv z*f z+∑ i, Fv i z*g z i ∂μ)) := by
  dsimp only
  have hb := hc.isBounded.subset subset_closure
  have hv := Hv.1.2.2 D hD hc a b hab hQ
  have hw := PParabolic.Equation.Internal.LocalEnergy.Weak.hasEnergyOn_sub hD hb hv hu
  have havg := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averaged_hasEnergyOn hb hw hh a (b-h)
  have hcap := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_lower (h := havg) hD hb 0 ε hε)
  let W := fun z => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (0-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b (fun y => v y-u y) z)
  let H := fun z => if 0-ε < PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b (fun y => v y-u y) z ∧
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b (fun y => v y-u y) z < 0 then
      -PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a b (fun y => Gv y-Gu y) z else 0
  have hbW : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (b-h), ‖W z‖ ≤ ε := by
    filter_upwards with z
    change ‖min ε (max (0-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b (fun y => v y-u y) z) 0)‖ ≤ ε
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min hε.le (le_max_right _ _))]
    exact min_le_left _ _
  have hid : ∀ r : ℝ, |deriv (id : ℝ → ℝ) r| ≤ (1:ℝ) := by
    intro r
    simp only [deriv_id,abs_one,le_refl]
  have hd := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearTest_memLp hD hb hcap ε hbW η hη hcη hsη id contDiff_id hid
  have hweak := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearTest_spatialDistribution hD hb hcap ε hbW η hη hcη hsη id contDiff_id hid
  have hf0 (z : PParabolic.Space n × ℝ) : 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue η id W z :=
    mul_nonneg (hη01 z).1 (le_min hε.le (le_max_right _ _))
  have hfB (z : PParabolic.Space n × ℝ) : ‖PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue η id W z‖ ≤ ε := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hf0 z)]
    exact (mul_le_of_le_one_left (le_min hε.le (le_max_right _ _)) (hη01 z).2).trans (min_le_left _ _)
  have h₁ := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.source_forward_bounded_test_nonpos Hu hD hb hu hh (tsupport η) hcη hsη
    _ _ (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue_support η id W) hd.1.aestronglyMeasurable ε hfB hf0 hd.2 hweak
  have h₂ := (PParabolic.IsWeakSupersolutionWith.Internal.forward_bounded_test (hu := Hv) D hD hc a b hab hQ h hh (tsupport η) hcη hsη
    _ _ (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue_support η id W) hd.1.aestronglyMeasurable ε hfB hf0 hd.2 hweak)
  simpa only [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue,PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient,id_eq,deriv_id,mul_one,W,H] using And.intro h₁ h₂

/-- The genuine capped positive-part distributional inequality for the ORIGINAL
local sub/supersolution pair. In particular no PDE for their difference is assumed. -/
theorem _root_.PParabolic.Supersolutions.Internal.Comparison.two_source_positive_cap_distribution {n : ℕ} (p : PParabolic.Exponent)
    {Ω : Set (PParabolic.Space n × ℝ)} {u v : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsWeakSubsolution p Ω u) (hv : PParabolic.IsWeakSupersolution p Ω v)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hc : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ Ω)
    (ε : ℝ) (hε : 0 < ε) (c : ℝ) (hcb : c < b)
    (η : PParabolic.Space n × ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a c) (hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1) :
    ∃ Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω u Gu ∧ PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω v Gv ∧
      let g := fun y => η y • (if -ε < v y-u y ∧ v y-u y < 0 then -(Gv y-Gu y) else 0)+
        PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (u y-v y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y
      Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (u y-v y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
      Integrable (fun y => inner ℝ (PParabolic.Equation.pFlux p (Gu y)) (g y)) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
      Integrable (fun y => inner ℝ (PParabolic.Equation.pFlux p (Gv y)) (g y)) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
      -(∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (u y-v y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)+
        (∫ y, inner ℝ (PParabolic.Equation.pFlux p (Gu y)) (g y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)-
        (∫ y, inner ℝ (PParabolic.Equation.pFlux p (Gv y)) (g y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤ 0 := by
  obtain ⟨Gu,hGu,hui⟩ := hu.2
  obtain ⟨Gv,hGv,hvi⟩ := hv.2
  have hb := hc.isBounded.subset subset_closure
  obtain ⟨hEu,Hu⟩ := PParabolic.IsWeakSubsolution.Internal.local_with_original_gradient hGu hui hD hc hab hQ
  have Hv : PParabolic.IsWeakSupersolutionWith p Ω v Gv := ⟨PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy hv.1.1 hGv,hvi⟩
  have hEv := Hv.1.2.2 D hD hc a b hab hQ
  have hw := PParabolic.Equation.Internal.LocalEnergy.Weak.hasEnergyOn_sub hD hb hEv hEu
  let s : ℕ → ℝ := fun j => (((j+1:ℕ):ℝ))⁻¹
  have hs (j : ℕ) : 0 < s j := inv_pos.mpr (by positivity)
  have hst : Tendsto s atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hsηb : tsupport η ⊆ PParabolic.spaceTimeCylinder D a b := by
    intro y hy
    obtain ⟨hyD,hya,hyc⟩ := hsη hy
    exact ⟨hyD,hya,hyc.trans hcb⟩
  obtain ⟨hcu,hcu₀,hcut⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.cross_capped_spatial_flux_limit hD hb hEu hw 0 ε hε η hη hcη hsηb s hs hst
  obtain ⟨hcv,hcv₀,hcvt⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.cross_capped_spatial_flux_limit hD hb hEv hw 0 ε hε η hη hcη hsηb s hs hst
  obtain ⟨hti,hEi,htt⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.capped_difference_time_limit hb hab hw 0 ε hε.le η hη hcη hsηb s hs hst
  have hneg (y : PParabolic.Space n × ℝ) : 0-(v y-u y) = u y-v y := by ring
  refine ⟨Gu,Gv,hGu,hGv,?_⟩
  dsimp only
  refine ⟨by simpa only [hneg] using hEi,by simpa only [zero_sub,hneg] using hcu₀,
    by simpa only [zero_sub,hneg] using hcv₀,?_⟩
  simp only [show (0:ℝ)-ε = -ε from zero_sub ε] at hcu hcv hcut hcvt
  have htotal := (htt.neg.add hcut).sub hcvt
  have htarget := le_of_tendsto (b := (0:ℝ)) htotal
  simp only [hneg] at htarget
  apply htarget
  filter_upwards [hst.eventually (gt_mem_nhds (sub_pos.mpr hcb))] with j hj
  have hsηj : tsupport η ⊆ PParabolic.spaceTimeCylinder D a (b-s j) := by
    intro y hy
    obtain ⟨hyD,hya,hyc⟩ := hsη hy
    exact ⟨hyD,hya,by linarith only [hyc,hj]⟩
  obtain ⟨h₁,h₂⟩ := Wiener.Comparison.paired_forward_positive_cap_tests hD hc hab hQ Hu Hv hEu (hs j) hε η hη hcη hsηj hη01
  let μ := (volume.restrict D).prod (volume : Measure ℝ)
  let d := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b (fun z => v z-u z)
  let H := fun y => if -ε < d y ∧ d y < 0 then
    -PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient (s j) a b (fun z => Gv z-Gu z) y else 0
  let W := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (0-d y)
  let B := PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η
  let Fu := fun (i : Fin n) (y : PParabolic.Space n × ℝ) => PParabolic.Analysis.Internal.movingTimeAverage (s j)
    (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => PParabolic.Equation.pFlux p (Gu z) i) (y.1,t)) y.2
  let Fv := fun (i : Fin n) (y : PParabolic.Space n × ℝ) => PParabolic.Analysis.Internal.movingTimeAverage (s j)
    (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => PParabolic.Equation.pFlux p (Gv z) i) (y.1,t)) y.2
  let Qu := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient (s j) (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b u)
  let Qv := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient (s j) (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b v)
  let Qw := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient (s j) (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => v z-u z))
  let S₁ := fun y => ∑ i, Fu i y*(η y • H y+W y • B y) i
  let S₂ := fun y => ∑ i, Fv i y*(η y • H y+W y • B y) i
  have he (y : PParabolic.Space n × ℝ) :
      (Qu y*(η y*W y)+S₁ y)-(Qv y*(η y*W y)+S₂ y) =
      -(Qw y*W y*η y)+S₁ y-S₂ y := by
    dsimp only [Qw]
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.forwardDifferenceQuotient_source_sub]
    change (Qu y*(η y*W y)+S₁ y)-(Qv y*(η y*W y)+S₂ y) =
      -((Qv y-Qu y)*W y*η y)+S₁ y-S₂ y
    ring
  simp only [show (0:ℝ)-ε = -ε from zero_sub ε] at h₁ h₂
  have hi₁ : Integrable (fun y => Qu y*(η y*W y)+S₁ y) μ :=
    h₁.1.add (integrable_finsetSum _ (fun i _ => h₁.2.1 i))
  have hi₂ : Integrable (fun y => Qv y*(η y*W y)+S₂ y) μ :=
    h₂.1.add (integrable_finsetSum _ (fun i _ => h₂.2.1 i))
  have hTi : Integrable (fun y => Qw y*W y*η y) μ := hti j
  have hCi₁ : Integrable S₁ μ := hcu j
  have hCi₂ : Integrable S₂ μ := hcv j
  have hi := sub_nonpos.mpr (h₁.2.2.trans h₂.2.2)
  change (∫ y, Qu y*(η y*W y)+S₁ y ∂μ)-(∫ y, Qv y*(η y*W y)+S₂ y ∂μ) ≤ 0 at hi
  rw [← integral_sub hi₁ hi₂,integral_congr_ae (Eventually.of_forall he),
    integral_sub (f := fun y => -(Qw y*W y*η y)+S₁ y) (g := S₂) (hTi.neg.add hCi₁) hCi₂,
    integral_add (f := fun y => -(Qw y*W y*η y)) (g := S₁) hTi.neg hCi₁,integral_neg] at hi
  simpa only [Qw,W,S₁,S₂,Fu,Fv,H,B,d,μ] using hi

/-- Original-gradient monotonicity removes the nonnegative cap dissipation,
leaving the genuine two-source positive-part transport inequality. -/
theorem _root_.PParabolic.Supersolutions.Internal.Comparison.two_source_positive_cap_nonenergy_distribution {n : ℕ} (p : PParabolic.Exponent)
    {Ω : Set (PParabolic.Space n × ℝ)} {u v : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsWeakSubsolution p Ω u) (hv : PParabolic.IsWeakSupersolution p Ω v)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hc : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ Ω)
    (ε : ℝ) (hε : 0 < ε) (c : ℝ) (hcb : c < b)
    (η : PParabolic.Space n × ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a c) (hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1) :
    ∃ Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω u Gu ∧ PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω v Gv ∧
      Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (u y-v y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
      Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (u y-v y)*
        inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
      -(∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (u y-v y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)+
        (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (u y-v y)*inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤ 0 := by
  obtain ⟨Gu,Gv,hGu,hGv,hEi,hCu,hCv,hres⟩ := PParabolic.Supersolutions.Internal.Comparison.two_source_positive_cap_distribution p hu hv D hD hc a b hab hQ ε hε c hcb η hη hcη hsη hη01
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr (hc.isBounded.subset subset_closure).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure
    ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  have hcl : closure (PParabolic.spaceTimeCylinder D a b) = closure D ×ˢ Icc a b := by
    rw [PParabolic.spaceTimeCylinder,closure_prod_eq,closure_Ioo hab.ne]
  have hEu := hGu.2 D hD a b hab (hcl.symm ▸ hc.prod isCompact_Icc) (hcl ▸ hQ)
  have hEv := hGv.2 D hD a b hab (hcl.symm ▸ hc.prod isCompact_Icc) (hcl ▸ hQ)
  have hB : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η) p.q μ := by
    apply MemLp.of_eval_piLp
    intro i
    exact ((hη.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcη.fderiv_apply ℝ (PParabolic.FunctionSpaces.Internal.basisVec i,0))
  have hW : MemLp (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (u y-v y)) ∞ μ := by
    apply memLp_top_of_bound
      ((PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz ε).continuous.comp_aestronglyMeasurable
        (hEu.value_memLp.aestronglyMeasurable.sub hEv.value_memLp.aestronglyMeasurable)) ε
    filter_upwards with y
    change ‖min ε (max (u y-v y) 0)‖ ≤ ε
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min hε.le (le_max_right _ _))]
    exact min_le_left _ _
  let N := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (u y-v y)*inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)
  have hNi : Integrable N μ := by
    apply (((PParabolic.Equation.Internal.integrable_pFlux_inner p hEu.gradient_memLp hB).sub
      (PParabolic.Equation.Internal.integrable_pFlux_inner p hEv.gradient_memLp hB)).mul_of_top_right hW).congr
    filter_upwards with y
    change PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (u y-v y)*(inner ℝ (PParabolic.Equation.pFlux p (Gu y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)-
      inner ℝ (PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)) = N y
    dsimp only [N]
    rw [inner_sub_left]
  let g := fun y => η y • (if -ε < v y-u y ∧ v y-u y < 0 then -(Gv y-Gu y) else 0)+
    PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (u y-v y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y
  have hmono : (∫ y, N y ∂μ) ≤
      (∫ y, inner ℝ (PParabolic.Equation.pFlux p (Gu y)) (g y) ∂μ)-(∫ y, inner ℝ (PParabolic.Equation.pFlux p (Gv y)) (g y) ∂μ) := by
    rw [← integral_sub hCu hCv]
    apply integral_mono_ae hNi (hCu.sub hCv)
    filter_upwards with y
    change N y ≤ inner ℝ (PParabolic.Equation.pFlux p (Gu y)) (g y)-inner ℝ (PParabolic.Equation.pFlux p (Gv y)) (g y)
    dsimp only [N,g]
    by_cases h : -ε < v y-u y ∧ v y-u y < 0
    · rw [if_pos h,neg_sub]
      have hm := mul_nonneg (hη01 y).1 (PParabolic.Equation.Internal.pFlux_monotone p (Gu y) (Gv y))
      simp only [inner_add_right,inner_smul_right,inner_sub_left,inner_sub_right] at *
      nlinarith only [hm]
    · rw [if_neg h,smul_zero,zero_add]
      simp only [inner_smul_right,inner_sub_left]
      exact le_of_eq (by ring)
  refine ⟨Gu,Gv,hGu,hGv,hEi,hNi,?_⟩
  change -(∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (u y-v y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂μ)+
    (∫ y, inner ℝ (PParabolic.Equation.pFlux p (Gu y)) (g y) ∂μ)-(∫ y, inner ℝ (PParabolic.Equation.pFlux p (Gv y)) (g y) ∂μ) ≤ 0 at hres
  linarith only [hres,hmono]

/-- Actual constant shifts preserve the original open-cylinder subsolution,
through its raw local data; no shifted PDE is supplied as a premise. -/
theorem _root_.PParabolic.Supersolutions.Comparison.subsolution_add_const_on_cylinder {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {v : PParabolic.Space n × ℝ → ℝ}
    (hv : PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder D a b) v) (c : ℝ) :
    PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder D a b) (fun y => v y+c) := by
  obtain ⟨G,_hG,H⟩ := (PParabolic.IsWeakSubsolution.Internal.exists_local_cylinder (hu := hv))
  exact (PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution.Internal.toOpenDomain (h := ((PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution.Internal.add_const (h := H) c))))

/-- The positive-part transport inequality at ANY discrepancy level, from the
original two PDEs, retaining their actual separate nonlinear fluxes. -/
theorem _root_.PParabolic.Supersolutions.Internal.Comparison.two_source_shifted_positive_cap_distribution {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {a b : ℝ} {v u : PParabolic.Space n × ℝ → ℝ}
    (hv : PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder D a b) v) (hu : PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D a b) u)
    (V : Set (PParabolic.Space n)) (hV : IsOpen V) (hcV : IsCompact (closure V))
    (α β : ℝ) (hαβ : α < β) (hQ : closure V ×ˢ Icc α β ⊆ PParabolic.spaceTimeCylinder D a b)
    (δ ε : ℝ) (hε : 0 < ε) (c : ℝ) (hcb : c < β)
    (η : PParabolic.Space n × ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder V α c) (hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1) :
    ∃ Gv Gu : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.spaceTimeCylinder D a b) (fun y => v y-δ) Gv ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.spaceTimeCylinder D a b) u Gu ∧
      Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (v y-u y-δ)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V α β) ∧
      Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (v y-u y-δ)*inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V α β) ∧
      -(∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (v y-u y-δ)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V α β)+
        (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (v y-u y-δ)*inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V α β) ≤ 0 := by
  have hvδ : PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder D a b) (fun y => v y-δ) := by
    simpa only [sub_eq_add_neg] using PParabolic.Supersolutions.Comparison.subsolution_add_const_on_cylinder hv (-δ)
  have he (y : PParabolic.Space n × ℝ) : (v y-δ)-u y = v y-u y-δ := by ring
  simpa only [he] using PParabolic.Supersolutions.Internal.Comparison.two_source_positive_cap_nonenergy_distribution p hvδ hu V hV hcV α β hαβ hQ ε hε c hcb η hη hcη hsη hη01

/-- Original continuous boundary order creates an actual positive time collar
on which the prescribed positive discrepancy level is absent. -/
theorem _root_.PParabolic.Supersolutions.Internal.Comparison.exists_positive_discrepancy_bottom_gap {n : ℕ}
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (a b : ℝ) (hab : a < b) (v u : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b)) (huC : ContinuousOn u (closure D ×ˢ Icc a b))
    (hbd : ∀ y ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), v y ≤ u y)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ s : ℝ, a < s ∧ s < b ∧ ∀ y ∈ closure D ×ˢ Icc a s, v y-u y < δ := by
  obtain ⟨hK,hKD⟩ := PParabolic.Supersolutions.Internal.Comparison.positive_discrepancy_compact D ho hb a b v u hvC huC hbd δ hδ
  let K := (closure D ×ˢ Icc a b) ∩ (fun y => v y-u y) ⁻¹' Ici δ
  by_cases hne : K.Nonempty
  · have hT : IsCompact (Prod.snd '' K) := hK.image continuous_snd
    have hTne : (Prod.snd '' K).Nonempty := hne.image Prod.snd
    have hmin : a < sInf (Prod.snd '' K) := by
      obtain ⟨y,hy,he⟩ := hT.sInf_mem hTne
      rw [← he]
      exact (hKD hy).2
    let s := (a+min b (sInf (Prod.snd '' K)))/2
    have has : a < s := by dsimp only [s]; linarith only [lt_min hab hmin]
    have hsb : s < b := by
      have hm := min_le_left b (sInf (Prod.snd '' K))
      dsimp only [s]
      linarith only [hm,hab]
    refine ⟨s,has,hsb,?_⟩
    intro y hy
    by_contra hn
    have hyK : y ∈ K := ⟨⟨hy.1,hy.2.1,hy.2.2.trans hsb.le⟩,le_of_not_gt hn⟩
    have hm := csInf_le hT.bddBelow (mem_image_of_mem Prod.snd hyK)
    have hsmin := min_le_right b (sInf (Prod.snd '' K))
    dsimp only [s] at hy
    linarith only [hm,hy.2.2,hsmin,hmin]
  · refine ⟨(a+b)/2,by linarith only [hab],by linarith only [hab],?_⟩
    intro y hy
    by_contra hn
    apply hne
    exact ⟨y,⟨⟨hy.1,hy.2.1,hy.2.2.trans (by linarith only [hab])⟩,le_of_not_gt hn⟩⟩

/-- The original continuous boundary discrepancy produces a SMOOTH interior
cutoff with identically zero capped flux error at the selected level. -/
private theorem exists_smooth_discrepancy_cutoff_with_flux_zero {n : ℕ}
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (a b : ℝ) (v u : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b)) (huC : ContinuousOn u (closure D ×ˢ Icc a b))
    (hbd : ∀ y ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), v y ≤ u y)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ χ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ D ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ y ∈ closure D ×ˢ Icc a b, δ ≤ v y-u y → χ =ᶠ[𝓝 y.1] (fun _ => 1)) ∧
      ∀ (ε : ℝ), 0 < ε → ∀ y ∈ closure D ×ˢ Icc a b, ∀ F : PParabolic.HilbertVec n,
        PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (v y-u y-δ)*inner ℝ F (PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1) = 0 := by
  obtain ⟨hK,hKD⟩ := PParabolic.Supersolutions.Internal.Comparison.positive_discrepancy_compact D ho hb a b v u hvC huC hbd δ hδ
  let K := (closure D ×ˢ Icc a b) ∩ (fun y => v y-u y) ⁻¹' Ici δ
  obtain ⟨χ,hχ,hcχ,hsχ,hχ01,hχone⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff (hK.image continuous_fst) ho
    (by rintro x ⟨y,hy,rfl⟩; exact (hKD hy).1)
  have hone (y : PParabolic.Space n × ℝ) (hy : y ∈ closure D ×ˢ Icc a b) (hδy : δ ≤ v y-u y) :
      χ =ᶠ[𝓝 y.1] (fun _ => 1) :=
    eventually_nhdsSet_iff_forall.1 hχone y.1 ⟨y,⟨hy,hδy⟩,rfl⟩
  refine ⟨χ,hχ,hcχ,hsχ,hχ01,hone,?_⟩
  intro ε hε y hy F
  by_cases hhigh : δ ≤ v y-u y
  · have hgrad : PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1 = 0 := by
      apply PiLp.ext
      intro i
      change fderiv ℝ χ y.1 (PParabolic.FunctionSpaces.Internal.basisVec i) = 0
      rw [(hone y hy hhigh).fderiv_eq,fderiv_const_apply]
      rfl
    rw [hgrad,inner_zero_right,mul_zero]
  · rw [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,max_eq_right (by linarith only [lt_of_not_ge hhigh]),min_eq_right hε.le,zero_mul]

/-- Original continuous boundary order constructs a fixed spatial test that
eliminates the ENTIRE discrepancy flux term for every smooth temporal test.
The conclusion is a genuine time-distribution inequality on the original cylinder. -/
private theorem exists_positive_discrepancy_time_distribution {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D) (a b : ℝ) (hab : a < b)
    (v u : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b)) (huC : ContinuousOn u (closure D ×ˢ Icc a b))
    (hv : PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder D a b) v) (hu : PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D a b) u)
    (hbd : ∀ y ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), v y ≤ u y)
    (δ : ℝ) (hδ : 0 < δ) (ε : ℝ) (hε : 0 < ε) :
    ∃ χ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ D ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ y ∈ closure D ×ˢ Icc a b, δ ≤ v y-u y → χ =ᶠ[𝓝 y.1] (fun _ => 1)) ∧
      ∀ (ρ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) ρ → HasCompactSupport ρ → tsupport ρ ⊆ Ioo a b →
        (∀ t, 0 ≤ ρ t ∧ ρ t ≤ 1) →
        Integrable (fun y => χ y.1*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (v y-u y-δ)*deriv ρ y.2) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
        -(∫ y, χ y.1*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (v y-u y-δ)*deriv ρ y.2 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤ 0 := by
  obtain ⟨χ,hχ,hcχ,hsχ,hχ01,hone,hzero⟩ := exists_smooth_discrepancy_cutoff_with_flux_zero D ho hb a b v u hvC huC hbd δ hδ
  refine ⟨χ,hχ,hcχ,hsχ,hχ01,hone,?_⟩
  intro ρ hρ hcρ hsρ hρ01
  let η := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest χ ρ
  have hη := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.contDiff_productTest hχ hρ
  have hcη := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.hasCompactSupport_productTest hcχ hcρ
  have hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a b := fun y hy =>
    ⟨hsχ (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.tsupport_productTest hy).1,hsρ (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.tsupport_productTest hy).2⟩
  have hη01 (y : PParabolic.Space n × ℝ) : 0 ≤ η y ∧ η y ≤ 1 :=
    ⟨mul_nonneg (hχ01 y.1).1 (hρ01 y.2).1,
      (mul_le_of_le_one_right (hχ01 y.1).1 (hρ01 y.2).2).trans (hχ01 y.1).2⟩
  obtain ⟨V,hV,hcV,hVD,α,c,haα,hαc,hcb,hsV⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_enclosing_subcylinder ho hab hcη hsη
  let β := (c+b)/2
  have hcβ : c < β := by dsimp only [β]; linarith only [hcb]
  have hβb : β < b := by dsimp only [β]; linarith only [hcb]
  have hαβ : α < β := hαc.trans hcβ
  have hQ : closure V ×ˢ Icc α β ⊆ PParabolic.spaceTimeCylinder D a b := by
    rintro y ⟨hyV,hyt⟩
    exact ⟨hVD hyV,haα.trans_le hyt.1,hyt.2.trans_lt hβb⟩
  obtain ⟨Gv,Gu,_hGv,_hGu,hFi,_hSi,hres⟩ := PParabolic.Supersolutions.Internal.Comparison.two_source_shifted_positive_cap_distribution p hv hu V hV hcV
    α β hαβ hQ δ ε hε c hcβ η (hη.of_le (by simp)) hcη hsV hη01
  have hSzero : (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (v y-u y-δ)*inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y))
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V α β) = 0 := by
    apply integral_eq_zero_of_ae
    have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V α β = (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder V α β) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
      rfl
    rw [hμ]
    filter_upwards [ae_restrict_mem (hV.measurableSet.prod measurableSet_Ioo)] with y hy
    have hyC : y ∈ closure D ×ˢ Icc a b :=
      ⟨subset_closure (hVD (subset_closure hy.1)),haα.le.trans hy.2.1.le,hy.2.2.le.trans hβb.le⟩
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_spatialGradient hχ hρ,inner_smul_right]
    calc
      _ = ρ y.2*(PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (v y-u y-δ)*
        inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) (PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1)) := by ring
      _ = 0 := by rw [hzero ε hε y hyC,mul_zero]
  rw [hSzero,add_zero] at hres
  let F := fun y : PParabolic.Space n × ℝ => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (v y-u y-δ)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y
  have hsF : Function.support F ⊆ PParabolic.spaceTimeCylinder V α β := by
    intro y hy
    have hdt : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ≠ 0 := fun hz => hy (by dsimp only [F]; rw [hz,mul_zero])
    have hys := hsV (tsupport_fderiv_apply_subset (f := η) ℝ (0,1) (subset_tsupport _ hdt))
    exact ⟨hys.1,hys.2.1,hys.2.2.trans hcβ⟩
  have hFglobal : Integrable F (volume : Measure (PParabolic.Space n × ℝ)) := by
    apply (integrableOn_iff_integrable_of_support_subset (μ := (volume : Measure (PParabolic.Space n × ℝ))) hsF).mp
    simpa only [F,IntegrableOn,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,PParabolic.spaceTimeCylinder,Measure.prod_restrict,← Measure.volume_eq_prod] using hFi
  have hμD : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b = (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    rfl
  have hFV : (∫ y, F y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V α β) = ∫ y, F y := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    by_contra hn
    exact hy (hsF hn)
  have hFD : (∫ y, F y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) = ∫ y, F y := by
    rw [hμD]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    by_contra hn
    have h := hsF hn
    exact hy (hQ ⟨subset_closure h.1,h.2.1.le,h.2.2.le⟩)
  have he (y : PParabolic.Space n × ℝ) : F y = χ y.1*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (v y-u y-δ)*deriv ρ y.2 := by
    dsimp only [F,η]
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_timeDerivative hχ hρ]
    ring
  refine ⟨?_,?_⟩
  · exact (hFglobal.mono_measure (hμD.symm ▸ (Measure.restrict_le_self (s := PParabolic.spaceTimeCylinder D a b)))).congr (Eventually.of_forall he)
  · change -(∫ y, F y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V α β) ≤ 0 at hres
    rw [hFV,← hFD,integral_congr_ae (Eventually.of_forall he)] at hres
    exact hres

/-- An L1 function with nonpositive distributional derivative that vanishes in
a bottom collar is almost everywhere nonpositive. -/
private theorem ae_nonpos_of_time_distribution_bottom_zero {a b s : ℝ} (has : a < s)
    {F : ℝ → ℝ} (hF : Integrable F (volume.restrict (Ioo a b)))
    (hzero : ∀ t ∈ Ioo a s, F t = 0)
    (hdis : ∀ ρ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ → HasCompactSupport ρ →
      tsupport ρ ⊆ Ioo a b → (∀ t, 0 ≤ ρ t ∧ ρ t ≤ 1) →
      -(∫ t in Ioo a b, F t*deriv ρ t) ≤ 0) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), F t ≤ 0 := by
  filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.ae_tendsto_cappedEnergyTimeKernel_upper hF,ae_restrict_mem measurableSet_Ioo] with τ hlim hτ
  apply le_of_tendsto hlim
  let k := min (τ-a) (min (b-τ) ((s-a)/2))
  have hk : 0 < k := lt_min (sub_pos.mpr hτ.1) (lt_min (sub_pos.mpr hτ.2) (half_pos (sub_pos.mpr has)))
  have hsmall : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < k :=
    (eventually_lt_nhds hk).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hsmall] with ε hε hεk
  have heτ : ε < τ-a := hεk.trans_le (min_le_left _ _)
  have heb : ε < b-τ := hεk.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hes : ε < (s-a)/2 := hεk.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hgap : a+ε ≤ τ := by linarith only [heτ]
  have hupper : τ+ε < b := by linarith only [heb]
  obtain ⟨_hρ,hcρ,hsρ,hρ01⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_admissible hε hgap hupper
  have hd := hdis (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ ε) (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_contDiff a τ ε) hcρ hsρ hρ01
  have hsplit := (PParabolic.Equation.Internal.LocalEnergy.Weak.integral_cappedEnergyTimeWindow_deriv (τ := τ) hε hF).2.2
  have hb0 : (∫ t in Ioo a b, F t*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (a+ε-t)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    by_cases hK : PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (a+ε-t) = 0
    · rw [hK,mul_zero]
      rfl
    · have hsupport := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_support hε hK
      have hts : t < s := by linarith only [hsupport.1,hes]
      rw [hzero t ⟨ht.1,hts⟩,zero_mul]
      rfl
  rw [hb0] at hsplit
  linarith only [hd,hsplit]

/-- The two original PDEs and continuous boundary discrepancy give actual
interior order. All scalar time testing and all spatial cutoffs are constructed. -/
private theorem continuous_local_subsuper_order_interior {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D) (a b : ℝ) (hab : a < b)
    (v u : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b)) (huC : ContinuousOn u (closure D ×ˢ Icc a b))
    (hv : PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder D a b) v) (hu : PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D a b) u)
    (hbd : ∀ y ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), v y ≤ u y) :
    ∀ y ∈ PParabolic.spaceTimeCylinder D a b, v y ≤ u y := by
  intro y hy
  by_contra hn
  have hgap : 0 < v y-u y := sub_pos.mpr (lt_of_not_ge hn)
  let δ := (v y-u y)/2
  have hδ : 0 < δ := half_pos hgap
  obtain ⟨χ,hχ,hcχ,_hsχ,hχ01,hone,hdis⟩ := exists_positive_discrepancy_time_distribution p D ho hb a b hab v u hvC huC hv hu hbd δ hδ 1 zero_lt_one
  obtain ⟨s,has,_hsb,hbottom⟩ := PParabolic.Supersolutions.Internal.Comparison.exists_positive_discrepancy_bottom_gap D ho hb a b hab v u hvC huC hbd δ hδ
  let C := closure D ×ˢ Icc a b
  let f := fun z : PParabolic.Space n × ℝ => χ z.1*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (v z-u z-δ)
  let F := fun t : ℝ => ∫ x, f (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  have hC : IsCompact C := hb.isCompact_closure.prod isCompact_Icc
  have hfC : ContinuousOn f C := (hχ.continuous.comp continuous_fst).continuousOn.mul
    ((PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_contDiff 1).continuous.comp_continuousOn ((hvC.sub huC).sub continuousOn_const))
  have hΩC : PParabolic.spaceTimeCylinder D a b ⊆ C := fun z hz => ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
  have hμ : μ = (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b) := by
    change PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b = (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b)
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    rfl
  have hfi : Integrable f μ := by
    rw [hμ]
    exact (ContinuousOn.integrableOn_compact hC hfC).mono_set hΩC
  have hFi : Integrable F (volume.restrict (Ioo a b)) := hfi.integral_prod_right
  have hF0 : ∀ t ∈ Ioo a s, F t = 0 := by
    intro t ht
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    change χ x*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (v (x,t)-u (x,t)-δ) = 0
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_eq_zero_of_nonpos zero_le_one
      (by linarith only [hbottom (x,t) ⟨subset_closure hx,ht.1.le,ht.2.le⟩]),mul_zero]
  have hFd : ∀ ρ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ → HasCompactSupport ρ →
      tsupport ρ ⊆ Ioo a b → (∀ t, 0 ≤ ρ t ∧ ρ t ≤ 1) → -(∫ t in Ioo a b, F t*deriv ρ t) ≤ 0 := by
    intro ρ hρ hcρ hsρ hρ01
    obtain ⟨hri,hr⟩ := hdis ρ hρ hcρ hsρ hρ01
    have he : (∫ z, χ z.1*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (v z-u z-δ)*deriv ρ z.2 ∂μ) =
        ∫ t in Ioo a b, F t*deriv ρ t := by
      change (∫ z, χ z.1*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (v z-u z-δ)*deriv ρ z.2
        ∂(volume.restrict D).prod (volume.restrict (Ioo a b))) = _
      rw [integral_prod_symm _ hri]
      apply integral_congr_ae
      filter_upwards with t
      exact integral_mul_const (deriv ρ t) (fun x => f (x,t))
    rw [he] at hr
    exact hr
  have hFnp := ae_nonpos_of_time_distribution_bottom_zero has hFi hF0 hFd
  have hmass : (∫ z, f z ∂μ) ≤ 0 := by
    change (∫ z, f z ∂(volume.restrict D).prod (volume.restrict (Ioo a b))) ≤ 0
    rw [integral_prod_symm _ hfi]
    exact integral_nonpos_of_ae hFnp
  have hf0 (z : PParabolic.Space n × ℝ) : 0 ≤ f z := mul_nonneg (hχ01 z.1).1 (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg zero_le_one _)
  have hmass0 : (∫ z, f z ∂μ) = 0 := le_antisymm hmass (integral_nonneg hf0)
  have hae := (integral_eq_zero_iff_of_nonneg hf0 hfi).mp hmass0
  rw [hμ] at hae
  have hpoint := Measure.eqOn_open_of_ae_eq hae (ho.prod isOpen_Ioo) (hfC.mono hΩC) continuousOn_const
  have hyC := hΩC hy
  have hχy : χ y.1 = 1 := (hone y hyC (by dsimp only [δ]; linarith only [hgap])).self_of_nhds
  have he := hpoint hy
  change χ y.1*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (v y-u y-δ) = 0 at he
  rw [hχy,one_mul] at he
  have hp := PParabolic.Supersolutions.Internal.Comparison.cappedPositiveEnergy_pos zero_lt_one (show 0 < v y-u y-δ by dsimp only [δ]; linarith only [hgap])
  exact hp.ne' he

/-- Source order extends to the original closed cylinder by its own continuity,
including the entire terminal slice. No global boundary trace is used. -/
theorem _root_.PParabolic.Supersolutions.Internal.Comparison.continuous_local_subsuper_order {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D) (a b : ℝ) (hab : a < b)
    (v u : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b)) (huC : ContinuousOn u (closure D ×ˢ Icc a b))
    (hv : PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder D a b) v) (hu : PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D a b) u)
    (hbd : ∀ y ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), v y ≤ u y) :
    ∀ y ∈ closure D ×ˢ Icc a b, v y ≤ u y := by
  have hi := Wiener.Comparison.continuous_local_subsuper_order_interior p D ho hb a b hab v u hvC huC hv hu hbd
  have hcl : closure (PParabolic.spaceTimeCylinder D a b) = closure D ×ˢ Icc a b := by
    rw [PParabolic.spaceTimeCylinder,closure_prod_eq,closure_Ioo hab.ne]
  intro y hy
  have hym : y ∈ closure (PParabolic.spaceTimeCylinder D a b) := hcl.symm ▸ hy
  let : NeBot (𝓝[PParabolic.spaceTimeCylinder D a b] y) := mem_closure_iff_nhdsWithin_neBot.mp hym
  have hvlim : Tendsto v (𝓝[PParabolic.spaceTimeCylinder D a b] y) (𝓝 (v y)) :=
    (hvC y hy).mono (fun z hz => hcl ▸ subset_closure hz)
  have hulim : Tendsto u (𝓝[PParabolic.spaceTimeCylinder D a b] y) (𝓝 (u y)) :=
    (huC y hy).mono (fun z hz => hcl ▸ subset_closure hz)
  apply le_of_tendsto_of_tendsto hvlim hulim
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact hi z hz

/-- Local-energy comparison with no global Sobolev trace of the continuous data. -/
theorem _root_.PParabolic.Supersolutions.Internal.Comparison.continuous_local_cylinder_comparison {n : ℕ} (p : PParabolic.Exponent)
    (_hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (_hl : PParabolic.Analysis.HasLipschitzBoundary D) (a b : ℝ) (hab : a < b)
    (v u : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b))
    (huC : ContinuousOn u (closure D ×ˢ Icc a b))
    (hv : PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v)
    (hu : PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a b) u)
    (hbd : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), v z ≤ u z) :
    (∀ z ∈ closure D ×ˢ Icc a b, v z ≤ u z) ∧
    (PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) v →
      PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) u →
      (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), v z = u z) →
      ∀ z ∈ closure D ×ˢ Icc a b, v z = u z) := by
  have horder := PParabolic.Supersolutions.Internal.Comparison.continuous_local_subsuper_order p D ho hb a b hab v u hvC huC hv hu hbd
  refine ⟨horder,?_⟩
  intro hvSol huSol hboundary y hy
  obtain ⟨Gv,hGv,hev⟩ := hvSol.2
  obtain ⟨Gu,hGu,heu⟩ := huSol.2
  have hvSuper : PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D a b) v :=
    ⟨hvSol.1,Gv,hGv,fun φ _ => ge_of_eq (hev φ)⟩
  have huSub : PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder D a b) u :=
    ⟨huSol.1,Gu,hGu,fun φ _ => le_of_eq (heu φ)⟩
  have hreverse := PParabolic.Supersolutions.Internal.Comparison.continuous_local_subsuper_order p D ho hb a b hab u v huC hvC huSub hvSuper
    (fun z hz => (hboundary z hz).symm.le)
  exact le_antisymm (horder y hy) (hreverse y hy)

/-- Compatibility with the original dimension and nonquadratic hypotheses. -/
theorem _root_.PParabolic.Supersolutions.Internal.Legacy.Comparison.continuous_local_cylinder_comparison {n : ℕ} (_hn : 2 ≤ n) (p : PParabolic.Exponent)
    (_hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (_hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (_hl : PParabolic.Analysis.HasLipschitzBoundary D) (a b : ℝ) (hab : a < b)
    (v u : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b))
    (huC : ContinuousOn u (closure D ×ˢ Icc a b))
    (hv : PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v)
    (hu : PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a b) u)
    (hbd : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), v z ≤ u z) :
    (∀ z ∈ closure D ×ˢ Icc a b, v z ≤ u z) ∧
    (PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) v →
      PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) u →
      (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), v z = u z) →
      ∀ z ∈ closure D ×ˢ Icc a b, v z = u z) :=
  PParabolic.Supersolutions.Internal.Comparison.continuous_local_cylinder_comparison p _hp D ho hb _hl a b hab v u hvC huC hv hu hbd

/-- Comparison step of the Poisson modification, including the top by continuity. -/
theorem _root_.PParabolic.Supersolutions.Internal.Comparison.subsolution_le_box_replacement_general {n : ℕ} (p : PParabolic.Exponent)
    (_hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val)
    (lo hi : PParabolic.Space n) (_hbox : ∀ i, lo i < hi i) (a b : ℝ) (hab : a < b)
    (v q : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b))
    (hqC : ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b))
    (hv : PParabolic.IsWeakSubsolution p (PParabolic.Analysis.Comparison.comparisonBox lo hi a b) v)
    (hq : PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox lo hi a b) q)
    (hbd : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b, v z = q z) :
    ∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b, v z ≤ q z := by
  let E := PParabolic.Analysis.Comparison.spatialBox lo hi
  have hE : IsOpen E := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi
  have hbE : Bornology.IsBounded E := (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset subset_closure
  obtain ⟨Gq,hGq,heq⟩ := hq.2
  have hqSuper : PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder E a b) q :=
    ⟨hq.1,Gq,hGq,fun φ _ => ge_of_eq (heq φ)⟩
  exact PParabolic.Supersolutions.Internal.Comparison.continuous_local_subsuper_order p E hE hbE a b hab v q hvC hqC hv hqSuper (fun z hz => (hbd z hz).le)
/-- Compatibility with the original dimension and nonquadratic hypotheses. -/
theorem _root_.PParabolic.Supersolutions.Internal.Comparison.subsolution_le_box_replacement {n : ℕ} (_hn : 2 ≤ n) (p : PParabolic.Exponent)
    (_hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (_hp2 : p.val ≠ 2)
    (lo hi : PParabolic.Space n) (_hbox : ∀ i, lo i < hi i) (a b : ℝ) (hab : a < b)
    (v q : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b))
    (hqC : ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b))
    (hv : PParabolic.IsWeakSubsolution p (PParabolic.Analysis.Comparison.comparisonBox lo hi a b) v)
    (hq : PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox lo hi a b) q)
    (hbd : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b, v z = q z) :
    ∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b, v z ≤ q z :=
  PParabolic.Supersolutions.Internal.Comparison.subsolution_le_box_replacement_general p _hp lo hi _hbox a b hab v q hvC hqC hv hq hbd

end Wiener.Comparison
