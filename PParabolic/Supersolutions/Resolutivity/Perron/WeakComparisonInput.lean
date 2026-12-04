/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Source proof adapted from PParabolic/Supersolutions/LocalEnergy/Weak/CanonicalSource.lean. -/
module
public import PParabolic.Supersolutions.Capacity.CompactRieszMeasure
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Equation.Weak.CanonicalRepresentativePrelude
public import PParabolic.Supersolutions.LocalRestriction
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses
public import PParabolic.Regularity.LocalEnergy.Weak.CanonicalRepresentativeIdentification
public import PParabolic.Equation.Weak.CarrierAdapters
public import PParabolic.Supersolutions.Comparison.ContinuousLocalComparison
public import PParabolic.Equation.Evolution.PositivePartEnergyComparison
public import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
public section
noncomputable section
namespace Wiener.LocalEnergy.Weak
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal ContDiff

private theorem canonical_discrepancy_compact {n : ℕ}
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (a b : ℝ) (h : PParabolic.Space n × ℝ → ℝ) (w : PParabolic.Space n × ℝ → EReal)
    (hh : ContinuousOn h (closure D ×ˢ Icc a b))
    (hw : LowerSemicontinuousOn w (closure D ×ˢ Icc a b))
    (hbd : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), (h z : EReal) ≤ w z)
    (δ : ℝ) (hδ : 0 < δ) :
    let K := (closure D ×ˢ Icc a b) ∩ {z | (δ:EReal) ≤ (h z:EReal)-w z}
    IsCompact K ∧ K ⊆ D ×ˢ Ioi a := by
  let C := closure D ×ˢ Icc a b
  let d : PParabolic.Space n × ℝ → EReal := fun z => (h z:EReal)-w z
  have hC : IsCompact C := hb.isCompact_closure.prod isCompact_Icc
  have hn : UpperSemicontinuousOn (fun z => -w z) C :=
    (continuous_neg : Continuous (fun x : EReal => -x)).comp_lowerSemicontinuousOn_antitone
      hw EReal.neg_strictAnti.antitone
  have hd : UpperSemicontinuousOn d C := by
    exact (continuous_coe_real_ereal.comp_continuousOn hh).upperSemicontinuousOn.add' hn
      (fun z _ => EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _))
        (Or.inl (EReal.coe_ne_bot _)))
  have hclosed : IsClosed (C ∩ {z | (δ:EReal) ≤ d z}) := by
    apply isClosed_of_closure_subset
    intro z hz
    have hzC : z ∈ C := closure_minimal inter_subset_left hC.isClosed hz
    have hfreq : ∃ᶠ y in 𝓝[C] z, (δ:EReal) ≤ d y := by
      rw [frequently_nhdsWithin_iff]
      exact (mem_closure_iff_frequently.mp hz).mono fun y hy => ⟨hy.2,hy.1⟩
    exact ⟨hzC,(le_limsup_of_frequently_le' hfreq).trans
      (upperSemicontinuousWithinAt_iff_limsup_le.mp (hd z hzC))⟩
  refine ⟨hC.of_isClosed_subset hclosed inter_subset_left,?_⟩
  rintro z ⟨hz,hhigh⟩
  have hnot : z ∉ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b) := by
    intro hm
    have hpos : (0:EReal) < (δ:EReal) := by exact_mod_cast hδ
    exact not_lt_of_ge (hbd z hm) (EReal.sub_pos.mp (hpos.trans_le hhigh))
  have ht : a < z.2 := by
    apply lt_of_le_of_ne hz.2.1
    intro he
    exact hnot (Or.inl ⟨hz.1,he.symm⟩)
  have hx : z.1 ∈ D := by
    by_contra hx
    exact hnot (Or.inr ⟨by rw [ho.frontier_eq]; exact ⟨hz.1,hx⟩,hz.2⟩)
  exact ⟨hx,ht⟩

private theorem canonical_discrepancy_bottom_gap {n : ℕ}
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (a b : ℝ) (hab : a < b) (h : PParabolic.Space n × ℝ → ℝ) (w : PParabolic.Space n × ℝ → EReal)
    (hh : ContinuousOn h (closure D ×ˢ Icc a b))
    (hw : LowerSemicontinuousOn w (closure D ×ˢ Icc a b))
    (hbd : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), (h z:EReal) ≤ w z)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ s : ℝ, a < s ∧ s < b ∧
      ∀ z ∈ closure D ×ˢ Icc a s, (h z:EReal)-w z < (δ:EReal) := by
  obtain ⟨hK,hKD⟩ := canonical_discrepancy_compact D ho hb a b h w hh hw hbd δ hδ
  let K := (closure D ×ˢ Icc a b) ∩ {z | (δ:EReal) ≤ (h z:EReal)-w z}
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
    exact hne ⟨y,⟨⟨hy.1,hy.2.1,hy.2.2.trans (by linarith only [hab])⟩,le_of_not_gt hn⟩⟩

private theorem canonical_discrepancy_cutoff {n : ℕ}
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (a b : ℝ) (h : PParabolic.Space n × ℝ → ℝ) (w : PParabolic.Space n × ℝ → EReal)
    (hh : ContinuousOn h (closure D ×ˢ Icc a b))
    (hw : LowerSemicontinuousOn w (closure D ×ˢ Icc a b))
    (hbd : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), (h z:EReal) ≤ w z)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ χ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ D ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      ∀ z ∈ closure D ×ˢ Icc a b, (δ:EReal) ≤ (h z:EReal)-w z →
        χ =ᶠ[𝓝 z.1] (fun _ => 1) := by
  obtain ⟨hK,hKD⟩ := canonical_discrepancy_compact D ho hb a b h w hh hw hbd δ hδ
  let K := (closure D ×ˢ Icc a b) ∩ {z | (δ:EReal) ≤ (h z:EReal)-w z}
  obtain ⟨χ,hχ,hcχ,hsχ,hχ01,hχone⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff (hK.image continuous_fst) ho
    (by rintro x ⟨y,hy,rfl⟩; exact (hKD hy).1)
  exact ⟨χ,hχ,hcχ,hsχ,hχ01,fun y hy hhigh =>
    eventually_nhdsSet_iff_forall.1 hχone y.1 ⟨y,⟨hy,hhigh⟩,rfl⟩⟩


open LocalEnergy.Weak

private theorem canonical_discrepancy_time_distribution {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D) (a b : ℝ) (hab : a < b)
    (v u : PParabolic.Space n × ℝ → ℝ) (w : PParabolic.Space n × ℝ → EReal)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b))
    (hwC : LowerSemicontinuousOn w (closure D ×ˢ Icc a b))
    (hv : PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder D a b) v)
    (hu : PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D a b) u)
    (hAE : ∀ᵐ y ∂volume.restrict (PParabolic.spaceTimeCylinder D a b), w y = (u y:EReal))
    (hbd : ∀ y ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), (v y:EReal) ≤ w y)
    (δ : ℝ) (hδ : 0 < δ) (ε : ℝ) (hε : 0 < ε) :
    ∃ χ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ D ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ y ∈ closure D ×ˢ Icc a b, (δ:EReal) ≤ (v y:EReal)-w y →
        χ =ᶠ[𝓝 y.1] (fun _ => 1)) ∧
      ∀ (ρ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) ρ → HasCompactSupport ρ → tsupport ρ ⊆ Ioo a b →
        (∀ t, 0 ≤ ρ t ∧ ρ t ≤ 1) →
        Integrable (fun y => χ y.1*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (v y-u y-δ)*deriv ρ y.2) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
        -(∫ y, χ y.1*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (v y-u y-δ)*deriv ρ y.2 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤ 0 := by
  obtain ⟨χ,hχ,hcχ,hsχ,hχ01,hone⟩ := canonical_discrepancy_cutoff D ho hb a b v w hvC hwC hbd δ hδ
  have hzero (ε : ℝ) (hε : 0 < ε) (y : PParabolic.Space n × ℝ)
      (hy : y ∈ closure D ×ˢ Icc a b) (hyEq : w y = (u y:EReal)) (F : PParabolic.HilbertVec n) :
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (v y-u y-δ)*inner ℝ F (PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1) = 0 := by
    by_cases hhigh : δ ≤ v y-u y
    · have hhighE : (δ:EReal) ≤ (v y:EReal)-w y := by
        rw [hyEq,← EReal.coe_sub]
        exact EReal.coe_le_coe_iff.mpr hhigh
      have hgrad : PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1 = 0 := by
        apply PiLp.ext
        intro i
        change fderiv ℝ χ y.1 (PParabolic.FunctionSpaces.Internal.basisVec i) = 0
        rw [(hone y hy hhighE).fderiv_eq,fderiv_const_apply]
        rfl
      rw [hgrad,inner_zero_right,mul_zero]
    · rw [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,max_eq_right (by linarith only [lt_of_not_ge hhigh]),min_eq_right hε.le,zero_mul]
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
    have hsmall : PParabolic.spaceTimeCylinder V α β ⊆ PParabolic.spaceTimeCylinder D a b := fun y hy =>
      hQ ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩
    have hae : ∀ᵐ y ∂volume.restrict (PParabolic.spaceTimeCylinder V α β), w y = (u y:EReal) :=
      hAE.filter_mono (ae_mono (Measure.restrict_mono hsmall le_rfl))
    filter_upwards [ae_restrict_mem (hV.measurableSet.prod measurableSet_Ioo),hae] with y hy hyEq
    have hyC : y ∈ closure D ×ˢ Icc a b :=
      ⟨subset_closure (hVD (subset_closure hy.1)),haα.le.trans hy.2.1.le,hy.2.2.le.trans hβb.le⟩
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_spatialGradient hχ hρ,inner_smul_right]
    calc
      _ = ρ y.2*(PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (v y-u y-δ)*
        inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) (PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1)) := by ring
      _ = 0 := by rw [hzero ε hε y hyC hyEq,mul_zero]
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

private theorem ae_nonpos_of_time_distribution_bottom_zero_ae {a b s : ℝ} (has : a < s)
    {F : ℝ → ℝ} (hF : Integrable F (volume.restrict (Ioo a b)))
    (hzero : ∀ᵐ t ∂volume.restrict (Ioo a b), t < s → F t = 0)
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
    filter_upwards [ae_restrict_mem measurableSet_Ioo,hzero] with t ht hz
    by_cases hK : PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (a+ε-t) = 0
    · rw [hK,mul_zero]
      rfl
    · have hsupport := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_support hε hK
      have hts : t < s := by linarith only [hsupport.1,hes]
      rw [hz hts,zero_mul]
      rfl
  rw [hb0] at hsplit
  linarith only [hd,hsplit]



private theorem perron_actual_discrepancy_distribution {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u) (w : PParabolic.Space n × ℝ → EReal)
    (hw : LowerSemicontinuousOn w U)
    (hAE : ∀ᵐ y ∂volume.restrict U, w y = (u y:EReal))
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (a b : ℝ) (hab : a < b) (hCU : closure D ×ˢ Icc a b ⊆ U)
    (v : PParabolic.Space n × ℝ → ℝ) (hvC : ContinuousOn v (closure D ×ˢ Icc a b))
    (hv : PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder D a b) v)
    (hbd : ∀ y ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), (v y:EReal) ≤ w y) (δ : ℝ) (hδ : 0 < δ) :
    ∃ χ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ D ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ y ∈ closure D ×ˢ Icc a b, (δ:EReal) ≤ (v y:EReal)-w y →
        χ =ᶠ[𝓝 y.1] (fun _ => 1)) ∧
      (∀ ρ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ → HasCompactSupport ρ →
        tsupport ρ ⊆ Ioo a b → (∀ t, 0 ≤ ρ t ∧ ρ t ≤ 1) →
        -(∫ t in Ioo a b, (∫ x, χ x*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1
          (v (x,t)-u (x,t)-δ) ∂PParabolic.FunctionSpaces.spatialMeasure D)*deriv ρ t) ≤ 0) ∧
      Integrable (fun t => ∫ x, χ x*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1
        (v (x,t)-u (x,t)-δ) ∂PParabolic.FunctionSpaces.spatialMeasure D) (volume.restrict (Ioo a b)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (∫ x, χ x*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (v (x,t)-u (x,t)-δ) ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ 0) := by
  let C := closure D ×ˢ Icc a b
  let Q := PParabolic.spaceTimeCylinder D a b
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  have hC : IsCompact C := hb.isCompact_closure.prod isCompact_Icc
  have hQC : Q ⊆ C := fun z hz => ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
  have hQU : Q ⊆ U := hQC.trans hCU
  have hQ : IsOpen Q := ho.prod isOpen_Ioo
  have hμ : μ = volume.restrict Q := by
    change PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b = volume.restrict (PParabolic.spaceTimeCylinder D a b)
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    rfl
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  have hAEQ : ∀ᵐ y ∂volume.restrict Q, w y = (u y:EReal) :=
    hAE.filter_mono (ae_mono (Measure.restrict_mono hQU le_rfl))
  have hAEμ : ∀ᵐ y ∂μ, w y = (u y:EReal) := by rwa [hμ]
  have huQ := PParabolic.IsWeakSupersolution.restrict_open p U Q hU hQ hQU u hu
  obtain ⟨Gu,hGu,_hsign⟩ := hu.2
  have hRaw := PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy hu.1.1 hGu
  have huI : Integrable u μ :=
    (hRaw.2.2 D ho hb.isCompact_closure a b hab hCU).value_memLp.integrable p.q_one_lt.le
  have hvI : Integrable v μ := by
    rw [hμ]
    exact (ContinuousOn.integrableOn_compact hC hvC).mono_set hQC
  obtain ⟨χ,hχ,hcχ,hsχ,hχ01,hone,hdis⟩ := canonical_discrepancy_time_distribution p
    D ho hb a b hab v u w hvC (hw.mono hCU) hv huQ hAEQ hbd δ hδ 1 zero_lt_one
  obtain ⟨s,has,_hsb,hbottom⟩ := canonical_discrepancy_bottom_gap D ho hb a b hab v w
    hvC (hw.mono hCU) hbd δ hδ
  let f : PParabolic.Space n × ℝ → ℝ := fun z => χ z.1*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (v z-u z-δ)
  let F : ℝ → ℝ := fun t => ∫ x, f (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D
  have hEi : Integrable (fun z => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (v z-u z-δ)) μ := by
    have hh := PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_cappedPositiveEnergy_of_integrable (huI.sub hvI) (-δ) 1 zero_le_one
    convert hh using 1
    funext z
    congr 1
    change v z-u z-δ = -δ-(u z-v z)
    ring
  have hfi : Integrable f μ := hEi.bdd_mul
    ((hχ.continuous.comp continuous_fst).aestronglyMeasurable)
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hχ01 z.1).1]
      exact (hχ01 z.1).2)
  have hFi : Integrable F (volume.restrict (Ioo a b)) := hfi.integral_prod_right
  have hF0 : ∀ᵐ t ∂volume.restrict (Ioo a b), t < s → F t = 0 := by
    filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hAEμ,
      ae_restrict_mem measurableSet_Ioo] with t ht htI hts
    apply integral_eq_zero_of_ae
    filter_upwards [ht,ae_restrict_mem ho.measurableSet] with x hxEq hx
    have hlow := hbottom (x,t) ⟨subset_closure hx,htI.1.le,hts.le⟩
    rw [hxEq,← EReal.coe_sub,EReal.coe_lt_coe_iff] at hlow
    change χ x*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (v (x,t)-u (x,t)-δ) = 0
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_eq_zero_of_nonpos zero_le_one (by linarith),mul_zero]
  have hFd : ∀ ρ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ → HasCompactSupport ρ →
      tsupport ρ ⊆ Ioo a b → (∀ t, 0 ≤ ρ t ∧ ρ t ≤ 1) →
      -(∫ t in Ioo a b, F t*deriv ρ t) ≤ 0 := by
    intro ρ hρ hcρ hsρ hρ01
    obtain ⟨hri,hr⟩ := hdis ρ hρ hcρ hsρ hρ01
    have he : (∫ z, χ z.1*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (v z-u z-δ)*deriv ρ z.2 ∂μ) =
        ∫ t in Ioo a b, F t*deriv ρ t := by
      change (∫ z, χ z.1*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (v z-u z-δ)*deriv ρ z.2
        ∂(volume.restrict D).prod (volume.restrict (Ioo a b))) = _
      rw [integral_prod_symm _ hri]
      apply integral_congr_ae
      exact Eventually.of_forall fun t => integral_mul_const (deriv ρ t) (fun x => f (x,t))
    rw [he] at hr
    exact hr
  have hFnp := ae_nonpos_of_time_distribution_bottom_zero_ae has hFi hF0 hFd
  exact ⟨χ,hχ,hcχ,hsχ,hχ01,hone,hFd,hFi,hFnp⟩
end Wiener.LocalEnergy.Weak
