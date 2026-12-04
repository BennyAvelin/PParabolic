/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandTimeSmoothing
public import PParabolic.Equation.Weak.Basic.Definitions
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Necessity.DifferenceEnergy.RawProfiles

/-! Compact time convolution preserves common zero-trace Sobolev slices. -/

public section

noncomputable section

open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal
set_option linter.style.haveILetI false

namespace PParabolic.FunctionSpaces.Evolution

private theorem height_mass_integral_eq_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ} {κ : ℝ → ℝ}
    (hκ : ∀ s, s ∉ Icc (-h) h → κ s = 0) (F : ℝ → E) :
    (∫ s, κ s • F s) = ∫ s in Icc (-h) h, κ s • F s := by
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs : s ∈ Icc (-h) h
  · simp [hs]
  · simp [hs, hκ s hs]

/-- Time convolution with the stated zero extension preserves the common
`W10pFunction` representative of the value and gradient slices. -/
theorem exists_common_sobolev_slice_at_each_time_of_time_convolution
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) {b T : ℝ}
    (f : PParabolic.Space n × ℝ → ℝ)
    (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hf : MemLp f p.q (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hg : MemLp g p.q (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ∃ v : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => f (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          v.toW1pFunction.toFun ∧
        (fun x => g (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => PParabolic.HilbertVec.ofVec (v.toW1pFunction.grad x)))
    (h : ℝ) (hh : 0 < h) :
    ∀ t, ∃ v : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => ∫ s : ℝ,
        PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ⟨h,hh⟩ s *
          (PParabolic.spaceTimeCylinder D b T).indicator f (x,t-s)) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure D] v.toW1pFunction.toFun ∧
      (fun x => ∫ s : ℝ,
        PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ⟨h,hh⟩ s •
          (PParabolic.spaceTimeCylinder D b T).indicator g (x,t-s)) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => PParabolic.HilbertVec.ofVec (v.toW1pFunction.grad x)) := by
  classical
  let Q := PParabolic.spaceTimeCylinder D b T
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let κ : ℝ → ℝ := PParabolic.FunctionSpaces.Internal.Evolution.timeKernel ⟨h,hh⟩
  let fExt : PParabolic.Space n × ℝ → ℝ := Q.indicator f
  let gExt : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := Q.indicator g
  have hQmeas : MeasurableSet Q := hD.measurableSet.prod measurableSet_Ioo
  have hQmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict Q := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    rfl
  have hfeq : fExt =ᵐ[volume.restrict Q] f := by
    filter_upwards [ae_restrict_mem hQmeas] with z hz
    exact Set.indicator_of_mem hz f
  have hgeq : gExt =ᵐ[volume.restrict Q] g := by
    filter_upwards [ae_restrict_mem hQmeas] with z hz
    exact Set.indicator_of_mem hz g
  have hfExt : MemLp fExt p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    rw [hQmeasure]
    exact (memLp_congr_ae hfeq).mpr hf
  have hgExt : MemLp gExt p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    rw [hQmeasure]
    exact (memLp_congr_ae hgeq).mpr hg
  have htraceExt : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ∃ v : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => fExt (x,t)) =ᵐ[μ] v.toW1pFunction.toFun ∧
        (fun x i => gExt (x,t) i) =ᵐ[μ]
          (fun x i => v.toW1pFunction.grad x i) := by
    filter_upwards [htrace, ae_restrict_mem measurableSet_Ioo] with t ht htin
    obtain ⟨v,hv,hd⟩ := ht
    refine ⟨v, ?_, ?_⟩
    · filter_upwards [ae_restrict_mem hD.measurableSet, hv] with x hxin hx
      have hxt : (x,t) ∈ Q := ⟨hxin, htin⟩
      simpa only [fExt, Set.indicator_of_mem hxt] using hx
    · filter_upwards [ae_restrict_mem hD.measurableSet, hd] with x hxin hx
      have hxt : (x,t) ∈ Q := ⟨hxin, htin⟩
      have hval : gExt (x,t) = PParabolic.HilbertVec.ofVec (v.toW1pFunction.grad x) := by
        simpa only [gExt, Set.indicator_of_mem hxt] using hx
      funext i
      rw [hval]
  obtain ⟨Z,hZ,hZout,hZsec⟩ :=
    PParabolic.Existence.Internal.exists_global_raw_zeroTrace_profile p D hD b T
      fExt gExt hfExt hgExt htraceExt
  have hfExtSections : ∀ z : PParabolic.Space n × ℝ,
      (Set.univ ×ˢ Ioo b T).indicator fExt z = fExt z := by
    rintro ⟨x,t⟩
    by_cases ht : t ∈ Ioo b T
    · simp [ht]
    · have hz : fExt (x,t) = 0 := by
        simp [fExt, Q, PParabolic.spaceTimeCylinder, ht]
      simp [ht,hz]
  have hgExtSections : ∀ z : PParabolic.Space n × ℝ,
      (Set.univ ×ˢ Ioo b T).indicator gExt z = gExt z := by
    rintro ⟨x,t⟩
    by_cases ht : t ∈ Ioo b T
    · simp [ht]
    · have hz : gExt (x,t) = 0 := by
        simp [gExt, Q, PParabolic.spaceTimeCylinder, ht]
      simp [ht,hz]
  let E := PParabolic.FunctionSpaces.zeroTraceGraph p hD
  let valueProjection : E →L[ℝ] Lp ℝ p.q μ :=
    (WithLp.fstL p.q ℝ _ _).comp E.subtypeL
  let gradientProjection : E →L[ℝ] Lp (PParabolic.HilbertVec n) p.q μ :=
    (WithLp.sndL p.q ℝ _ _).comp E.subtypeL
  intro t
  have hκcont : Continuous κ :=
    (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel ⟨h,hh⟩).continuous
  have hκsupp : HasCompactSupport κ :=
    PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel ⟨h,hh⟩
  have hκnonzero : ∀ s, κ s ≠ 0 → s ∈ Icc (-h) h := by
    intro s hs
    have hs' : s ∈ Function.support κ := Function.mem_support.mpr hs
    have hs'' : s ∈ Ioo (-h) h := by
      simpa only [κ, PParabolic.FunctionSpaces.Internal.Evolution.support_timeKernel,
        Subtype.coe_mk] using hs'
    exact Ioo_subset_Icc_self hs''
  have hκzero : ∀ s, s ∉ Icc (-h) h → κ s = 0 := by
    intro s hs
    by_contra hne
    exact hs (hκnonzero s hne)
  obtain ⟨C,hκbound⟩ := hκcont.norm.bddAbove_range_of_hasCompactSupport hκsupp.norm
  letI : ENNReal.HolderTriple ∞ p.q p.q :=
    (ENNReal.holderTriple_iff ∞ p.q p.q).2 (by simp)
  have hsub : MeasurePreserving (fun s : ℝ => t - s) volume volume := by
    convert (measurePreserving_add_left volume t).comp
      (Measure.measurePreserving_neg volume) using 1
    funext s
    simp [sub_eq_add_neg]
  have hshift : MeasurePreserving (fun z : PParabolic.Space n × ℝ => (z.1,t-z.2))
      (μ.prod volume) (μ.prod volume) := by
    convert MeasurePreserving.prod (MeasurePreserving.id μ) hsub using 1
    funext z
    exact Prod.ext rfl rfl
  have hfExtProduct : MemLp fExt p.q (μ.prod volume) := by
    apply (memLp_indicator_iff_restrict hQmeas).2
    have hrestrict : (μ.prod volume).restrict Q = volume.restrict Q := by
      dsimp [μ, PParabolic.FunctionSpaces.spatialMeasure]
      rw [show Q = D ×ˢ Ioo b T by rfl, ← Measure.prod_restrict]
      simp only [Measure.restrict_restrict_of_subset (subset_rfl : D ⊆ D)]
      rw [Measure.prod_restrict]
      rfl
    rw [hrestrict]
    exact hf
  have hgExtProduct : MemLp gExt p.q (μ.prod volume) := by
    apply (memLp_indicator_iff_restrict hQmeas).2
    have hrestrict : (μ.prod volume).restrict Q = volume.restrict Q := by
      dsimp [μ, PParabolic.FunctionSpaces.spatialMeasure]
      rw [show Q = D ×ˢ Ioo b T by rfl, ← Measure.prod_restrict]
      simp only [Measure.restrict_restrict_of_subset (subset_rfl : D ⊆ D)]
      rw [Measure.prod_restrict]
      rfl
    rw [hrestrict]
    exact hg
  have hκprod (ν : Measure ℝ) [IsFiniteMeasure ν] :
      MemLp (fun z : PParabolic.Space n × ℝ => κ z.2) ∞ (μ.prod ν) := by
    apply memLp_top_of_bound (hκcont.comp continuous_snd).aestronglyMeasurable C
    filter_upwards with z
    exact hκbound (mem_range_self z.2)
  have hsection :
      ∀ᵐ s ∂volume,
        ((Z (t-s)).val.fst : PParabolic.Space n → ℝ) =ᵐ[μ]
          (fun x => fExt (x,t-s)) ∧
        ((Z (t-s)).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μ]
          (fun x => gExt (x,t-s)) := by
    have hpull := (volume.measurePreserving_sub_left t).quasiMeasurePreserving.ae hZsec
    filter_upwards [hpull] with s hs
    simpa only [hfExtSections, hgExtSections] using hs
  have hsectionIcc :
      ∀ᵐ s ∂volume.restrict (Icc (-h) h),
        ((Z (t-s)).val.fst : PParabolic.Space n → ℝ) =ᵐ[μ]
          (fun x => fExt (x,t-s)) ∧
        ((Z (t-s)).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μ]
          (fun x => gExt (x,t-s)) :=
    ae_restrict_of_ae hsection
  have hkernelNorm (ν : Measure ℝ) [IsFiniteMeasure ν] :
      MemLp (fun z : PParabolic.Space n × ℝ => κ z.2) ∞ (μ.prod ν) :=
    hκprod ν
  have hrawValue :
      MemLp (fun z : PParabolic.Space n × ℝ =>
        κ z.2 * fExt (z.1,t-z.2)) p.q
        (μ.prod (volume.restrict (Icc (-h) h))) := by
    have hshifted := hfExtProduct.comp_measurePreserving hshift
    have hrestricted : MemLp (fun z : PParabolic.Space n × ℝ =>
        fExt (z.1,t-z.2)) p.q
        (μ.prod (volume.restrict (Icc (-h) h))) :=
      hshifted.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    change MemLp
      ((fun z : PParabolic.Space n × ℝ => κ z.2) *
        (fun z => fExt (z.1,t-z.2))) p.q
      (μ.prod (volume.restrict (Icc (-h) h)))
    exact hrestricted.smul (p := ∞) (q := p.q) (r := p.q)
      (hkernelNorm (volume.restrict (Icc (-h) h)))
  have hrawGradient :
      MemLp (fun z : PParabolic.Space n × ℝ =>
        κ z.2 • gExt (z.1,t-z.2)) p.q
        (μ.prod (volume.restrict (Icc (-h) h))) := by
    have hshifted := hgExtProduct.comp_measurePreserving hshift
    have hrestricted : MemLp (fun z : PParabolic.Space n × ℝ =>
        gExt (z.1,t-z.2)) p.q
        (μ.prod (volume.restrict (Icc (-h) h))) :=
      hshifted.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    change MemLp
      ((fun z : PParabolic.Space n × ℝ => κ z.2) •
        (fun z => gExt (z.1,t-z.2))) p.q
      (μ.prod (volume.restrict (Icc (-h) h)))
    exact hrestricted.smul (p := ∞) (q := p.q) (r := p.q)
      (hkernelNorm (volume.restrict (Icc (-h) h)))
  have hkernelIntegrable :
      Integrable (fun s : ℝ => κ s • Z (t-s)) volume := by
    exact hκsupp.convolutionExists_left (lsmul ℝ ℝ) hκcont
      (hZ.locallyIntegrable Fact.out) t
  have hvalueIntegral :
      ((valueProjection (∫ s in Icc (-h) h, κ s • Z (t-s)) :
        Lp ℝ p.q μ) : PParabolic.Space n → ℝ) =ᵐ[μ]
        (fun x => ∫ s in Icc (-h) h, κ s * fExt (x,t-s)) := by
    let ν := volume.restrict (Icc (-h) h)
    let F : ℝ → Lp ℝ p.q μ := fun s => κ s • valueProjection (Z (t-s))
    have hY : Integrable (fun s : ℝ => κ s • Z (t-s)) ν :=
      hkernelIntegrable.mono_measure Measure.restrict_le_self
    have hF : Integrable F ν := by
      have hmap := valueProjection.integrable_comp hY
      simpa only [F, map_smul] using hmap
    have hsections : ∀ᵐ s ∂ν,
        (F s : PParabolic.Space n → ℝ) =ᵐ[μ]
          (fun x => κ s * fExt (x,t-s)) := by
      filter_upwards [hsectionIcc] with s hs
      filter_upwards [Lp.coeFn_smul (κ s) (valueProjection (Z (t-s))), hs.1]
        with x hsmul hsec
      have hsec' : valueProjection (Z (t-s)) x = fExt (x,t-s) := by
        change (Z (t-s)).val.fst x = fExt (x,t-s)
        exact hsec
      calc
        F s x = κ s • valueProjection (Z (t-s)) x := hsmul
        _ = κ s * valueProjection (Z (t-s)) x := by rw [smul_eq_mul]
        _ = κ s * fExt (x,t-s) := by rw [hsec']
    have hrep :=
      PParabolic.Existence.Internal.integral_Lp_sections_sigmaFinite p
        (ν := ν) (f := fun z : PParabolic.Space n × ℝ =>
          κ z.2 * fExt (z.1,t-z.2)) (F := F)
        hrawValue hF hsections
    have hmap : valueProjection (∫ s in Icc (-h) h, κ s • Z (t-s)) =
        ∫ s, F s ∂ν := by
      calc
        valueProjection (∫ s in Icc (-h) h, κ s • Z (t-s)) =
            ∫ s in Icc (-h) h, valueProjection (κ s • Z (t-s)) :=
              (valueProjection.integral_comp_comm hY).symm
        _ = ∫ s, F s ∂ν := by
          apply integral_congr_ae
          filter_upwards with s
          rfl
    have hmapAE := Lp.ext_iff.mp hmap
    filter_upwards [hmapAE,hrep] with x hx hy
    exact hx.trans hy
  have hgradientIntegral :
      ((gradientProjection (∫ s in Icc (-h) h, κ s • Z (t-s)) :
        Lp (PParabolic.HilbertVec n) p.q μ) :
          PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μ]
        (fun x => ∫ s in Icc (-h) h, κ s • gExt (x,t-s)) := by
    let ν := volume.restrict (Icc (-h) h)
    let F : ℝ → Lp (PParabolic.HilbertVec n) p.q μ :=
      fun s => κ s • gradientProjection (Z (t-s))
    have hY : Integrable (fun s : ℝ => κ s • Z (t-s)) ν :=
      hkernelIntegrable.mono_measure Measure.restrict_le_self
    have hF : Integrable F ν := by
      have hmap := gradientProjection.integrable_comp hY
      simpa only [F, map_smul] using hmap
    have hsections : ∀ᵐ s ∂ν,
        (F s : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μ]
          (fun x => κ s • gExt (x,t-s)) := by
      filter_upwards [hsectionIcc] with s hs
      filter_upwards [Lp.coeFn_smul (κ s) (gradientProjection (Z (t-s))), hs.2]
        with x hsmul hsec
      have hsec' : gradientProjection (Z (t-s)) x = gExt (x,t-s) := by
        change (Z (t-s)).val.snd x = gExt (x,t-s)
        exact hsec
      calc
        F s x = κ s • gradientProjection (Z (t-s)) x := hsmul
        _ = κ s • gExt (x,t-s) := by rw [hsec']
    have hrep :=
      PParabolic.Existence.Internal.integral_Lp_sections_sigmaFinite p
        (ν := ν) (f := fun z : PParabolic.Space n × ℝ =>
          κ z.2 • gExt (z.1,t-z.2)) (F := F)
        hrawGradient hF hsections
    have hmap : gradientProjection (∫ s in Icc (-h) h, κ s • Z (t-s)) =
        ∫ s, F s ∂ν := by
      calc
        gradientProjection (∫ s in Icc (-h) h, κ s • Z (t-s)) =
            ∫ s in Icc (-h) h, gradientProjection (κ s • Z (t-s)) :=
              (gradientProjection.integral_comp_comm hY).symm
        _ = ∫ s, F s ∂ν := by
          apply integral_congr_ae
          filter_upwards with s
          rfl
    have hmapAE := Lp.ext_iff.mp hmap
    filter_upwards [hmapAE,hrep] with x hx hy
    exact hx.trans hy
  let Y : PParabolic.FunctionSpaces.ZeroTraceClass p hD :=
    ∫ s in Icc (-h) h, κ s • Z (t-s)
  obtain ⟨v,hv,hg⟩ := Y.property
  refine ⟨v, ?_, ?_⟩
  · have hval := hvalueIntegral
    filter_upwards [hval,hv] with x hx hvx
    calc
      (∫ s : ℝ, κ s * fExt (x,t-s)) =
          ∫ s in Icc (-h) h, κ s * fExt (x,t-s) := by
            simpa only [smul_eq_mul] using
              height_mass_integral_eq_Icc hκzero (fun s => fExt (x,t-s))
      _ = (Y.val.fst : PParabolic.Space n → ℝ) x := hx.symm
      _ = v.toW1pFunction.toFun x := hvx
  · have hgrad := hgradientIntegral
    filter_upwards [hgrad,hg] with x hx hgx
    calc
      (∫ s : ℝ, κ s • gExt (x,t-s)) =
          ∫ s in Icc (-h) h, κ s • gExt (x,t-s) :=
            height_mass_integral_eq_Icc hκzero (fun s => gExt (x,t-s))
      _ = (Y.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) x := hx.symm
      _ = PParabolic.HilbertVec.ofVec (v.toW1pFunction.grad x) := hgx


end PParabolic.FunctionSpaces.Evolution

end
