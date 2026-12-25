/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
public import PParabolic.Equation.Weak.Basic.MeasureAdapters
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses
public import PParabolic.Analysis.ConjugateExponent
public import PParabolic.Equation.Weak.Testing.IntegralSections
public import PParabolic.Equation.Weak.AveragedResidual.Pairing
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener

/-- An `L^p` function on a space-time cylinder has almost-everywhere spatial
sections in the corresponding `L^p` space. -/
theorem _root_.PParabolic.Existence.Internal.exists_raw_lp_sections_unbounded {n : ℕ} (D : Set (PParabolic.Space n)) (b T : ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (p : PParabolic.Exponent) (f : PParabolic.Space n × ℝ → E)
    (hf : MemLp f p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) :
    ∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp E p.q (PParabolic.FunctionSpaces.spatialMeasure D),
      MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (z t : PParabolic.Space n → E) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => f (x,t.val) := by
  obtain ⟨e,he,_⟩ := PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_spaceTimeLp_isometry D b T
    (E := E) p.q p.q_lt_top.ne
  have hft := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr hf
  let F := hft.toLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f (y.1,y.2.val))
  refine ⟨e F,Lp.memLp _,?_⟩
  have hs := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hft.coeFn_toLp
  filter_upwards [he F,hs] with t ht hst
  exact ht.trans hst

/-- Assuming the space-time membership hypotheses `hw` and `hg` and the
almost-everywhere zero-trace section property `htrace`, the raw sections form
a global zero-trace Bochner profile on arbitrary `D`. -/
theorem _root_.PParabolic.Existence.Internal.exists_raw_zeroTrace_profile {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (b T : ℝ)
    (w : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hw : MemLp w p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hg : MemLp g p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ v : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => w (x,t)) =ᵐ[volume.restrict D] v.toW1pFunction.toFun ∧
      (fun x i => g (x,t) i) =ᵐ[volume.restrict D] v.toW1pFunction.grad) :
    ∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.ZeroTraceClass p hD,
      MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => w (x,t.val)) ∧
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => g (x,t.val)) := by
  classical
  obtain ⟨v,hv,hvs⟩ := PParabolic.Existence.Internal.exists_raw_lp_sections_unbounded D b T p w hw
  obtain ⟨G,hG,hGs⟩ := PParabolic.Existence.Internal.exists_raw_lp_sections_unbounded D b T p g hg
  let P : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.SobolevLpPair p D := fun t => WithLp.toLp p.q (v t,G t)
  have hP : MemLp P p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := memLp_prodLp_iff.mpr ⟨hv,hG⟩
  have hgraph : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∃ Z : PParabolic.FunctionSpaces.ZeroTraceClass p hD, Z.val = P t := by
    filter_upwards [hvs,hGs,PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr htrace] with t hvt hgt ht
    obtain ⟨u,hu,hgu⟩ := ht
    have hp : PParabolic.FunctionSpaces.Internal.IsZeroTracePair p D (P t) := by
      refine ⟨u,hvt.trans hu,?_⟩
      filter_upwards [hgt,hgu] with x hx hgx
      change G t x = PParabolic.HilbertVec.ofVec (u.grad x)
      rw [hx]
      exact PiLp.ext (congrFun hgx)
    exact ⟨⟨P t,hp⟩,rfl⟩
  obtain ⟨z,hz⟩ := Filter.skolem.mp hgraph
  have hzval : (fun t => (z t).val) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] P := hz
  have hzm : AEStronglyMeasurable z (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    Topology.IsEmbedding.aestronglyMeasurable_comp_iff
      Topology.IsEmbedding.subtypeVal |>.mp (hP.aestronglyMeasurable.congr hzval.symm)
  refine ⟨z,hP.congr_norm hzm (hzval.symm.fun_comp norm),?_⟩
  filter_upwards [hvs,hGs,hz] with t ht hgt hzt
  exact ⟨by rw [hzt];exact ht,by rw [hzt];exact hgt⟩

/-- Assuming `hz`, a time profile on `(b,T)` extends by zero to a whole-line
Bochner profile with the same `L^q` membership. -/
theorem _root_.PParabolic.Existence.Internal.exists_zero_extended_time_profile {E : Type*} [NormedAddCommGroup E]
    (b T : ℝ) (q : ℝ≥0∞) (z : PParabolic.FunctionSpaces.Evolution.Time b T → E)
    (hz : MemLp z q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃ Z : ℝ → E, MemLp Z q volume ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time b T, Z t.val = z t) ∧ (∀ t ∉ Ioo b T, Z t = 0) := by
  classical
  let F := Function.extend (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) z 0
  have hFt : ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T, F t.val = z t :=
    fun t => Subtype.coe_injective.extend_apply z 0 t
  have hFm : MemLp F q (volume.restrict (Ioo b T)) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mp (by simpa only [hFt] using hz)
  refine ⟨(Ioo b T).indicator F,
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hFm,?_,?_⟩
  · intro t
    rw [indicator_of_mem t.property,hFt]
  · intro t ht
    exact indicator_of_notMem ht _

/-- Assuming integrability `hf` and `hF` and the section identity `hsections`,
the Bochner integral has the corresponding almost-everywhere spatial integral
as its representative. -/
theorem _root_.PParabolic.Existence.Internal.integral_Lp_sections_sigmaFinite {α β E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure α} {ν : Measure β}
    [SigmaFinite μ] [IsFiniteMeasure ν] (p : PParabolic.Exponent)
    {f : α × β → E} {F : β → Lp E p.q μ}
    (hf : MemLp f p.q (μ.prod ν)) (hF : Integrable F ν)
    (hsections : ∀ᵐ t ∂ν, (F t : α → E) =ᵐ[μ] fun x => f (x,t)) :
    ((∫ t, F t ∂ν : Lp E p.q μ) : α → E) =ᵐ[μ] fun x => ∫ t, f (x,t) ∂ν := by
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hiS (S : Set α) (_hS : MeasurableSet S) (hμS : μ S < ∞) :
      Integrable f ((μ.restrict S).prod ν) := by
    let : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hμS.ne
    exact (hf.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)).integrable
      p.q_one_lt.le
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro S hS hμS
    let : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hμS.ne
    exact ((Lp.memLp (∫ t, F t ∂ν)).restrict S).integrable p.q_one_lt.le
  · intro S hS hμS
    exact (hiS S hS hμS).integral_prod_left
  · intro S hS hμS
    have hb : MemLp (S.indicator (fun _ : α => (1 : ℝ))) p.dual.q μ :=
      memLp_indicator_const p.dual.q hS.nullMeasurableSet 1 (Or.inr hμS.ne)
    let b := hb.toLp (S.indicator (fun _ : α => (1 : ℝ)))
    let B : E →L[ℝ] ℝ →L[ℝ] E := (ContinuousLinearMap.lsmul ℝ ℝ).flip
    let P := B.lpPairing μ p.q p.dual.q
    let L : Lp E p.q μ →L[ℝ] E := P.flip b
    have hL (w : Lp E p.q μ) : L w = ∫ x in S, w x ∂μ := by
      change P w b = _
      rw [ContinuousLinearMap.lpPairing_eq_integral,← integral_indicator hS]
      apply integral_congr_ae
      filter_upwards [hb.coeFn_toLp] with x hx
      change b x • w x = S.indicator (fun x => w x) x
      rw [hx]
      by_cases hxS : x ∈ S
      · rw [indicator_of_mem hxS,indicator_of_mem hxS,one_smul]
      · rw [indicator_of_notMem hxS,indicator_of_notMem hxS,zero_smul]
    calc
      (∫ x in S, (∫ t, F t ∂ν) x ∂μ) = L (∫ t, F t ∂ν) := (hL _).symm
      _ = ∫ t, L (F t) ∂ν := (L.integral_comp_comm hF).symm
      _ = ∫ t, ∫ x in S, f (x,t) ∂μ ∂ν := by
        apply integral_congr_ae
        filter_upwards [hsections] with t ht
        rw [hL]
        exact integral_congr_ae (ae_restrict_of_ae ht)
      _ = ∫ x in S, ∫ t, f (x,t) ∂ν ∂μ :=
        (integral_integral_swap (f := fun x t => f (x,t)) (hiS S hS hμS)).symm

/-- Assuming `hf`, `hF`, and the section identity `hsections`, the Bochner
moving-time average has the fiberwise moving-time average as its representative. -/
theorem _root_.PParabolic.Existence.Internal.movingTimeAverage_Lp_sections_sigmaFinite {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure α} [SigmaFinite μ] (p : PParabolic.Exponent)
    {f : α × ℝ → E} {F : ℝ → Lp E p.q μ}
    (hf : MemLp f p.q (μ.prod volume)) (hF : MemLp F p.q volume)
    (hsections : ∀ᵐ t ∂volume, (F t : α → E) =ᵐ[μ] fun x => f (x,t)) (h t : ℝ) :
    ((PParabolic.Analysis.Internal.movingTimeAverage h F t : Lp E p.q μ) : α → E) =ᵐ[μ]
      fun x => PParabolic.Analysis.Internal.movingTimeAverage h (fun r => f (x,r)) t := by
  have hshift : MemLp (fun y : α × ℝ => f (y.1,t+y.2)) p.q (μ.prod volume) := by
    simpa only [Function.comp_def,add_comm] using hf.comp_measurePreserving
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving μ t)
  have hfs : MemLp (fun y : α × ℝ => f (y.1,t+y.2)) p.q
      (μ.prod (volume.restrict (Ioc 0 h))) :=
    hshift.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hss : ∀ᵐ s ∂volume.restrict (Ioc 0 h),
      (F (t+s) : α → E) =ᵐ[μ] fun x => f (x,t+s) :=
    ae_restrict_of_ae ((measurePreserving_add_left volume t).quasiMeasurePreserving.ae hsections)
  have he := PParabolic.Existence.Internal.integral_Lp_sections_sigmaFinite p hfs (PParabolic.Analysis.Internal.integrableOn_movingTimeAverage p hF h t) hss
  exact (Lp.coeFn_smul h⁻¹ (∫ s in Ioc 0 h, F (t+s))).trans (he.const_smul h⁻¹)

/-- Assuming `hw`, `hg`, and the zero-trace section property `htrace`, the raw
zero-trace data give a whole-line profile with both zero-extended sections. -/
theorem _root_.PParabolic.Existence.Internal.exists_global_raw_zeroTrace_profile {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (b T : ℝ)
    (w : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hw : MemLp w p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hg : MemLp g p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ v : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => w (x,t)) =ᵐ[volume.restrict D] v.toW1pFunction.toFun ∧
      (fun x i => g (x,t) i) =ᵐ[volume.restrict D] v.toW1pFunction.grad) :
    ∃ Z : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD, MemLp Z p.q volume ∧
      (∀ t ∉ Ioo b T, Z t = 0) ∧
      ∀ᵐ t ∂volume,
        ((Z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => (Set.univ ×ˢ Ioo b T).indicator w (x,t)) ∧
        ((Z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => (Set.univ ×ˢ Ioo b T).indicator g (x,t)) := by
  obtain ⟨z,hz,hs⟩ := PParabolic.Existence.Internal.exists_raw_zeroTrace_profile p D hD b T w g hw hg htrace
  obtain ⟨Z,hZ,hZt,hZout⟩ := PParabolic.Existence.Internal.exists_zero_extended_time_profile b T p.q z hz
  have hsr : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((Z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => w (x,t)) ∧
      ((Z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => g (x,t)) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
    filter_upwards [hs] with t ht
    rw [hZt]
    exact ht
  refine ⟨Z,hZ,hZout,?_⟩
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hsr] with t ht
  by_cases htime : t ∈ Ioo b T
  · have hew (x : PParabolic.Space n) : (univ ×ˢ Ioo b T).indicator w (x,t) = w (x,t) :=
      indicator_of_mem (show (x,t) ∈ univ ×ˢ Ioo b T from ⟨mem_univ _,htime⟩) _
    have heg (x : PParabolic.Space n) : (univ ×ˢ Ioo b T).indicator g (x,t) = g (x,t) :=
      indicator_of_mem (show (x,t) ∈ univ ×ˢ Ioo b T from ⟨mem_univ _,htime⟩) _
    simpa only [hew,heg] using ht htime
  · rw [hZout t htime]
    have hew (x : PParabolic.Space n) : (univ ×ˢ Ioo b T).indicator w (x,t) = 0 :=
      indicator_of_notMem (fun hx => htime (Set.mem_prod.mp hx).2) _
    have heg (x : PParabolic.Space n) : (univ ×ˢ Ioo b T).indicator g (x,t) = 0 :=
      indicator_of_notMem (fun hx => htime (Set.mem_prod.mp hx).2) _
    constructor
    · filter_upwards [Lp.coeFn_zero ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
      simpa only [hew,ZeroMemClass.coe_zero,WithLp.zero_fst,Pi.zero_apply] using hx
    · filter_upwards [Lp.coeFn_zero (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
      simpa only [heg,ZeroMemClass.coe_zero,WithLp.zero_snd,Pi.zero_apply] using hx
end Wiener
