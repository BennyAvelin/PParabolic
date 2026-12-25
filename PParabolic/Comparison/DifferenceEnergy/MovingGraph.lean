/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.TimeGraph
public import PParabolic.Comparison.DifferenceEnergy.GraphProjection
public import PParabolic.Equation.Weak.Testing.Range
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener

/-- Linear images of actual Banach-valued profiles retain their membership. -/
private theorem memLp_linear_profile {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (p : PParabolic.Exponent)
    (L : X →L[ℝ] Y) (Z : ℝ → X) (hZ : MemLp Z p.q volume) :
    MemLp (fun r => L (Z r)) p.q volume := L.comp_memLp' hZ

/-- Zero extension retains genuine product membership for every physical target. -/
theorem _root_.PParabolic.Comparison.Internal.memLp_zero_time_extension {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (D : Set (PParabolic.Space n)) (b T : ℝ) (q : ℝ≥0∞) (f : PParabolic.Space n × ℝ → E)
    (hf : MemLp f q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) :
    MemLp ((univ ×ˢ Ioo b T).indicator f) q ((volume.restrict D).prod (volume : Measure ℝ)) := by
  rw [memLp_indicator_iff_restrict (MeasurableSet.univ.prod measurableSet_Ioo).nullMeasurableSet]
  have he : ((volume.restrict D).prod (volume : Measure ℝ)).restrict (univ ×ˢ Ioo b T) =
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]
    rfl
  rw [he]
  exact hf

/-- The actual source graph extends by zero with both physical sections retained. -/
theorem _root_.PParabolic.Comparison.Internal.exists_global_mixed_graph_profile {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (b T : ℝ)
    (w : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hw : MemLp w p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hg : MemLp g p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ v : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => w (x,t)) =ᵐ[volume.restrict D] v.toW1pFunction.toFun ∧
      (fun x i => g (x,t) i) =ᵐ[volume.restrict D] v.toW1pFunction.grad)
    (h2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
      MemLp (fun x => w (x,t)) 2 (volume.restrict D) ∧ (∫ x in D, (w (x,t))^2) ≤ C) :
    ∃ Z : ℝ → PParabolic.Comparison.Internal.zeroTraceL2Graph p hD, MemLp Z p.q volume ∧
      (∀ t ∉ Ioo b T, Z t = 0) ∧
      ∀ᵐ t ∂volume,
        ((Z t).val.2 : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
          (fun x => (univ ×ˢ Ioo b T).indicator w (x,t)) ∧
        ((Z t).val.1.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D]
          (fun x => (univ ×ˢ Ioo b T).indicator g (x,t)) := by
  obtain ⟨z,hz,hs⟩ := PParabolic.Comparison.Internal.exists_raw_mixed_graph_profile p D hD b T w g hw hg htrace h2
  obtain ⟨Z,hZ,hZt,hZout⟩ := PParabolic.Existence.Internal.exists_zero_extended_time_profile b T p.q z hz
  have hsr : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((Z t).val.2 : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] (fun x => w (x,t)) ∧
      ((Z t).val.1.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D] (fun x => g (x,t)) := by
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
    constructor
    · filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict D)] with x hx
      change (0 : Lp ℝ 2 (volume.restrict D)) x = _
      rw [hx,Pi.zero_apply,indicator_of_notMem (show (x,t) ∉ univ ×ˢ Ioo b T from fun hm => htime hm.2)]
    · filter_upwards [Lp.coeFn_zero (PParabolic.HilbertVec n) p.q (volume.restrict D)] with x hx
      change (0 : Lp (PParabolic.HilbertVec n) p.q (volume.restrict D)) x = _
      rw [hx,Pi.zero_apply,indicator_of_notMem (show (x,t) ∉ univ ×ˢ Ioo b T from fun hm => htime hm.2)]

/-- The p-value projection of the genuine mixed graph. -/
@[expose] def _root_.PParabolic.Comparison.Internal.zeroTraceL2ValueLp {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : PParabolic.Comparison.Internal.zeroTraceL2Graph p hD →L[ℝ] Lp ℝ p.q (volume.restrict D) :=
  ((WithLp.fstL p.q ℝ _ _).comp (PParabolic.FunctionSpaces.zeroTraceGraph p hD).subtypeL).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD).subtypeL)

/-- Genuine graph averages have the literal raw averaged value and physical gradient on arbitrary D. -/
theorem _root_.PParabolic.Comparison.Internal.moving_mixed_graph_sections {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (b T : ℝ)
    (w : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hw : MemLp w p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hg : MemLp g p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (Z : ℝ → PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) (hZ : MemLp Z p.q volume)
    (hs : ∀ᵐ t ∂volume,
      ((Z t).val.2 : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
        (fun x => (univ ×ˢ Ioo b T).indicator w (x,t)) ∧
      ((Z t).val.1.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D]
        (fun x => (univ ×ˢ Ioo b T).indicator g (x,t))) (h t : ℝ) :
    ((PParabolic.Analysis.Internal.movingTimeAverage h Z t).val.2 : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
      (fun x => PParabolic.Analysis.Internal.movingTimeAverage h (fun r => (univ ×ˢ Ioo b T).indicator w (x,r)) t) ∧
    ((PParabolic.Analysis.Internal.movingTimeAverage h Z t).val.1.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D]
      (fun x => PParabolic.Analysis.Internal.movingTimeAverage h (fun r => (univ ×ˢ Ioo b T).indicator g (x,r)) t) := by
  let Lv := PParabolic.Comparison.Internal.zeroTraceL2ValueLp p hD
  let Lg := PParabolic.Comparison.Internal.zeroTraceL2Gradient p hD
  have hvs : ∀ᵐ r ∂volume, (Lv (Z r) : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
      (fun x => (univ ×ˢ Ioo b T).indicator w (x,r)) := by
    filter_upwards [hs] with r hr
    have hc : ((Z r).val.1.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] (Z r).val.2 := (Z r).property
    exact hc.trans hr.1
  have hgs : ∀ᵐ r ∂volume, (Lg (Z r) : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D]
      (fun x => (univ ×ˢ Ioo b T).indicator g (x,r)) := hs.mono fun _ hr => hr.2
  have hLv := @Wiener.memLp_linear_profile (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) (Lp ℝ p.q (volume.restrict D))
    inferInstance inferInstance inferInstance inferInstance p Lv Z hZ
  have hLg := @Wiener.memLp_linear_profile (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) (Lp (PParabolic.HilbertVec n) p.q (volume.restrict D))
    inferInstance inferInstance inferInstance inferInstance p Lg Z hZ
  have hv := PParabolic.Existence.Internal.movingTimeAverage_Lp_sections_sigmaFinite p
    (PParabolic.Comparison.Internal.memLp_zero_time_extension D b T p.q w hw) hLv hvs h t
  have hg' := PParabolic.Existence.Internal.movingTimeAverage_Lp_sections_sigmaFinite p
    (PParabolic.Comparison.Internal.memLp_zero_time_extension D b T p.q g hg) hLg hgs h t
  have hev := @PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.map_movingTimeAverage (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD)
    (Lp ℝ p.q (volume.restrict D)) inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance p Z hZ Lv h t
  have heg := @PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.map_movingTimeAverage (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD)
    (Lp (PParabolic.HilbertVec n) p.q (volume.restrict D)) inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance p Z hZ Lg h t
  have hv' : (Lv (PParabolic.Analysis.Internal.movingTimeAverage h Z t) : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] _ :=
    (congrArg (fun a : Lp ℝ p.q (volume.restrict D) => (a : PParabolic.Space n → ℝ)) hev).eventuallyEq.trans hv
  have hg'' : (Lg (PParabolic.Analysis.Internal.movingTimeAverage h Z t) : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D] _ :=
    (congrArg (fun a : Lp (PParabolic.HilbertVec n) p.q (volume.restrict D) => (a : PParabolic.Space n → PParabolic.HilbertVec n)) heg).eventuallyEq.trans hg' 
  have hc : ((PParabolic.Analysis.Internal.movingTimeAverage h Z t).val.1.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
      (PParabolic.Analysis.Internal.movingTimeAverage h Z t).val.2 := (PParabolic.Analysis.Internal.movingTimeAverage h Z t).property
  exact ⟨hc.symm.trans hv',hg''⟩
end Wiener
