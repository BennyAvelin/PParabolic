/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.WeakTruncation
public import Mathlib.Topology.MetricSpace.Thickening
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Raw
end Wiener.LocalEnergy.Weak.Raw
namespace Wiener.LocalEnergy.Weak.Raw.HasEnergyOnOpen
end Wiener.LocalEnergy.Weak.Raw.HasEnergyOnOpen
namespace Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn
end Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal ContDiff
namespace Wiener.LocalEnergy.Weak
open Wiener.Evolution

/-- Actual source values and the designated physical gradient are Lp on every
compact subset of the original open set. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.memLp_compact {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G)
    {K : Set (PParabolic.Space n × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) :
    MemLp u p.q (volume.restrict K) ∧ MemLp G p.q (volume.restrict K) := by
  have hl : LocallyIntegrableOn (fun y => ‖u y‖^p.val) U volume := by
    intro y hy
    obtain ⟨D,a,b,hD,hc,hab,hQ,hym⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_point_interior_cylinder hU ⟨y,hy⟩
    have hE := hu.2.2 D hD hc a b hab hQ
    have hpow : Integrable (fun y => ‖u y‖^p.val) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
      have hp := hE.value_memLp.norm_rpow p.q_ne_zero ENNReal.ofReal_ne_top
      exact memLp_one_iff_integrable.mp (by simpa only [p.q_toReal] using hp)
    refine ⟨PParabolic.spaceTimeCylinder D a b,nhdsWithin_le_nhds ((hD.prod isOpen_Ioo).mem_nhds hym),?_⟩
    rw [IntegrableOn,Measure.volume_eq_prod]
    change Integrable (fun y => ‖u y‖^p.val) ((volume.prod volume).restrict (D ×ˢ Ioo a b))
    rw [← Measure.prod_restrict]
    exact hpow
  have huK := hl.integrableOn_compact_subset hKU hK
  have hGK := hu.integrable_gradient_power_compact hU hK hKU
  have hum := hu.1.mono_measure (Measure.restrict_mono hKU le_rfl)
  have hGm := hu.2.1.mono_measure (Measure.restrict_mono hKU le_rfl)
  constructor
  · apply (memLp_norm_rpow_iff hum p.q_ne_zero ENNReal.ofReal_ne_top).mp
    simpa only [p.q_toReal,ENNReal.div_self p.q_ne_zero ENNReal.ofReal_ne_top] using
      memLp_one_iff_integrable.mpr huK
  · apply (memLp_norm_rpow_iff hGm p.q_ne_zero ENNReal.ofReal_ne_top).mp
    simpa only [p.q_toReal,ENNReal.div_self p.q_ne_zero ENNReal.ofReal_ne_top] using
      memLp_one_iff_integrable.mpr hGK

/-- One full-measure spatial set gives genuine Lp time fibers, hence all
finite-window Bochner integrals, independently of the averaging parameter. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.ae_memLp_time_fibers {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] (μ : Measure α) [SFinite μ] (p : PParabolic.Exponent)
    {f : α × ℝ → X} (hf : MemLp f p.q (μ.prod volume)) :
    ∀ᵐ x ∂μ, MemLp (fun t => f (x,t)) p.q volume := by
  have hpower : Integrable (fun y => ‖f y‖^p.val) (μ.prod volume) := by
    have hp := hf.norm_rpow p.q_ne_zero ENNReal.ofReal_ne_top
    exact memLp_one_iff_integrable.mp (by simpa only [p.q_toReal] using hp)
  filter_upwards [hf.aestronglyMeasurable.prodMk_left,hpower.prod_right_ae] with x hm hi
  have hp : MemLp (fun t => ‖f (x,t)‖^p.q.toReal) (p.q/p.q) volume := by
    simpa only [p.q_toReal,ENNReal.div_self p.q_ne_zero ENNReal.ofReal_ne_top] using
      memLp_one_iff_integrable.mpr hi
  exact (memLp_norm_rpow_iff hm p.q_ne_zero ENNReal.ofReal_ne_top).mp hp

/-- Coordinate evaluation of the literal VECTOR Bochner average is justified
on the genuine common Lp fiber set, not asserted on nonintegrable fibers. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.movingTimeAverage_hilbertVec_coord_ae {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] {n : ℕ} (p : PParabolic.Exponent)
    {f : α × ℝ → PParabolic.HilbertVec n} (hf : MemLp f p.q (μ.prod volume)) (h : ℝ) :
    ∀ᵐ y ∂μ.prod volume, ∀ i : Fin n,
      (PParabolic.Analysis.Internal.movingTimeAverage h (fun t => f (y.1,t)) y.2) i =
        PParabolic.Analysis.Internal.movingTimeAverage h (fun t => f (y.1,t) i) y.2 := by
  have hs := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := (volume : Measure ℝ))).ae (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_memLp_time_fibers μ p hf)
  filter_upwards [hs] with y hy
  intro i
  have hi := PParabolic.Analysis.Internal.integrableOn_movingTimeAverage p hy h y.2
  unfold PParabolic.Analysis.Internal.movingTimeAverage
  rw [PiLp.smul_apply,eval_integral_piLp (fun j => hi.eval_piLp j)]

/-- Joint membership of the actual vector average follows from coordinate
commutation and scalar joint membership. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_joint_vector_average {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] {n : ℕ} (p : PParabolic.Exponent)
    {f : α × ℝ → PParabolic.HilbertVec n} (hf : MemLp f p.q (μ.prod volume))
    {h : ℝ} (hh : 0 < h) :
    MemLp (fun y => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => f (y.1,t)) y.2) p.q (μ.prod volume) := by
  apply MemLp.of_eval_piLp
  intro i
  apply (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage μ p (hf.eval_piLp i) hh).ae_eq
  filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.movingTimeAverage_hilbertVec_coord_ae μ p hf h] with y hy
  exact (hy i).symm

/-- Actual vector averages converge in the physical Hilbert Lp norm. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_vector_average_sub {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] {n : ℕ} (p : PParabolic.Exponent)
    {f : α × ℝ → PParabolic.HilbertVec n} (hf : MemLp f p.q (μ.prod volume))
    {s : ℕ → ℝ} (hs : ∀ j, 0 < s j) (hst : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (fun y =>
      PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => f (y.1,t)) y.2-f y) p.q (μ.prod volume)) atTop (𝓝 0) := by
  apply PParabolic.FunctionSpaces.Internal.tendsto_eLpNorm_hilbertVec_of_coordinates p
    (fun j => ((PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_joint_vector_average μ p hf (hs j)).sub hf).aestronglyMeasurable)
  intro i
  have ht := PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_average_sub μ p (hf.eval_piLp i) hs hst
  apply ht.congr'
  apply Eventually.of_forall
  intro j
  apply eLpNorm_congr_ae
  filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.movingTimeAverage_hilbertVec_coord_ae μ p hf (s j)] with y hy
  change PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => f (y.1,t) i) y.2-f y i =
    (PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => f (y.1,t)) y.2) i-f y i
  rw [hy i]

/-- A positive-sequence criterion for the literal real right-hand filter. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_right_of_positive_sequences {β : Type*} [TopologicalSpace β]
    {f : ℝ → β} {b : β}
    (h : ∀ s : ℕ → ℝ, (∀ j, 0 < s j) → Tendsto s atTop (𝓝 0) →
      Tendsto (fun j => f (s j)) atTop (𝓝 b)) :
    Tendsto f (𝓝[>] (0:ℝ)) (𝓝 b) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro s hs
  have hpos : ∀ᶠ j in atTop, 0 < s j := hs.eventually self_mem_nhdsWithin
  let t : ℕ → ℝ := fun j => if 0 < s j then s j else 1
  have heq : t =ᶠ[atTop] s := by
    filter_upwards [hpos] with j hj
    exact if_pos hj
  have ht : Tendsto t atTop (𝓝 0) :=
    (hs.mono_right nhdsWithin_le_nhds).congr' heq.symm
  have htp : ∀ j, 0 < t j := by
    intro j
    dsimp only [t]
    split_ifs with hj
    · exact hj
    · exact zero_lt_one
  apply (h t htp ht).congr'
  filter_upwards [heq] with j hj
  exact congrArg f hj

/-- A genuine compact ambient extension. The original function is untouched;
small raw forward windows on K agree literally with its compactly supported Lp
extension, even on exceptional fibers. -/
private theorem exists_compact_average_extension {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PParabolic.Exponent) {U K : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (f : PParabolic.Space n × ℝ → X)
    (hf : ∀ J : Set (PParabolic.Space n × ℝ), IsCompact J → J ⊆ U → MemLp f p.q (volume.restrict J)) :
    ∃ (δ : ℝ) (v : PParabolic.Space n × ℝ → X), 0 < δ ∧ MemLp v p.q volume ∧
      (∀ y ∈ K, v y = f y) ∧
      ∀ h : ℝ, 0 < h → h < δ → ∀ y ∈ K,
        PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v (y.1,t)) y.2 =
          PParabolic.Analysis.Internal.movingTimeAverage h (fun t => f (y.1,t)) y.2 := by
  obtain ⟨δ,hδ,hJU⟩ := hK.exists_cthickening_subset_open hU hKU
  let J := Metric.cthickening δ K
  let v := J.indicator f
  have hJ : IsCompact J := hK.cthickening
  have hv : MemLp v p.q volume := (memLp_indicator_iff_restrict hJ.measurableSet.nullMeasurableSet).mpr (hf J hJ hJU)
  refine ⟨δ,v,hδ,hv,?_,?_⟩
  · intro y hy
    exact indicator_of_mem (Metric.self_subset_cthickening K hy) f
  · intro h _hh hh y hy
    unfold PParabolic.Analysis.Internal.movingTimeAverage
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    apply indicator_of_mem
    apply Metric.mem_cthickening_of_dist_le (y.1,y.2+r) y δ K hy
    rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,Real.dist_eq,add_sub_cancel_left,abs_of_pos hr.1]
    exact hr.2.trans hh.le

/-- Assuming `hf` gives local Lᵖ membership and `hglobal` gives average
convergence for every global Lᵖ coefficient, the averages of `f` converge on
each compact subset `K` of `U`. -/
private theorem tendsto_raw_average_compact_of_global {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PParabolic.Exponent) {U K : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (f : PParabolic.Space n × ℝ → X)
    (hf : ∀ J : Set (PParabolic.Space n × ℝ), IsCompact J → J ⊆ U → MemLp f p.q (volume.restrict J))
    (hglobal : ∀ v : PParabolic.Space n × ℝ → X, MemLp v p.q volume →
      ∀ s : ℕ → ℝ, (∀ j, 0 < s j) → Tendsto s atTop (𝓝 0) →
        Tendsto (fun j => eLpNorm (fun y =>
          PParabolic.Analysis.Internal.movingTimeAverage (s j) (fun t => v (y.1,t)) y.2-v y) p.q volume) atTop (𝓝 0)) :
    Tendsto (fun h => eLpNorm (fun y =>
      PParabolic.Analysis.Internal.movingTimeAverage h (fun t => f (y.1,t)) y.2-f y) p.q (volume.restrict K))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨δ,v,hδ,hv,hvf,havg⟩ := exists_compact_average_extension p hU hK hKU f hf
  have hglob : Tendsto (fun h => eLpNorm (fun y =>
      PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v (y.1,t)) y.2-v y) p.q volume)
      (𝓝[>] (0:ℝ)) (𝓝 0) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_right_of_positive_sequences (hglobal v hv)
  have hlocal : Tendsto (fun h => eLpNorm (fun y =>
      PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v (y.1,t)) y.2-v y) p.q (volume.restrict K))
      (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hglob
      (fun _ => zero_le) (fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self)
  apply hlocal.congr'
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hδ)] with h hh hsmall
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
  rw [havg h (show 0 < h from hh) hsmall y hy,hvf y hy]

/-- Assuming `hu : Raw.HasEnergyOnOpen p U u G`, the value, gradient, and flux
averages converge strongly on every compact subset of `U`. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.raw_averages_tendsto_compact {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :
    Tendsto (fun h => eLpNorm (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.rawSteklovValue h u y-u y) p.q
      (volume.restrict K)) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (fun h => eLpNorm (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.rawSteklovGradient h G y-G y) p.q
      (volume.restrict K)) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (fun h => eLpNorm (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.rawSteklovFlux p h G y-PParabolic.Equation.pFlux p (G y)) p.dual.q
      (volume.restrict K)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have huLp (J : Set (PParabolic.Space n × ℝ)) (hJ : IsCompact J) (hJU : J ⊆ U) :
      MemLp u p.q (volume.restrict J) := (hu.memLp_compact hU hJ hJU).1
  have hGLp (J : Set (PParabolic.Space n × ℝ)) (hJ : IsCompact J) (hJU : J ⊆ U) :
      MemLp G p.q (volume.restrict J) := (hu.memLp_compact hU hJ hJU).2
  have hFLp (J : Set (PParabolic.Space n × ℝ)) (hJ : IsCompact J) (hJU : J ⊆ U) :
      MemLp (fun y => PParabolic.Equation.pFlux p (G y)) p.dual.q (volume.restrict J) :=
    PParabolic.Equation.Internal.memLp_pFlux p (hGLp J hJ hJU)
  refine ⟨Wiener.LocalEnergy.Weak.tendsto_raw_average_compact_of_global p hU hK hKU u huLp ?_,
    Wiener.LocalEnergy.Weak.tendsto_raw_average_compact_of_global p hU hK hKU G hGLp ?_,
    Wiener.LocalEnergy.Weak.tendsto_raw_average_compact_of_global p.dual hU hK hKU (fun y => PParabolic.Equation.pFlux p (G y)) hFLp ?_⟩
  · intro v hv s hs hst
    rw [Measure.volume_eq_prod] at hv ⊢
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_average_sub volume p hv hs hst
  · intro v hv s hs hst
    rw [Measure.volume_eq_prod] at hv ⊢
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_vector_average_sub volume p hv hs hst
  · intro v hv s hs hst
    rw [Measure.volume_eq_prod] at hv ⊢
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_vector_average_sub volume p.dual hv hs hst

private theorem eventually_memLp_raw_average_compact_of_global {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PParabolic.Exponent) {U K : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (f : PParabolic.Space n × ℝ → X)
    (hf : ∀ J : Set (PParabolic.Space n × ℝ), IsCompact J → J ⊆ U → MemLp f p.q (volume.restrict J))
    (hglobal : ∀ v : PParabolic.Space n × ℝ → X, MemLp v p.q volume →
      ∀ h : ℝ, 0 < h → MemLp (fun y : PParabolic.Space n × ℝ => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => v (y.1,t)) y.2) p.q volume) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), MemLp
      (fun y => PParabolic.Analysis.Internal.movingTimeAverage h (fun t => f (y.1,t)) y.2) p.q (volume.restrict K) := by
  obtain ⟨δ,v,hδ,hv,_,havg⟩ := exists_compact_average_extension p hU hK hKU f hf
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hδ)] with h hh hsmall
  apply ((hglobal v hv h (show 0 < h from hh)).restrict K).ae_eq
  filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
  exact havg h (show 0 < h from hh) hsmall y hy

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.raw_averages_memLp_compact_eventually {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      MemLp (PParabolic.Equation.Internal.LocalEnergy.Weak.rawSteklovValue h u) p.q (volume.restrict K) ∧
      MemLp (PParabolic.Equation.Internal.LocalEnergy.Weak.rawSteklovGradient h G) p.q (volume.restrict K) ∧
      MemLp (PParabolic.Equation.Internal.LocalEnergy.Weak.rawSteklovFlux p h G) p.dual.q (volume.restrict K) := by
  have huv (J : Set (PParabolic.Space n × ℝ)) (hJ : IsCompact J) (hJU : J ⊆ U) :=
    (hu.memLp_compact hU hJ hJU).1
  have hGv (J : Set (PParabolic.Space n × ℝ)) (hJ : IsCompact J) (hJU : J ⊆ U) :=
    (hu.memLp_compact hU hJ hJU).2
  have hFv (J : Set (PParabolic.Space n × ℝ)) (hJ : IsCompact J) (hJU : J ⊆ U) :=
    PParabolic.Equation.Internal.memLp_pFlux p (hGv J hJ hJU)
  have heu := Wiener.LocalEnergy.Weak.eventually_memLp_raw_average_compact_of_global p hU hK hKU u huv
    (fun v hv h hh => by
      rw [Measure.volume_eq_prod] at hv ⊢
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage volume p hv hh)
  have heG := Wiener.LocalEnergy.Weak.eventually_memLp_raw_average_compact_of_global p hU hK hKU G hGv
    (fun v hv h hh => by
      rw [Measure.volume_eq_prod] at hv ⊢
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_joint_vector_average volume p hv hh)
  have heF := Wiener.LocalEnergy.Weak.eventually_memLp_raw_average_compact_of_global p.dual hU hK hKU
    (fun y => PParabolic.Equation.pFlux p (G y)) hFv (fun v hv h hh => by
      rw [Measure.volume_eq_prod] at hv ⊢
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_joint_vector_average volume p.dual hv hh)
  filter_upwards [heu,heG,heF] with h hv hg hf
  exact ⟨hv,hg,hf⟩

/-- Assuming `hu` gives raw local energy on `U`, almost everywhere on any
compact `K ⊆ U`, `u = c` implies `G = 0`. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.gradient_zero_on_level_compact {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) (c : ℝ) :
    ∀ᵐ y ∂volume.restrict K, u y = c → G y = 0 := by
  classical
  choose D a b hD hc hab hQ hy using (PParabolic.Equation.Internal.LocalEnergy.Weak.exists_point_interior_cylinder hU)
  let V : U → Set (PParabolic.Space n × ℝ) := fun y => PParabolic.spaceTimeCylinder (D y) (a y) (b y)
  have hcover : K ⊆ ⋃ y : U, V y := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z,hKU hz⟩,hy ⟨z,hKU hz⟩⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover V (fun y => (hD y).prod isOpen_Ioo) hcover
  have hz : ∀ᵐ y ∂volume.restrict (⋃ i ∈ s,V i), u y = c → G y = 0 := by
    apply (ae_restrict_biUnion_finset_iff V s _).mpr
    intro i _hi
    have hl := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.gradient_zero_on_level (hE := (hu.2.2 (D i) (hD i) (hc i) (a i) (b i) (hab i) (hQ i)))
      (hD i) ((hc i).isBounded.subset subset_closure) c)
    rw [Measure.volume_eq_prod]
    change ∀ᵐ y ∂(volume.prod volume).restrict (D i ×ˢ Ioo (a i) (b i)), u y = c → G y = 0
    rw [← Measure.prod_restrict]
    exact hl
  exact hz.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl))

/-- The source primitive has the exact unit Lipschitz bound at fixed delta. -/
private theorem lowerTruncationPrimitive_lipschitz (k : ℝ) {d : ℝ} (hd : 0 < d) :
    LipschitzWith 1 (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationPrimitive k d) := by
  apply lipschitzWith_of_nnnorm_deriv_le
    (fun r => (PParabolic.Equation.Internal.LocalEnergy.Weak.lowerTruncationPrimitive_hasDerivAt k d r).differentiableAt)
  intro r
  rw [(PParabolic.Equation.Internal.LocalEnergy.Weak.lowerTruncationPrimitive_hasDerivAt k d r).deriv]
  exact_mod_cast (show ‖PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationTest k d r‖ ≤ (1:ℝ) by
    rw [Real.norm_eq_abs,abs_of_nonneg (PParabolic.Equation.Internal.LocalEnergy.Weak.lowerTruncationTest_bounds hd).1]
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.lowerTruncationTest_bounds hd).2)

/-- A vector time extension agrees with its original on every interior
forward window. Equality is literal, before any integrability assertion. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.movingTimeAverage_time_indicator_eq {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (a b h : ℝ) (f : PParabolic.Space n × ℝ → X) (y : PParabolic.Space n × ℝ)
    (hy : y.2 ∈ Ioo a (b-h)) :
    PParabolic.Analysis.Internal.movingTimeAverage h (fun t => (univ ×ˢ Ioo a b).indicator f (y.1,t)) y.2 =
      PParabolic.Analysis.Internal.movingTimeAverage h (fun t => f (y.1,t)) y.2 := by
  unfold PParabolic.Analysis.Internal.movingTimeAverage
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  apply indicator_of_mem
  exact ⟨mem_univ _,by linarith only [hy.1,hr.1],by linarith only [hy.2,hr.2]⟩

/-- Transport the literal vector average to coordinate averages on
an actual interior source window, with genuine fiber Bochner integrability. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.ae_raw_vector_average_eq_extension {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {a b : ℝ} {F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hF : MemLp F p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) (h : ℝ) :
    ∀ᵐ y ∂(volume.restrict D).prod volume, y.2 ∈ Ioo a (b-h) →
      PParabolic.Analysis.Internal.movingTimeAverage h (fun t => F (y.1,t)) y.2 =
        PParabolic.HilbertVec.ofVec (fun i => PParabolic.Analysis.Internal.movingTimeAverage h (fun t =>
          PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => F z i) (y.1,t)) y.2) := by
  let V := (univ ×ˢ Ioo a b).indicator F
  have hV : MemLp V p.q ((volume.restrict D).prod volume) := by
    apply (memLp_indicator_iff_restrict (MeasurableSet.univ.prod measurableSet_Ioo).nullMeasurableSet).mpr
    rw [← Measure.prod_restrict,Measure.restrict_univ]
    exact hF
  filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.movingTimeAverage_hilbertVec_coord_ae (volume.restrict D) p hV h] with y hy
  intro hyt
  rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.movingTimeAverage_time_indicator_eq a b h F y hyt]
  apply PiLp.ext
  intro i
  rw [hy i]
  change PParabolic.Analysis.Internal.movingTimeAverage h (fun t => V (y.1,t) i) y.2 =
    PParabolic.Analysis.Internal.movingTimeAverage h (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => F z i) (y.1,t)) y.2
  congr 1
  funext t
  dsimp only [V,PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension]
  by_cases ht : (y.1,t) ∈ univ ×ˢ Ioo a b
  · simp only [indicator_of_mem ht]
  · simp only [indicator_of_notMem ht,PiLp.zero_apply]

/-- Pure scalar/vector expansion of the literal H_delta/T_delta integrand.
F is arbitrary here: it remains the averaged ORIGINAL flux in applications. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.lower_min_pairing_cap_identity {n : ℕ} (k d r η τ : ℝ) (hd : 0 < d)
    (G F B : PParabolic.HilbertVec n) :
    -PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationPrimitive k d r*τ+PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationTest k d r*inner ℝ F B+
      η*PParabolic.Equation.Internal.LocalEnergy.Weak.deltaSlope k d r*inner ℝ F G =
    (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy d (k-r)*τ+
      inner ℝ F (η • (if k-d < r ∧ r < k then -G else 0)+
        PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart d (k-r) • B)-PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy d k*τ)/d := by
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.lowerTruncationPrimitive_eq_cap hd,PParabolic.Equation.Internal.LocalEnergy.Weak.lowerTruncationTest_eq_cap hd,
    inner_add_right,real_inner_smul_right,real_inner_smul_right]
  unfold PParabolic.Equation.Internal.LocalEnergy.Weak.deltaSlope
  split_ifs <;> simp only [inner_neg_right,inner_zero_right,mul_zero,zero_mul]
  all_goals field_simp [hd.ne']
  all_goals ring

/-- Positive averaging sequences can start at any prescribed positive h. -/
private theorem exists_positive_sequence_with_first {h : ℝ} (hh : 0 < h) :
    ∃ s : ℕ → ℝ, (∀ j,0 < s j) ∧ Tendsto s atTop (𝓝 0) ∧ s 0 = h := by
  refine ⟨fun j => h/((j:ℝ)+1),fun j => div_pos hh (by positivity),?_,?_⟩
  · have hi : Tendsto (fun j : ℕ => ((j:ℝ)+1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [div_eq_mul_inv,mul_zero] using tendsto_const_nhds.mul hi
  · norm_num

/-- The TRUE fixed-h capped time and spatial coefficients are integrable.
The existing sequence theorem is instantiated with a genuine positive sequence
starting at h; no integrability is inferred from a real integral's value. -/
theorem _root_.PParabolic.IsWeakSupersolutionWith.Internal.integrable_capped_average_pairings {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hc : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ U)
    (k d h : ℝ) (hd : 0 < d) (hh : 0 < h)
    (η : PParabolic.Space n × ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a b) :
    let μ := (volume.restrict D).prod (volume : Measure ℝ)
    let vh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b u
    let Gh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a b G
    let F := fun (i : Fin n) y => PParabolic.Analysis.Internal.movingTimeAverage h (fun t =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => PParabolic.Equation.pFlux p (G z) i) (y.1,t)) y.2
    let S := fun y => ∑ i, F i y*(η y • (if k-d < vh y ∧ vh y < k then -Gh y else 0)+
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart d (k-vh y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) i
    Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy d (k-vh y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y) μ ∧
      Integrable S μ := by
  obtain ⟨s,hs,hst,hs0⟩ := Wiener.LocalEnergy.Weak.exists_positive_sequence_with_first hh
  have hE := hu.1.2.2 D hD hc a b hab hQ
  have ht := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_primitive_time_pairing_tendsto (hE := hE) (hc.isBounded.subset subset_closure)
    k d hd.le η hη hcη hs hst)
  have hsp := (PParabolic.IsWeakSupersolutionWith.Internal.forward_capped_spatial_limit_full_time (hu := hu) D hD hc a b hab hQ
    k d hd η hη hcη hsη hs hst)
  have htime := ht.2.1 0
  dsimp only at htime
  rw [hs0] at htime
  have hdtSupp : tsupport (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η) ⊆ PParabolic.spaceTimeCylinder D a b :=
    (tsupport_fderiv_apply_subset (f := η) ℝ (0,1)).trans hsη
  have htrans := PParabolic.Equation.Internal.LocalEnergy.Weak.cutoff_scalar_pairing_transport D a b (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η)
    (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy d (k-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b u y)) hdtSupp
  have hspace := hsp.1 0
  dsimp only at hspace
  rw [hs0] at hspace
  exact ⟨htrans.1.mp htime,hspace⟩

/-- Assuming `hu` states that `u` is a raw weak supersolution on `U`, both terms
in the limiting integrand are integrable on all of `U`. -/
private theorem Raw.IsWeakSupersolutionOn.integrable_min_h_limit {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G) (k d : ℝ) (hd : 0 < d)
    (φ : PParabolic.Analysis.smoothTestSubmodule U) (hφ : ∀ y,0 ≤ φ.val y) :
    Integrable (PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand p k d u φ.val G) (volume.restrict U) ∧
    Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand p k d u φ.val G y+
      φ.val y*PParabolic.Equation.Internal.LocalEnergy.Weak.deltaSlope k d (u y)*‖G y‖^p.val) (volume.restrict U) := by
  let K := tsupport φ.val
  let μ := volume.restrict K
  obtain ⟨hup,hGp⟩ := hu.1.memLp_compact hU φ.property.2.1 φ.property.2.2
  have hdt : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) p.dual.q μ :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1 p.dual.q volume).restrict K
  have hgrad : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val) p.q μ :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient φ.property.1 φ.property.2.1 p.q volume).restrict K
  have hH0 : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationPrimitive k d 0 = 0 := by
    exact intervalIntegral.integral_same
  have hH : MemLp (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationPrimitive k d (u y)) p.q μ :=
    (lowerTruncationPrimitive_lipschitz k hd).comp_memLp hH0 hup
  have hT : MemLp (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationTest k d (u y)) ∞ μ := by
    apply memLp_top_of_bound
      ((PParabolic.Equation.Internal.LocalEnergy.Weak.lowerTruncationTest_continuous k d).comp_aestronglyMeasurable hup.aestronglyMeasurable) 1
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg (PParabolic.Equation.Internal.LocalEnergy.Weak.lowerTruncationTest_bounds hd).1]
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.lowerTruncationTest_bounds hd).2
  have hpair := PParabolic.Analysis.Internal.integrable_dual_inner p (PParabolic.Equation.Internal.memLp_pFlux p hGp) hgrad
  have := p.holder_conjugate
  have hNK : Integrable (PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand p k d u φ.val G) μ :=
    (hH.neg.integrable_mul hdt).add (hpair.mul_of_top_right hT)
  have hs : Function.support (PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand p k d u φ.val G) ⊆ K := by
    intro y hy
    by_contra hny
    exact hy (PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand_eq_zero_of_notMem_tsupport p k d u φ.val G hny)
  have hng : Integrable (PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand p k d u φ.val G) volume :=
    (integrableOn_iff_integrable_of_support_subset hs).mp hNK
  have hn := hng.mono_measure (Measure.restrict_le_self (μ := volume) (s := U))
  have he := (PParabolic.Equation.Internal.LocalEnergy.Weak.weak_min_favorable_energy p U hU u G hu k d hd φ hφ).1
  refine ⟨hn,?_⟩
  apply (hn.add he).congr
  filter_upwards with y
  rfl

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.sum_coordinates_eq_inner {n : ℕ} (F G : PParabolic.HilbertVec n) :
    (∑ i, F i*G i) = inner ℝ F G := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply,conj_trivial]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand_eq_zero_of_notMem_tsupport {n : ℕ} (p : PParabolic.Exponent)
    (k d h : ℝ) (u η : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    {y : PParabolic.Space n × ℝ} (hy : y ∉ tsupport η) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand p k d h u η G y = 0 := by
  have hd := fderiv_of_notMem_tsupport ℝ hy
  have hg : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y = 0 := by
    apply PiLp.ext
    intro i
    change (fderiv ℝ η y) (PParabolic.FunctionSpaces.Internal.basisVec i,0) = 0
    rw [hd,zero_apply]
  simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand,PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative,hd,zero_apply,hg,
    image_eq_zero_of_notMem_tsupport hy,inner_zero_right,mul_zero,zero_mul,add_zero]

/-- Exact full-space transport for an actual compact spatially supported
integrand, preserving integrability and the value of its integral. -/
private theorem spatial_product_pairing_transport {n : ℕ} (D : Set (PParabolic.Space n))
    (η f : PParabolic.Space n × ℝ → ℝ) (hsη : tsupport η ⊆ D ×ˢ (univ : Set ℝ))
    (hf : ∀ y, y ∉ tsupport η → f y = 0) :
    (Integrable f ((volume.restrict D).prod volume) ↔ Integrable f volume) ∧
    (∫ y, f y ∂(volume.restrict D).prod volume) = ∫ y, f y ∂volume := by
  have hμ : (volume.restrict D).prod (volume : Measure ℝ) =
      (volume : Measure (PParabolic.Space n × ℝ)).restrict (D ×ˢ univ) := by
    rw [Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]
  have hz (y : PParabolic.Space n × ℝ) (hy : y ∉ D ×ˢ (univ : Set ℝ)) : f y = 0 :=
    hf y (fun hm => hy (hsη hm))
  rw [hμ]
  exact ⟨⟨fun hi => IntegrableOn.integrable_of_forall_notMem_eq_zero hi hz,fun hi => hi.integrableOn⟩,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz⟩

/-- Exact fixed-h identification of the literal unextended regularized source
integral with the TRUE capped time/spatial pairings. No sign is assumed. -/
theorem _root_.PParabolic.IsWeakSupersolutionWith.Internal.raw_min_cylinder_identity {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hc : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ U)
    (k d h : ℝ) (hd : 0 < d) (hh : 0 < h)
    (η : PParabolic.Space n × ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a (b-h)) :
    let μ := (volume.restrict D).prod (volume : Measure ℝ)
    let vh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b u
    let Gh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a b G
    let F := fun (i : Fin n) (y : PParabolic.Space n × ℝ) => PParabolic.Analysis.Internal.movingTimeAverage h (fun t =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => PParabolic.Equation.pFlux p (G z) i) (y.1,t)) y.2
    let S := fun y => ∑ i, F i y*(η y • (if k-d < vh y ∧ vh y < k then -Gh y else 0)+
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart d (k-vh y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) i
    Integrable (PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand p k d h u η G) volume ∧
    (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand p k d h u η G y ∂volume) =
      ((∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy d (k-vh y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂μ)+
        ∫ y, S y ∂μ)/d := by
  let μ := (volume.restrict D).prod (volume : Measure ℝ)
  let vh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b u
  let Gh := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a b G
  let F := fun (i : Fin n) (y : PParabolic.Space n × ℝ) => PParabolic.Analysis.Internal.movingTimeAverage h (fun t =>
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => PParabolic.Equation.pFlux p (G z) i) (y.1,t)) y.2
  let gs := fun y => η y • (if k-d < vh y ∧ vh y < k then -Gh y else 0)+
    PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart d (k-vh y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y
  let S := fun y => ∑ i, F i y*gs y i
  let E := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy d (k-vh y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y
  let C := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy d k*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y
  have hsηb : tsupport η ⊆ PParabolic.spaceTimeCylinder D a b := by
    intro y hy
    exact ⟨(hsη hy).1,(hsη hy).2.1,by linarith only [(hsη hy).2.2,hh]⟩
  obtain ⟨hEi,hSi⟩ := (PParabolic.IsWeakSupersolutionWith.Internal.integrable_capped_average_pairings (hu := hu) D hD hc a b hab hQ k d h hd hh
    η hη hcη hsηb)
  have hCi : Integrable C μ :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integrable_timeDerivative hη hcη D).const_mul _
  have hEne := hu.1.2.2 D hD hc a b hab hQ
  have hGtransport := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_raw_vector_average_eq_extension p hEne.gradient_memLp h
  have hFtransport := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_raw_vector_average_eq_extension p.dual (PParabolic.Equation.Internal.memLp_pFlux p hEne.gradient_memLp) h
  have heq : PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand p k d h u η G =ᵐ[μ]
      (fun y => (E y+S y-C y)/d) := by
    filter_upwards [hGtransport,hFtransport] with y hyG hyF
    by_cases hy : y ∈ tsupport η
    · have hyt := (hsη hy).2
      have hval : PParabolic.Equation.Internal.LocalEnergy.Weak.rawSteklovValue h u y = vh y :=
        (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.movingTimeAverage_sourceTimeExtension_eq u y hyt).symm
      have hgrad : PParabolic.Equation.Internal.LocalEnergy.Weak.rawSteklovGradient h G y = Gh y := hyG hyt
      have hflux : PParabolic.Equation.Internal.LocalEnergy.Weak.rawSteklovFlux p h G y = PParabolic.HilbertVec.ofVec (fun i => F i y) := hyF hyt
      change -PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationPrimitive k d (PParabolic.Equation.Internal.LocalEnergy.Weak.rawSteklovValue h u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y+
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.lowerTruncationTest k d (PParabolic.Equation.Internal.LocalEnergy.Weak.rawSteklovValue h u y)*inner ℝ (PParabolic.Equation.Internal.LocalEnergy.Weak.rawSteklovFlux p h G y)
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)+η y*PParabolic.Equation.Internal.LocalEnergy.Weak.deltaSlope k d (PParabolic.Equation.Internal.LocalEnergy.Weak.rawSteklovValue h u y)*
            inner ℝ (PParabolic.Equation.Internal.LocalEnergy.Weak.rawSteklovFlux p h G y) (PParabolic.Equation.Internal.LocalEnergy.Weak.rawSteklovGradient h G y) = _
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.lower_min_pairing_cap_identity k d _ _ _ hd,hval,hgrad,hflux,
        ← PParabolic.Equation.Internal.LocalEnergy.Weak.sum_coordinates_eq_inner]
    · have hdη := fderiv_of_notMem_tsupport ℝ hy
      have hgη : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y = 0 := by
        apply PiLp.ext
        intro i
        change (fderiv ℝ η y) (PParabolic.FunctionSpaces.Internal.basisVec i,0) = 0
        rw [hdη,zero_apply]
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand_eq_zero_of_notMem_tsupport p k d h u η G hy]
      simp only [E,S,C,gs,PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative,hdη,zero_apply,hgη,
        image_eq_zero_of_notMem_tsupport hy,zero_smul,smul_zero,zero_add,
        PiLp.zero_apply,mul_zero,Finset.sum_const_zero,sub_self,zero_div]
  have hRi : Integrable (PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand p k d h u η G) μ :=
    (((hEi.add hSi).sub hCi).div_const d).congr heq.symm
  have htransport := Wiener.LocalEnergy.Weak.spatial_product_pairing_transport D η
    (PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand p k d h u η G)
    (fun y hy => ⟨(hsη hy).1,mem_univ _⟩)
    (fun y hy => PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand_eq_zero_of_notMem_tsupport p k d h u η G hy)
  refine ⟨htransport.1.mp hRi,?_⟩
  rw [← htransport.2,integral_congr_ae heq,integral_div]
  have hsplit := integral_sub (hEi.add hSi) hCi
  simp only [Pi.add_apply] at hsplit
  rw [hsplit,integral_add hEi hSi]
  have hCzero : (∫ y, C y ∂μ) = 0 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integral_const_mul_timeDerivative_eq_zero hη hcη D _
  rw [hCzero,sub_zero]

private theorem min_limit_cap_identity {n : ℕ} (p : PParabolic.Exponent) (k d : ℝ) (hd : 0 < d)
    (u η : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (y : PParabolic.Space n × ℝ) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand p k d u η G y+η y*PParabolic.Equation.Internal.LocalEnergy.Weak.deltaSlope k d (u y)*‖G y‖^p.val =
      (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy d (k-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y+
        (-η y*(if k-d < u y ∧ u y < k then ‖G y‖^p.val else 0)+
          PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart d (k-u y)*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y))-
        PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy d k*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y)/d := by
  unfold PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand
  have hself : inner ℝ (PParabolic.Equation.pFlux p (G y)) (G y) = ‖G y‖^p.val :=
    (real_inner_comm _ _).trans (PParabolic.Equation.Internal.inner_self_pFlux p (G y))
  rw [← hself,PParabolic.Equation.Internal.LocalEnergy.Weak.lower_min_pairing_cap_identity k d _ _ _ hd,
    ← PParabolic.Equation.Internal.LocalEnergy.Weak.sum_coordinates_eq_inner,PParabolic.Equation.Internal.LocalEnergy.Weak.capped_spatial_pairing_eq]
  rw [hself]

/-- Assuming `hu` is a raw weak supersolution, `hQ` places the closed source
cylinder in `U`, and `hsη` supports the nonnegative test there, the regularized
integrals are eventually integrable and nonnegative and converge to the stated
limit. -/
private theorem Raw.IsWeakSupersolutionOn.raw_min_cylinder_h_limit {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hc : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ U)
    (k d : ℝ) (hd : 0 < d) (c : ℝ) (hcb : c < b)
    (η : PParabolic.Space n × ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a c) (hη01 : ∀ y,0 ≤ η y ∧ η y ≤ 1) :
    (∀ᶠ h in 𝓝[>] (0:ℝ), Integrable (PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand p k d h u η G) volume ∧
      0 ≤ ∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand p k d h u η G y ∂volume) ∧
    Tendsto (fun h => ∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand p k d h u η G y ∂volume)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand p k d u η G y+
        η y*PParabolic.Equation.Internal.LocalEnergy.Weak.deltaSlope k d (u y)*‖G y‖^p.val ∂volume)) := by
  let μ := (volume.restrict D).prod (volume : Measure ℝ)
  let T := fun h y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy d (k-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y
  let S := fun h y => ∑ i : Fin n, PParabolic.Analysis.Internal.movingTimeAverage h (fun t =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => PParabolic.Equation.pFlux p (G z) i) (y.1,t)) y.2*
    (η y • (if k-d < PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b u y ∧ PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b u y < k
      then -PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a b G y else 0)+
        PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart d (k-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b u y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) i
  let E0 := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy d (k-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y
  let P0 := fun y => -η y*(if k-d < u y ∧ u y < k then ‖G y‖^p.val else 0)+
    PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart d (k-u y)*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)
  let N := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand p k d u η G y+η y*PParabolic.Equation.Internal.LocalEnergy.Weak.deltaSlope k d (u y)*‖G y‖^p.val
  have hsηb : tsupport η ⊆ PParabolic.spaceTimeCylinder D a b := by
    intro y hy
    exact ⟨(hsη hy).1,(hsη hy).2.1,(hsη hy).2.2.trans hcb⟩
  have hdSupp : tsupport (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η) ⊆ PParabolic.spaceTimeCylinder D a b :=
    (tsupport_fderiv_apply_subset (f := η) ℝ (0,1)).trans hsηb
  have hTtransport (h : ℝ) : (∫ y, T h y ∂μ) =
      ∫ y, T h y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.cutoff_scalar_pairing_transport D a b (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η)
      (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy d (k-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b u y)) hdSupp).2
  have hE := hu.1.2.2 D hD hc a b hab hQ
  have hident (h : ℝ) (hh : 0 < h) (hhb : h < b-c) :
      Integrable (PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand p k d h u η G) volume ∧
      (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand p k d h u η G y ∂volume) =
        ((∫ y, T h y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)+∫ y,S h y ∂μ)/d := by
    have hsηh : tsupport η ⊆ PParabolic.spaceTimeCylinder D a (b-h) := by
      intro y hy
      exact ⟨(hsη hy).1,(hsη hy).2.1,by linarith only [(hsη hy).2.2,hhb]⟩
    obtain ⟨hi,heq⟩ := (PParabolic.IsWeakSupersolutionWith.Internal.raw_min_cylinder_identity (hu := hu) D hD hc a b hab hQ k d h hd hh η hη hcη hsηh)
    change Integrable (PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand p k d h u η G) volume ∧
      (∫ y,PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand p k d h u η G y ∂volume) =
        ((∫ y,T h y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)+∫ y,S h y ∂μ)/d
    refine ⟨hi,?_⟩
    change (∫ y,PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand p k d h u η G y ∂volume) =
      ((∫ y,T h y ∂μ)+∫ y,S h y ∂μ)/d at heq
    rw [hTtransport h] at heq
    exact heq
  constructor
  · filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (sub_pos.mpr hcb))] with h hh hhsmall
    have hh0 : 0 < h := hh
    obtain ⟨hi,heq⟩ := hident h hh0 hhsmall
    refine ⟨hi,?_⟩
    have hsηh : tsupport η ⊆ PParabolic.spaceTimeCylinder D a (b-h) := by
      intro y hy
      exact ⟨(hsη hy).1,(hsη hy).2.1,by linarith only [(hsη hy).2.2,hhsmall]⟩
    have htested := ((PParabolic.IsWeakSupersolutionWith.Internal.forward_capped_test (hu := hu) D hD hc a b hab hQ h hh0 k d hd
      η hη hcη hsηh hη01)).2.2
    have htime := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integral_capped_steklov_time_compact (hE := hE) (hc.isBounded.subset subset_closure)
      hab h hh0 k d hd.le η hη hcη hsηb)
    have hspace := ((PParabolic.IsWeakSupersolutionWith.Internal.integrable_capped_average_pairings (hu := hu) D hD hc a b hab hQ k d h hd hh0
      η hη hcη hsηb)).2
    let A := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b u)
    let W := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart d (k-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b u y)
    have halg : (fun y => A y*(η y*W y)+S h y) = (fun y => A y*W y*η y+S h y) := by
      funext y
      ring
    change 0 ≤ ∫ y,A y*(η y*W y)+S h y ∂μ at htested
    rw [halg,integral_add htime.1 hspace,htime.2] at htested
    rw [heq]
    exact div_nonneg htested hd.le
  · obtain ⟨hEi,hPi,_⟩ := (PParabolic.IsWeakSupersolutionWith.Internal.capped_interior_distribution (hu := hu) D hD hc a b hab hQ
      k d hd c hcb η hη hcη hsη hη01)
    have hCi : Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy d k*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y)
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
      ((PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integrable_timeDerivative hη hcη D).mono_measure
        (Measure.prod_mono le_rfl Measure.restrict_le_self)).const_mul _
    have hNint : (∫ y,N y ∂volume) =
        ((∫ y,E0 y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)+∫ y,P0 y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)/d := by
      have hset : (∫ y,N y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) = ∫ y,N y ∂volume := by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro y hy
        have hny : y ∉ tsupport η := fun hm => hy (hsηb hm)
        dsimp only [N]
        rw [PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand_eq_zero_of_notMem_tsupport p k d u η G hny,
          image_eq_zero_of_notMem_tsupport hny,zero_mul,zero_mul,zero_add]
      rw [← hset]
      simp_rw [N,min_limit_cap_identity p k d hd]
      rw [integral_div]
      have hsplit := integral_sub (hEi.add hPi) hCi
      simp only [Pi.add_apply] at hsplit
      rw [hsplit,integral_add hEi hPi,integral_const_mul,
        PParabolic.Equation.LocalEnergy.Weak.integral_timeDerivative_cylinder_eq_zero hη hcη hsηb,mul_zero,sub_zero]
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_right_of_positive_sequences
    intro s hs hst
    have ht := ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_primitive_time_pairing_tendsto (hE := hE) (hc.isBounded.subset subset_closure)
      k d hd.le η hη hcη hs hst)).2.2
    have hsp := ((PParabolic.IsWeakSupersolutionWith.Internal.forward_capped_spatial_limit_full_time (hu := hu) D hD hc a b hab hQ
      k d hd η hη hcη hsηb hs hst)).2.2
    have hboth := (ht.add hsp).div_const d
    change Tendsto (fun j => ((∫ y,T (s j) y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)+
      ∫ y,S (s j) y ∂μ)/d) atTop
      (𝓝 (((∫ y,E0 y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)+∫ y,P0 y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)/d)) at hboth
    rw [← hNint] at hboth
    apply hboth.congr'
    filter_upwards [hst.eventually (gt_mem_nhds (sub_pos.mpr hcb))] with j hj
    exact (hident (s j) (hs j) hj).2.symm

private theorem min_h_pairings_const_smul {n : ℕ} (p : PParabolic.Exponent) (k d h : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    {η : PParabolic.Space n × ℝ → ℝ} (hη : ContDiff ℝ 1 η) (s : ℝ) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand p k d h u (s • η) G =
      (fun y => s*PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand p k d h u η G y) ∧
    (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand p k d u (s • η) G y+
      (s • η) y*PParabolic.Equation.Internal.LocalEnergy.Weak.deltaSlope k d (u y)*‖G y‖^p.val) =
      (fun y => s*(PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand p k d u η G y+
        η y*PParabolic.Equation.Internal.LocalEnergy.Weak.deltaSlope k d (u y)*‖G y‖^p.val)) := by
  have hdt (y : PParabolic.Space n × ℝ) : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (s • η) y = s*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y := by
    unfold PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
    rw [fderiv_const_smul (hη.differentiable one_ne_zero y)]
    rfl
  have hgrad (y : PParabolic.Space n × ℝ) : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (s • η) y = s • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y := by
    apply PiLp.ext
    intro i
    change (fderiv ℝ (s • η) y) (PParabolic.FunctionSpaces.Internal.basisVec i,0) = s*(fderiv ℝ η y) (PParabolic.FunctionSpaces.Internal.basisVec i,0)
    rw [fderiv_const_smul (hη.differentiable one_ne_zero y)]
    rfl
  constructor <;> funext y
  · simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand,hdt,hgrad,inner_smul_right,Pi.smul_apply,smul_eq_mul]
    ring
  · simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand,hdt,hgrad,inner_smul_right,Pi.smul_apply,smul_eq_mul]
    ring

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.min_h_pairings_sum {n : ℕ} {ι : Type*} [Fintype ι] (p : PParabolic.Exponent) (k d h : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (ψ : ι → PParabolic.Space n × ℝ → ℝ) (hψ : ∀ i,ContDiff ℝ 1 (ψ i)) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand p k d h u (∑ i,ψ i) G =
      (fun y => ∑ i,PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand p k d h u (ψ i) G y) ∧
    (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand p k d u (∑ i,ψ i) G y+
      (∑ i,ψ i) y*PParabolic.Equation.Internal.LocalEnergy.Weak.deltaSlope k d (u y)*‖G y‖^p.val) =
      (fun y => ∑ i,(PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand p k d u (ψ i) G y+
        ψ i y*PParabolic.Equation.Internal.LocalEnergy.Weak.deltaSlope k d (u y)*‖G y‖^p.val)) := by
  have hdt (y : PParabolic.Space n × ℝ) : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (∑ i,ψ i) y = ∑ i,PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (ψ i) y := by
    unfold PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
    rw [fderiv_sum (fun i _ => (hψ i).differentiable one_ne_zero y)]
    simp only [sum_apply]
  have hgrad (y : PParabolic.Space n × ℝ) : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (∑ i,ψ i) y = ∑ i,PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (ψ i) y := by
    apply PiLp.ext
    intro j
    change (fderiv ℝ (∑ i,ψ i) y) (PParabolic.FunctionSpaces.Internal.basisVec j,0) = _
    rw [fderiv_sum (fun i _ => (hψ i).differentiable one_ne_zero y)]
    simp only [sum_apply,WithLp.ofLp_sum,Finset.sum_apply]
    rfl
  constructor <;> funext y
  · simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand,hdt,hgrad,inner_sum,Finset.sum_apply,
      Finset.mul_sum,Finset.sum_mul,Finset.sum_add_distrib]
  · simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand,hdt,hgrad,inner_sum,Finset.sum_apply,
      Finset.mul_sum,Finset.sum_mul,Finset.sum_add_distrib]

/-- Every compact smooth cylinder test, without a unit bound or a supplied
terminal-support buffer. Both are constructed from its actual support. -/
private theorem Raw.IsWeakSupersolutionOn.raw_min_cylinder_smooth_h_limit {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hc : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ U)
    (k d : ℝ) (hd : 0 < d) (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a b))
    (hφ : ∀ y,0 ≤ φ.val y) :
    (∀ᶠ h in 𝓝[>] (0:ℝ), Integrable (PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand p k d h u φ.val G) volume ∧
      0 ≤ ∫ y,PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand p k d h u φ.val G y ∂volume) ∧
    Tendsto (fun h => ∫ y,PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand p k d h u φ.val G y ∂volume)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ y,PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand p k d u φ.val G y+
        φ.val y*PParabolic.Equation.Internal.LocalEnergy.Weak.deltaSlope k d (u y)*‖G y‖^p.val ∂volume)) := by
  have hφ1 : ContDiff ℝ 1 φ.val := φ.property.1.of_le (by simp)
  obtain ⟨V,_,_,hVD,α,c,hα,_,hcb,hs⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.exists_enclosing_subcylinder hD hab φ.property.2.1 φ.property.2.2
  obtain ⟨B,hB⟩ := φ.property.1.continuous.norm.bddAbove_range_of_hasCompactSupport φ.property.2.1.norm
  have hB0 : 0 ≤ B := (norm_nonneg (φ.val 0)).trans (hB (mem_range_self 0))
  have hN : 0 < B+1 := by linarith only [hB0]
  let m := (B+1)⁻¹
  have hm : 0 < m := inv_pos.mpr hN
  let η : PParabolic.Space n × ℝ → ℝ := m • φ.val
  have hη : ContDiff ℝ 1 η := by
    simpa only [η,Pi.smul_def] using hφ1.const_smul m
  have hcη : HasCompactSupport η := φ.property.2.1.smul_left
  have hsηφ : tsupport η ⊆ tsupport φ.val := tsupport_smul_subset_right (fun _ => m) φ.val
  have hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a c := by
    intro y hy
    have h := hs (hsηφ hy)
    exact ⟨hVD (subset_closure h.1),hα.trans h.2.1,h.2.2⟩
  have hη01 : ∀ y,0 ≤ η y ∧ η y ≤ 1 := by
    intro y
    change 0 ≤ m*φ.val y ∧ m*φ.val y ≤ 1
    refine ⟨mul_nonneg hm.le (hφ y),?_⟩
    have hy : φ.val y ≤ B+1 :=
      (show φ.val y ≤ ‖φ.val y‖ by rw [Real.norm_eq_abs]; exact le_abs_self _).trans
        ((hB (mem_range_self y)).trans (by linarith))
    simpa only [m,inv_mul_cancel₀ hN.ne'] using mul_le_mul_of_nonneg_left hy hm.le
  obtain ⟨hlocal,hlim⟩ := (Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn.raw_min_cylinder_h_limit (hu := hu) D hD hc a b hab hQ k d hd c hcb
    η hη hcη hsη hη01)
  have hJ (h : ℝ) : PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand p k d h u η G =
      (fun y => m*PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand p k d h u φ.val G y) :=
    (min_h_pairings_const_smul p k d h u G hφ1 m).1
  have hL : (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand p k d u η G y+
      η y*PParabolic.Equation.Internal.LocalEnergy.Weak.deltaSlope k d (u y)*‖G y‖^p.val) =
      (fun y => m*(PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand p k d u φ.val G y+
        φ.val y*PParabolic.Equation.Internal.LocalEnergy.Weak.deltaSlope k d (u y)*‖G y‖^p.val)) :=
    (min_h_pairings_const_smul p k d 0 u G hφ1 m).2
  constructor
  · filter_upwards [hlocal] with h hh
    rw [hJ h,integral_const_mul] at hh
    exact ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hm.ne') _).mp hh.1,
      nonneg_of_mul_nonneg_right hh.2 hm⟩
  · simp_rw [hJ,integral_const_mul] at hlim
    rw [hL,integral_const_mul] at hlim
    have ht := hlim.const_mul m⁻¹
    simpa only [← mul_assoc,inv_mul_cancel₀ hm.ne',one_mul] using ht

/-- Assuming `hu` is a raw weak supersolution on the open set `U`, for every
nonnegative smooth test `φ` the regularized integrals are eventually integrable
and nonnegative and converge to the stated limiting integral. -/
private theorem Raw.IsWeakSupersolutionOn.raw_min_h_passage {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p U u G) (k d : ℝ) (hd : 0 < d)
    (φ : PParabolic.Analysis.smoothTestSubmodule U) (hφ : ∀ y,0 ≤ φ.val y) :
    (∀ᶠ h in 𝓝[>] (0:ℝ), Integrable (PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand p k d h u φ.val G) (volume.restrict U) ∧
      0 ≤ ∫ y,PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand p k d h u φ.val G y ∂volume.restrict U) ∧
    Tendsto (fun h => ∫ y,PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand p k d h u φ.val G y ∂volume.restrict U)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ y,PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand p k d u φ.val G y+
        φ.val y*PParabolic.Equation.Internal.LocalEnergy.Weak.deltaSlope k d (u y)*‖G y‖^p.val ∂volume.restrict U)) := by
  classical
  choose D a b hD hc hab hQ hy using (PParabolic.Equation.Internal.LocalEnergy.Weak.exists_point_interior_cylinder hU)
  let V : U → Set (PParabolic.Space n × ℝ) := fun y => PParabolic.spaceTimeCylinder (D y) (a y) (b y)
  have ho (y : U) : IsOpen (V y) := (hD y).prod isOpen_Ioo
  have hb (y : U) : Bornology.IsBounded (V y) := by
    have hprod : IsCompact (closure (D y) ×ˢ Icc (a y) (b y)) := (hc y).prod isCompact_Icc
    apply hprod.isBounded.subset
    intro z hz
    exact ⟨subset_closure hz.1,⟨hz.2.1.le,hz.2.2.le⟩⟩
  have hVU (y : U) : V y ⊆ U := fun z hz =>
    hQ y ⟨subset_closure hz.1,⟨hz.2.1.le,hz.2.2.le⟩⟩
  have hcover : tsupport φ.val ⊆ ⋃ y : U,V y := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z,φ.property.2.2 hz⟩,hy ⟨z,φ.property.2.2 hz⟩⟩
  obtain ⟨s,hs⟩ := φ.property.2.1.elim_finite_subcover V ho hcover
  let I := {y : U // y ∈ s}
  let : Fintype I := inferInstanceAs (Fintype {y // y ∈ s})
  have hcoverI : tsupport φ.val ⊆ ⋃ i : I,V i.val := by
    intro z hz
    obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.mp (hs hz)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hzi⟩
  obtain ⟨χ,hχ,hcχ,hsχ,hχ0,hχ1⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_joint_finite_smooth_partition φ.property.2.1
    (fun i : I => V i.val) (fun i => ho i.val) (fun i => hb i.val) hcoverI
  let ψ : I → PParabolic.Space n × ℝ → ℝ := fun i y => χ i y*φ.val y
  have hψ (i : I) : ContDiff ℝ ∞ (ψ i) := (hχ i).mul φ.property.1
  have hcψ (i : I) : HasCompactSupport (ψ i) := (hcχ i).mul_right
  have hsψ (i : I) : tsupport (ψ i) ⊆ V i.val :=
    (tsupport_mul_subset_left (f := χ i) (g := φ.val)).trans (hsχ i)
  have hψ0 (i : I) : ∀ y,0 ≤ ψ i y := fun y => mul_nonneg (hχ0 i y) (hφ y)
  have hsum : (∑ i,ψ i) = φ.val := by
    funext z
    simp only [Finset.sum_apply,ψ]
    rw [← Finset.sum_mul]
    by_cases hz : z ∈ tsupport φ.val
    · rw [hχ1 z hz,one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz,mul_zero]
  let J := fun h y => PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand p k d h u φ.val G y
  let N := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand p k d u φ.val G y+φ.val y*PParabolic.Equation.Internal.LocalEnergy.Weak.deltaSlope k d (u y)*‖G y‖^p.val
  let Ji := fun (i : I) h y => PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand p k d h u (ψ i) G y
  let Ni := fun (i : I) y => PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand p k d u (ψ i) G y+ψ i y*PParabolic.Equation.Internal.LocalEnergy.Weak.deltaSlope k d (u y)*‖G y‖^p.val
  have hlocal (i : I) :
      (∀ᶠ h in 𝓝[>] (0:ℝ),Integrable (Ji i h) volume ∧ 0 ≤ ∫ y,Ji i h y ∂volume) ∧
      Tendsto (fun h => ∫ y,Ji i h y ∂volume) (𝓝[>] (0:ℝ)) (𝓝 (∫ y,Ni i y ∂volume)) := by
    let Φ : PParabolic.Analysis.smoothTestSubmodule (V i.val) := ⟨ψ i,hψ i,hcψ i,hsψ i⟩
    exact (Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn.raw_min_cylinder_smooth_h_limit (hu := hu) (D i.val) (hD i.val) (hc i.val)
      (a i.val) (b i.val) (hab i.val) (hQ i.val) k d hd Φ (hψ0 i))
  have hNi (i : I) : Integrable (Ni i) volume := by
    let ΦU : PParabolic.Analysis.smoothTestSubmodule U := ⟨ψ i,hψ i,hcψ i,(hsψ i).trans (hVU i.val)⟩
    have hNU := ((Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn.integrable_min_h_limit (hu := hu) hU k d hd ΦU (hψ0 i))).2
    apply IntegrableOn.integrable_of_forall_notMem_eq_zero hNU
    intro y hyU
    have hny : y ∉ tsupport (ψ i) := fun hm => hyU (hVU i.val (hsψ i hm))
    change PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand p k d u (ψ i) G y+ψ i y*PParabolic.Equation.Internal.LocalEnergy.Weak.deltaSlope k d (u y)*‖G y‖^p.val = 0
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand_eq_zero_of_notMem_tsupport p k d u (ψ i) G hny,
      image_eq_zero_of_notMem_tsupport hny,zero_mul,zero_mul,zero_add]
  have hJsum (h : ℝ) : J h = fun y => ∑ i,Ji i h y := by
    have hh := (PParabolic.Equation.Internal.LocalEnergy.Weak.min_h_pairings_sum p k d h u G ψ (fun i => (hψ i).of_le (by simp))).1
    rw [hsum] at hh
    exact hh
  have hNsum : N = fun y => ∑ i,Ni i y := by
    have hh := (PParabolic.Equation.Internal.LocalEnergy.Weak.min_h_pairings_sum p k d 0 u G ψ (fun i => (hψ i).of_le (by simp))).2
    rw [hsum] at hh
    exact hh
  have heqJ (h : ℝ) : (∫ y,J h y ∂volume.restrict U) = ∫ y,J h y ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hyU
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand_eq_zero_of_notMem_tsupport p k d h u φ.val G
      (fun hm => hyU (φ.property.2.2 hm))
  have heqN : (∫ y,N y ∂volume.restrict U) = ∫ y,N y ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hyU
    have hny : y ∉ tsupport φ.val := fun hm => hyU (φ.property.2.2 hm)
    dsimp only [N]
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand_eq_zero_of_notMem_tsupport p k d u φ.val G hny,
      image_eq_zero_of_notMem_tsupport hny,zero_mul,zero_mul,zero_add]
  have hev : ∀ᶠ h in 𝓝[>] (0:ℝ),∀ i : I,Integrable (Ji i h) volume ∧
      0 ≤ ∫ y,Ji i h y ∂volume := eventually_all.mpr fun i => (hlocal i).1
  constructor
  · filter_upwards [hev] with h hh
    have hJg : Integrable (J h) volume := by
      rw [hJsum h]
      exact integrable_finsetSum Finset.univ (fun i _ => (hh i).1)
    refine ⟨hJg.mono_measure Measure.restrict_le_self,?_⟩
    change 0 ≤ ∫ y,J h y ∂volume.restrict U
    rw [heqJ h,hJsum h,integral_finsetSum Finset.univ (fun i _ => (hh i).1)]
    exact Finset.sum_nonneg fun i _ => (hh i).2
  · have hNint : (∑ i,∫ y,Ni i y ∂volume) = ∫ y,N y ∂volume := by
      rw [hNsum,integral_finsetSum Finset.univ (fun i _ => hNi i)]
    have ht := tendsto_finsetSum Finset.univ (fun i _ => (hlocal i).2)
    rw [hNint] at ht
    have htJ : Tendsto (fun h => ∫ y,J h y ∂volume) (𝓝[>] (0:ℝ)) (𝓝 (∫ y,N y ∂volume)) := by
      apply ht.congr'
      filter_upwards [hev] with h hh
      rw [hJsum h,integral_finsetSum Finset.univ (fun i _ => (hh i).1)]
    change Tendsto (fun h => ∫ y,J h y ∂volume.restrict U)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ y,N y ∂volume.restrict U))
    simpa only [heqJ,heqN] using htJ

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.weak_min_h_limit {n : ℕ} (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ))
    (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G) (k d : ℝ) (hd : 0 < d)
    (phi : PParabolic.Analysis.smoothTestSubmodule U) (hphi : ∀ y, 0 ≤ phi.val y) :
    let mu := volume.restrict U
    let limitIntegrand := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand p k d u phi.val G y +
      phi.val y*PParabolic.Equation.Internal.LocalEnergy.Weak.deltaSlope k d (u y)*‖G y‖^p.val
    Integrable limitIntegrand mu ∧
    (∀ᶠ h in 𝓝[>] (0:ℝ), Integrable (PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand p k d h u phi.val G) mu ∧
      0 ≤ ∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand p k d h u phi.val G y ∂mu) ∧
    Tendsto (fun h => ∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.minRegularizedIntegrand p k d h u phi.val G y ∂mu)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ y, limitIntegrand y ∂mu)) ∧
    (∀ hregion : Set (PParabolic.Space n × ℝ), IsCompact hregion → hregion ⊆ U →
      Tendsto (fun h => eLpNorm (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.rawSteklovValue h u y-u y) p.q
        (volume.restrict hregion)) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (fun h => eLpNorm (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.rawSteklovGradient h G y-G y) p.q
        (volume.restrict hregion)) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (fun h => eLpNorm (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.rawSteklovFlux p h G y-PParabolic.Equation.pFlux p (G y)) p.dual.q
        (volume.restrict hregion)) (𝓝[>] (0:ℝ)) (𝓝 0)) ∧
    0 ≤ ∫ y, limitIntegrand y ∂mu ∧
    0 ≤ -∫ y, phi.val y*PParabolic.Equation.Internal.LocalEnergy.Weak.deltaSlope k d (u y)*‖G y‖^p.val ∂mu ∧
    0 ≤ ∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand p k d u phi.val G y ∂mu := by
  obtain ⟨hN,hL⟩ := (Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn.integrable_min_h_limit (hu := hu) hU k d hd phi hphi)
  obtain ⟨hsmall,hlim⟩ := (Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn.raw_min_h_passage (hu := hu) hU k d hd phi hphi)
  have hLnonneg : 0 ≤ ∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.minNonenergyIntegrand p k d u phi.val G y+
      phi.val y*PParabolic.Equation.Internal.LocalEnergy.Weak.deltaSlope k d (u y)*‖G y‖^p.val ∂volume.restrict U :=
    ge_of_tendsto hlim (hsmall.mono fun _ hh => hh.2)
  have henergy := PParabolic.Equation.Internal.LocalEnergy.Weak.weak_min_favorable_energy p U hU u G hu k d hd phi hphi
  refine ⟨hL,hsmall,hlim,?_,hLnonneg,henergy.2,?_⟩
  · intro hregion hc hsub
    exact hu.1.raw_averages_tendsto_compact hU hregion hc hsub
  · have hadd := integral_add hN henergy.1
    rw [hadd] at hLnonneg
    linarith only [hLnonneg,henergy.2]

end Wiener.LocalEnergy.Weak
