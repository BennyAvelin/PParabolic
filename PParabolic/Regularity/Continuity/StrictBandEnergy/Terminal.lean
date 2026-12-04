/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Exponent
public import PParabolic.Analysis.Euclidean
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.RawOpen
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Order.Filter.Defs
public import PParabolic.Equation.Scaling.Definitions
public import PParabolic.Equation.Scaling.Geometry
public import PParabolic.Regularity.Degenerate.MeasureToPointBackwardEnergy
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PParabolic.Equation.Weak.JointTest
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import PParabolic.Regularity.Continuity.StrictBandEnergy.StrictSliceVectorBands
import PParabolic.Regularity.Continuity.StrictBandEnergy.EndpointEnergyEstimate
import PParabolic.Regularity.Continuity.StrictBandEnergy.TerminalGradientBound
import PParabolic.Regularity.Continuity.StrictBandEnergy.SharedEnergyBounds
import Mathlib.Tactic
namespace Wiener
end Wiener


public section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Wiener

/-- Monotone terminal passage along every endpoint approaching S from below. -/
theorem _root_.PParabolic.Regularity.Internal.dr64_terminal_lintegral_tendsto {n : ℕ} {S : ℝ} (_hS : 0 < S)
    (F : PParabolic.Space n × ℝ → ℝ≥0∞)
    (hFm : AEMeasurable F
      (volume.restrict ({x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (S/8) S))) :
    Tendsto (fun s : ℝ => ∫⁻ z in
      {x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (S/8) s, F z ∂volume)
      (nhdsWithin S (Iio S))
      (𝓝 (∫⁻ z in {x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (S/8) S, F z ∂volume)) := by
  let K : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 4}
  let E : Set (PParabolic.Space n × ℝ) := K ×ˢ Ioo (S/8) S
  let Q : ℝ → Set (PParabolic.Space n × ℝ) := fun s => K ×ˢ Ioo (S/8) s
  let l : Filter ℝ := nhdsWithin S (Iio S)
  have hK : MeasurableSet K :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.source_cube_open_compact (n := n) (by norm_num : (0:ℝ) < 4)).1.measurableSet
  have hE : MeasurableSet E := hK.prod measurableSet_Ioo
  have hconv : Tendsto id l (𝓝 S) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hcover : AECover (volume.restrict E) l Q := by
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem hE] with z hz
      filter_upwards [hconv.eventually (eventually_gt_nhds hz.2.2)] with s hs
      exact ⟨hz.1,hz.2.1,hs⟩
    · intro s
      exact hK.prod measurableSet_Ioo
  have hlimit := hcover.lintegral_tendsto_of_countably_generated hFm
  have heq : (fun s : ℝ => ∫⁻ z in Q s, F z ∂volume.restrict E) =ᶠ[l]
      (fun s : ℝ => ∫⁻ z in Q s, F z ∂volume) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsub : Q s ⊆ E := by
      intro z hz
      exact ⟨hz.1,hz.2.1,lt_trans hz.2.2 hs⟩
    rw [Measure.restrict_restrict_of_subset hsub]
  have hresult := hlimit.congr' heq
  simpa only [l,Q,E,K] using hresult

end Wiener

namespace Wiener

/-- Terminal convergence and the energy bound for one original raw gradient. -/
private theorem dr64_source_terminal_gradient_limit {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m : ℕ), 1 ≤ m → ∀ (L0 : ℝ), 0 < L0 →
      ∀ (S : ℝ), S = 8*(L0/(2:ℝ)^m)^(2-p.val) →
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) S ⊆ U →
      ∀ (w : PParabolic.Space n × ℝ → ℝ), PParabolic.IsWeakSupersolution p U w →
      (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        {x : PParabolic.Space n | ∀ i, |x i| < 16} 0 S, 0 ≤ w z) →
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.IsWeakSupersolutionWith p U w G ∧
        ∀ j ≤ m,
          (∀ᵐ t ∂volume.restrict (Ioo (S/8) S),
            PParabolic.FunctionSpaces.HasWeakGradientOn {x : PParabolic.Space n | ∀ i, |x i| < 4}
              (fun x => max (L0/(2:ℝ)^j-w (x,t)) 0)
              (fun x i => if w (x,t)<L0/(2:ℝ)^j then -G (x,t) i else 0)) ∧
          (∫⁻ z in {x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (S/8) S,
            ENNReal.ofReal (‖if w z < L0/(2:ℝ)^j then -G z else 0‖^p.val) ∂volume ≤
              ENNReal.ofReal (C*(L0/(2:ℝ)^j)^p.val*S)) ∧
          Tendsto (fun s : ℝ => ∫⁻ z in
            {x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (S/8) s,
              ENNReal.ofReal (‖if w z < L0/(2:ℝ)^j then -G z else 0‖^p.val) ∂volume)
            (nhdsWithin S (Iio S))
            (𝓝 (∫⁻ z in {x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (S/8) S,
              ENNReal.ofReal (‖if w z < L0/(2:ℝ)^j then -G z else 0‖^p.val) ∂volume)) := by
  obtain ⟨C,hC,hSource⟩ := PParabolic.Regularity.Internal.dr64_step1_claim1_terminal_gradient_bound hn p hp
  refine ⟨C,hC,?_⟩
  intro m hm L0 hL0 S hS U hU hcontain w hw hnon
  obtain ⟨G,hRaw,hLevels⟩ := hSource m hm L0 hL0 S hS U hU hcontain w hw hnon
  have hSpos : 0 < S := by rw [hS]; positivity
  have hsub : {x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (S/8) S ⊆ U := by
    intro z hz
    apply hcontain
    refine ⟨?_,?_⟩
    · intro i
      exact lt_trans (hz.1 i) (by norm_num : (4:ℝ) < 16)
    · exact ⟨by linarith [hz.2.1],hz.2.2⟩
  have hwmeas := hRaw.1.1.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hGmeas := hRaw.1.2.1.mono_measure (Measure.restrict_mono hsub le_rfl)
  refine ⟨G,hRaw,?_⟩
  intro j hj
  let k : ℝ := L0/(2:ℝ)^j
  have hset : NullMeasurableSet {z | w z < k}
      (volume.restrict ({x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (S/8) S)) :=
    hwmeas.nullMeasurableSet_lt aestronglyMeasurable_const
  have hfun : AEMeasurable (fun z => if w z < k then -G z else 0)
      (volume.restrict ({x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (S/8) S)) := by
    have h := hGmeas.aemeasurable.neg.indicator₀ hset
    have heq : (fun z => if w z < k then -G z else 0) =
        {z | w z < k}.indicator (fun z => -G z) := by
      funext z
      by_cases hz : w z < k <;> simp [hz]
    rw [heq]
    exact h
  have hFm : AEMeasurable (fun z => ENNReal.ofReal
      (‖if w z < k then -G z else 0‖^p.val))
      (volume.restrict ({x : PParabolic.Space n | ∀ i, |x i| < 4} ×ˢ Ioo (S/8) S)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hfun.norm.pow_const p.val)
  exact ⟨(hLevels j hj).1,(hLevels j hj).2,
    PParabolic.Regularity.Internal.dr64_terminal_lintegral_tendsto hSpos _ hFm⟩

end Wiener
