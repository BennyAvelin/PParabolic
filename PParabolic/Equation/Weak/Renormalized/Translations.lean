/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Renormalized.NonlinearTest
public import PParabolic.Equation.Weak.AveragedResidual.VectorResidual
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Renormalized
end Wiener.LocalEnergy.Weak.Renormalized


/-! Strong time translation of literal global joint representatives. Spatial
zero extension permits the usual Haar action without a boundary assumption. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Weak.Renormalized

def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate {n : ℕ} {X : Type*} (h : ℝ) (f : PParabolic.Space n × ℝ → X)
    (y : PParabolic.Space n × ℝ) : X := f (y.1, y.2+h)

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_timeTranslate {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    (p : PParabolic.Exponent) {f : PParabolic.Space n × ℝ → X} (hf : MemLp f p.q volume) (h : ℝ) :
    MemLp (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate h f) p.q volume :=
  hf.comp_measurePreserving
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving volume h)

/-- Genuine joint source membership produces strong time translation. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_timeTranslate_sub {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    (p : PParabolic.Exponent) {f : PParabolic.Space n × ℝ → X} (hf : MemLp f p.q volume) :
    Tendsto (fun h => eLpNorm (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate h f y - f y) p.q volume)
      (𝓝 0) (𝓝 0) := by
  let : Fact (p.q ≠ ∞) := ⟨ENNReal.ofReal_ne_top⟩
  let : (volume : Measure (PParabolic.Space n × ℝ)).IsAddLeftInvariant := by
    change ((volume : Measure (PParabolic.Space n)).prod (volume : Measure ℝ)).IsAddLeftInvariant
    infer_instance
  let : ContinuousVAdd (PParabolic.Space n × ℝ)ᵈᵃᵃ (Lp X p.q (volume : Measure (PParabolic.Space n × ℝ))) :=
    MeasureTheory.Lp.instContinuousVAddDomAddAct (X := PParabolic.Space n × ℝ)
      (M := PParabolic.Space n × ℝ) (E := X) (μ := volume) (p := p.q)
  have hc : Continuous (fun h : ℝ =>
      edist ((DomAddAct.mk ((0 : PParabolic.Space n), h) : (PParabolic.Space n × ℝ)ᵈᵃᵃ) +ᵥ hf.toLp f)
        (hf.toLp f)) := by
    have hm : Continuous (fun h : ℝ =>
        (DomAddAct.mk ((0 : PParabolic.Space n),h) : (PParabolic.Space n × ℝ)ᵈᵃᵃ)) :=
      DomAddAct.continuous_mk.comp (continuous_const.prodMk continuous_id)
    exact (hm.vadd (continuous_const : Continuous (fun _ : ℝ => hf.toLp f))).edist
      continuous_const
  have heq (h : ℝ) :
      edist ((DomAddAct.mk ((0 : PParabolic.Space n), h) : (PParabolic.Space n × ℝ)ᵈᵃᵃ) +ᵥ hf.toLp f)
        (hf.toLp f) = eLpNorm (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate h f y - f y) p.q volume := by
    rw [DomAddAct.mk_vadd_toLp, Lp.edist_toLp_toLp]
    congr 1
    funext ⟨x,t⟩
    change f (0+x,h+t) - f (x,t) = f (x,t+h) - f (x,t)
    rw [zero_add, add_comm h]
  simpa only [heq, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate, add_zero, sub_self, eLpNorm_zero'] using
    hc.tendsto (0 : ℝ)

end Wiener.LocalEnergy.Weak.Renormalized
