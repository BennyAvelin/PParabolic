/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SourceGraphConvergence
import PParabolic.FunctionSpaces.GelfandTriple.AbstractEnergy.WidthFamily
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- A fixed dual source path pairs continuously with a graph-norm convergent
positive-parameter family, over the entire source filter. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_smoothing_dual_pairing_limit {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a b : ℝ} (p : PParabolic.Exponent) (f : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ X)
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (w : ℝ → PParabolic.FunctionSpaces.Evolution.Time a b → X) (z : PParabolic.FunctionSpaces.Evolution.Time a b → X)
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hw : ∀ δ : ℝ, 0 < δ → MemLp (w δ) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hlim : Tendsto (fun δ : ℝ => eLpNorm (fun t => w δ t-z t) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0)) :
    Integrable (fun t => f t (z t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
    (∀ δ : ℝ, 0 < δ → Integrable (fun t => f t (w δ t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) ∧
    Tendsto (fun δ : ℝ => ∫ t, f t (w δ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ t, f t (z t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) := by
  have hi := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hf hz
  refine ⟨hi, fun δ hδ => PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hf (hw δ hδ), ?_⟩
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro d hd
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hd.eventually self_mem_nhdsWithin)
  let d' : ℕ → ℝ := fun j => d (j+N)
  have hp : ∀ j, 0 < d' j := fun j => hN (j+N) (Nat.le_add_left N j)
  have hd' : Tendsto d' atTop (nhdsWithin 0 (Ioi 0)) := (Filter.tendsto_add_atTop_iff_nat N).2 hd
  have hF : ∀ j, MemLp (w (d' j)) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := fun j => hw _ (hp j)
  have hFlim : Tendsto (fun j => eLpNorm (w (d' j)-z) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) atTop (𝓝 0) := hlim.comp hd'
  have hGlim : Tendsto (fun _ : ℕ => eLpNorm (f-f) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) atTop (𝓝 0) := by
    have hzfun : f - f = (0 : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ X) := sub_self f
    rw [hzfun]
    change Tendsto (fun _ : ℕ => eLpNorm (fun _ : PParabolic.FunctionSpaces.Evolution.Time a b => (0 : StrongDual ℝ X)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) atTop (𝓝 0)
    have hzv : eLpNorm (fun _ : PParabolic.FunctionSpaces.Evolution.Time a b => (0 : StrongDual ℝ X)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) = 0 := @eLpNorm_zero' (PParabolic.FunctionSpaces.Evolution.Time a b) _ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) (StrongDual ℝ X) _ _
    simp only [hzv]
    exact tendsto_const_nhds
  have hL1 := PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.R2WorkConvolution.tendsto_pairing_L1_of_strong_filter p hf hz hF (fun _ => hf) hFlim hGlim
  have hseq : Tendsto (fun j => ∫ t, f t (w (d' j) t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) atTop
      (𝓝 (∫ t, f t (z t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) := by
    apply (tendsto_iff_norm_sub_tendsto_zero).2
    apply squeeze_zero (fun _ => norm_nonneg _) ?_ hL1
    intro j
    rw [← integral_sub (PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hf (hF j)) hi]
    exact norm_integral_le_integral_norm _
  exact (Filter.tendsto_add_atTop_iff_nat N).1 hseq
end Wiener.Resolutivity.Dirichlet
end
