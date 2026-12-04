/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SmoothZeroTrace
import PParabolic.FunctionSpaces.Sobolev.GlobalSobolevChain
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- Smooth bounded-derivative composition of a mixed graph path remains an
Lp-in-time mixed graph path with its original chain gradient. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_graph_smooth_mixed_path {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (a b : ℝ) (q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hq : MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (h : ℝ → ℝ) (hc : ContDiff ℝ (⊤ : ℕ∞) h) (hzero : h 0 = 0)
    (C : ℝ) (hbound : ∀ r, |deriv h r| ≤ C) :
    ∃ w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD,
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        ((w t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => h ((q t).val.snd x)) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        ((w t).val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
          deriv h ((q t).val.snd x) • (q t).val.fst.val.snd x := by
  have hzdata := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_graph_smooth_zeroTrace_path p hD hDb a b q hq h hc hzero C hbound
  rcases hzdata with ⟨z,hz,hzv,hzg⟩
  let lip := PParabolic.FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound (hc.of_le (by simp)) hbound
  let Q : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.ValueLp D := fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (q t)
  have hQ : MemLp Q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD).comp_memLp' hq
  let H : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.ValueLp D := fun t => lip.compLp hzero (Q t)
  have hzeroLp : lip.compLp hzero (0 : PParabolic.FunctionSpaces.ValueLp D) = 0 := by
    apply norm_eq_zero.mp
    have ht := lip.norm_compLp_le hzero (0 : PParabolic.FunctionSpaces.ValueLp D)
    simp only [norm_zero, mul_zero] at ht
    exact le_antisymm ht (norm_nonneg _)
  have hH : MemLp H p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    (lip.lipschitzWith_compLp hzero).comp_memLp hzeroLp hQ
  have hHv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (H t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => h ((q t).val.snd x) := by
    filter_upwards with t
    exact lip.coeFn_compLp hzero (Q t)
  have hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (H t : PParabolic.Space n → ℝ) := by
    filter_upwards [hzv,hHv] with t h1 h2
    exact h1.trans h2.symm
  have hwdata := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.combine_zeroTrace_and_L2_paths p hD z H hz hH hshared
  rcases hwdata with ⟨w,hw,hwident⟩
  refine ⟨w,hw,?_,?_⟩
  · filter_upwards [hwident,hHv] with t ht hvalue
    rw [ht.2]
    exact hvalue
  · filter_upwards [hwident,hzg] with t ht hgrad
    rw [ht.1]
    exact hgrad

end Wiener.Resolutivity.Dirichlet
end
