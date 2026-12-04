/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Source
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.NonnegativeDensity
public import PParabolic.Analysis.SmoothCompactApproximation
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.TraceKernel
public import PParabolic.Equation.Replacement.Order.BoundaryNorm
namespace Wiener
end Wiener

public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Wiener

theorem _root_.PParabolic.Equation.Internal.exists_positivePart_with_spatialTrace
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (z : PParabolic.Sobolev p hD) :
    ∃ w : PParabolic.Sobolev p hD,
      (w.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] (fun x => max (z.val.fst x) 0) ∧
      (w.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D]
        (fun x => if 0 < z.val.fst x then z.val.snd x else 0) ∧
      (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p hD hb hl w : PParabolic.HilbertVec n → ℝ)
        =ᵐ[PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D]
        fun x => max (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p hD hb hl z x) 0 := by
  obtain ⟨w, hw, hg, ht, _hzero⟩ :=
    PParabolic.Equation.Internal.Replacement.spatialTrace_shifted_positivePart hn p D hD hb hl z 0 0
  have hzv : ((0 : PParabolic.Sobolev p hD).val.fst : PParabolic.Space n → ℝ)
      =ᵐ[volume.restrict D] (fun _ => 0) := by
    change ((0 : Lp ℝ p.q (volume.restrict D)) : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] _
    exact Lp.coeFn_zero ℝ p.q (volume.restrict D)
  have hzg : ((0 : PParabolic.Sobolev p hD).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)
      =ᵐ[volume.restrict D] (fun _ => 0) := by
    change ((0 : Lp (PParabolic.HilbertVec n) p.q (volume.restrict D)) : PParabolic.Space n → PParabolic.HilbertVec n)
      =ᵐ[volume.restrict D] _
    exact Lp.coeFn_zero (PParabolic.HilbertVec n) p.q (volume.restrict D)
  have hzt : (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p hD hb hl (0 : PParabolic.Sobolev p hD) :
      PParabolic.HilbertVec n → ℝ) =ᵐ[PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D] (0 : PParabolic.HilbertVec n → ℝ) := by
    rw [map_zero]
    exact Lp.coeFn_zero ℝ p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D)
  refine ⟨w, ?_, ?_, ?_⟩
  · filter_upwards [hw, hzv] with x hx hz
    rw [hz] at hx
    simpa only [sub_zero, max_self] using hx
  · filter_upwards [hg, hzv, hzg] with x hx hzv' hzg'
    rw [hzv', hzg'] at hx
    simpa only [sub_zero] using hx
  · filter_upwards [ht, hzt] with x hx hz
    rw [hz] at hx
    simpa only [Pi.zero_apply, sub_zero, max_self] using hx

end Wiener
end
