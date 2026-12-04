/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

import Mathlib.Analysis.InnerProductSpace.Calculus
namespace Wiener
end Wiener
namespace Wiener.Analysis
end Wiener.Analysis
namespace Wiener.Analysis.Brouwer
end Wiener.Analysis.Brouwer


public section

open scoped ContDiff

open Set Metric MeasureTheory

namespace Wiener.Analysis.Brouwer

theorem _root_.PParabolic.Analysis.Internal.Analysis.Brouwer.det_fderiv_eq_zero_of_sphere_range (n : ℕ) (hn : 0 < n)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hr : DifferentiableOn ℝ r (ball 0 1))
    (hs : Set.MapsTo r (ball (0 : EuclideanSpace ℝ (Fin n)) 1) (sphere 0 1)) :
    ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, (fderiv ℝ r x).det = 0 := by
  by_cases hn0 : n = 0
  · exact (Nat.ne_of_gt hn hn0).elim
  intro x hx
  have hd := (hr x hx).differentiableAt (isOpen_ball.mem_nhds hx)
  have heq : (fun y => ‖r y‖ ^ 2) =ᶠ[nhds x] (fun _ => (1 : ℝ)) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    have hy' : ‖r y‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hs hy
    rw [hy', one_pow]
  have hz := (hd.hasFDerivAt.norm_sq).congr_of_eventuallyEq heq.symm
  have hz' := hz.unique (hasFDerivAt_const (1 : ℝ) x)
  by_contra hdet
  have hu : IsUnit (fderiv ℝ r x).toLinearMap.det := isUnit_iff_ne_zero.mpr hdet
  obtain ⟨v, hv⟩ := (LinearMap.equivOfIsUnitDet hu).surjective (r x)
  have hv' : (fderiv ℝ r x) v = r x := by
    simpa only [LinearMap.equivOfIsUnitDet_apply, ContinuousLinearMap.coe_coe] using hv
  have hp := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L v) hz'
  simp only [ContinuousLinearMap.comp_apply, smul_apply, zero_apply,
    innerSL_apply_apply] at hp
  rw [hv', real_inner_self_eq_norm_sq] at hp
  have hx' : ‖r x‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hs hx
  rw [hx'] at hp
  norm_num at hp

end Wiener.Analysis.Brouwer
