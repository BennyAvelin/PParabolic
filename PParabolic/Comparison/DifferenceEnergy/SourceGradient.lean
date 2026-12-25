/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.GradientLimit
public import Mathlib.Analysis.SpecificLimits.Basic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- Genuine source membership of the literal nonlinear physical gradient. -/
theorem _root_.PParabolic.Comparison.Internal.Necessity.source_power_test_gradient_memLp {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (b T : ℝ) (w : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hw : MemLp w p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hg : MemLp g p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (M : ℝ) (hb : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ w y ∧ w y ≤ M)
    (ell : ℝ) (hell : 2 ≤ ell) (eta : ℝ → ℝ) (heta : Continuous eta) (hc : HasCompactSupport eta) :
    MemLp (fun y => (ell*(ell-1)*eta y.2*(w y)^(ell-2)) • g y) p.q
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
  let s := fun k : ℕ => (1 : ℝ)/((k+2 : ℕ) : ℝ)
  have hsp (k : ℕ) : 0 < s k := by dsimp [s];positivity
  have hst : Tendsto s atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2)
  have hgrad := PParabolic.Comparison.Internal.Necessity.moving_power_gradient_limit p D b T w g hw hg M hb ell hell eta heta hc hsp hst
  have hx := hgrad.2.1
  change MemLp ((univ ×ˢ Ioo b T).indicator (fun y => (ell*(ell-1)*eta y.2*(w y)^(ell-2)) • g y))
    p.q ((volume.restrict D).prod volume) at hx
  rw [memLp_indicator_iff_restrict (MeasurableSet.univ.prod measurableSet_Ioo).nullMeasurableSet] at hx
  have hm : ((volume.restrict D).prod (volume : Measure ℝ)).restrict (univ ×ˢ Ioo b T) =
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]
    rfl
  rwa [hm] at hx
end Wiener.Necessity
