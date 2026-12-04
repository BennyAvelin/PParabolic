/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.PrimitiveLimit
public import PParabolic.Comparison.DifferenceEnergy.PowerProfile
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- Actual moving power primitives converge from the original two energies,
original AE L2 slices and original bounded difference. -/
theorem _root_.PParabolic.Comparison.Internal.Necessity.difference_power_primitive_limit {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (b T : ℝ)
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu)
    (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
    (hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
      MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
      MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
      (∫ x in D, |u (x,t)|^2)+(∫ x in D, |v (x,t)|^2) ≤ C)
    (hbounded : ∃ M : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
      0 ≤ v y-u y ∧ v y-u y ≤ M)
    (ell : ℝ) (hell : 2 ≤ ell) (eta : ℝ → ℝ)
    (heta : ContDiff ℝ (⊤ : ℕ∞) eta) (hc : HasCompactSupport eta)
    {s : ℕ → ℝ} (hs : ∀ k, 0 < s k) (hst : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun k => ∫ y,
      (PParabolic.Comparison.Internal.zeroExtendedAverageValue b T (s k) (fun z => v z-u z) y)^ell*deriv eta y.2
        ∂(volume.restrict D).prod volume) atTop
      (𝓝 (∫ y, (v y-u y)^ell*deriv eta y.2 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) := by
  have hL := PParabolic.Comparison.Internal.Necessity.difference_originals_memLp_two p n D b T u v Gu Gv hu hv hL2
  obtain ⟨M,hM⟩ := hbounded
  exact PParabolic.Comparison.Internal.tendsto_source_power_primitive D b T (fun y => v y-u y) (hL.2.sub hL.1)
    M hM ell hell eta heta hc hs hst
end Wiener.Necessity
