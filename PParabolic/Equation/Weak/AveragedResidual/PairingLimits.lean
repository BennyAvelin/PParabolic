/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.AveragedResidual.FluxLimit
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.HasEnergyOn
end Wiener.LocalEnergy.Weak.HasEnergyOn


/-! The finite-cap primitive time term passes to the original difference
energy; the reaction pairing is continuous under strong Holder convergence. -/
public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.LocalEnergy.Weak

/-- The time-cutoff pairing of the capped backward-test primitive converges
for the original difference field. This is the actual temporal term used when
passing the finite Steklov parameter to zero. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_difference_time_pairing_tendsto
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {a b : ℝ}
    {U V : PParabolic.Space n × ℝ → ℝ} {GU GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hU : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b U GU) (hV : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b V GV)
    (hD : IsOpen D) (hb : Bornology.IsBounded D) (k : ℝ) (hk : 0 ≤ k)
    (η : PParabolic.Space n × ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    {s : ℕ → ℝ} (hs : ∀ j, 0 < s j) (hst : Tendsto s atTop (𝓝 0)) :
    let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
    let N := fun y => -(U y-V y)
    let E := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k (0-N y)
    let Es := fun j y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k
      (0-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b N y)
    Tendsto (fun j => ∫ y, Es j y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂μ) atTop
      (𝓝 (∫ y, E y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂μ)) := by
  dsimp only
  let N : PParabolic.Space n × ℝ → ℝ := fun y => -(U y-V y)
  have hN : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b N (fun y => -(GU y-GV y)) := by
    simpa only [N] using (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient (h := ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.sub_value_gradient (hU := hU) hD hb hV))))
  simpa only [N] using
    ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_primitive_time_pairing_tendsto (hE := hN) hb 0 k hk η hη hcη hs hst)).2.2

/-- Reaction and capped-test pairings pass to the limit whenever both factors
converge strongly in their Holder classes. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_integral_reaction_pairing
    {α : Type*} [MeasurableSpace α] {μ : Measure α} (p : PParabolic.Exponent)
    {R f : α → ℝ} {Rj fj : ℕ → α → ℝ}
    (hR : MemLp R p.dual.q μ) (hf : MemLp f p.q μ)
    (hRj : ∀ j, MemLp (Rj j) p.dual.q μ)
    (hfj : ∀ j, MemLp (fj j) p.q μ)
    (hRt : Tendsto (fun j => eLpNorm (fun x => Rj j x-R x) p.dual.q μ)
      atTop (𝓝 0))
    (hft : Tendsto (fun j => eLpNorm (fun x => fj j x-f x) p.q μ)
      atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, Rj j x*fj j x ∂μ) atTop
      (𝓝 (∫ x, R x*f x ∂μ)) := by
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_integral_mul_of_strong_pair p hR hf hRj hfj hRt hft

end Wiener.LocalEnergy.Weak
end
