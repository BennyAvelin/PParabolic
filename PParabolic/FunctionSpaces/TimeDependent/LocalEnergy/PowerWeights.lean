/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.LocalEnergy.WeightedBoundary
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy


/-! The actual real power temporal cutoff and its upper-time boundary term. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
namespace Wiener.LocalEnergy
open Wiener.Evolution
variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

/-- Real-power temporal integration by parts at all closed endpoints. -/
private theorem weightedEnergy_time_power_boundary
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) (q : PParabolic.Space n → ℝ) (hq : Measurable q)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1)
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    {G : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hG : MemLp G p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp U d)
    (hshared : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (G τ) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => q x * PParabolic.FunctionSpaces.Evolution.HPath.interior U τ x)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val ≤ t.val) :
    (∫ τ, d τ (G τ) * θ τ.val ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) =
      θ t.val ^ p.val * PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy q (U t) -
        θ s.val ^ p.val * PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy q (U s) -
        ∫ τ, (p.val * θ τ.val ^ (p.val-1) * deriv θ τ.val) *
          PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy q (PParabolic.FunctionSpaces.Evolution.HPath.interior U τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  simpa only [PParabolic.FunctionSpaces.Internal.LocalEnergy.deriv_time_power p hθ] using
    PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy_integral_mul_boundary hp hbt U q hq hq0 hq1 hd hG hweak hshared
      (PParabolic.FunctionSpaces.Internal.LocalEnergy.contDiff_time_power p hθ) s t hst

/-- The compact temporal cutoff vanishes at the original lower endpoint;
the upper-time energy remains present even when the upper time is interior. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy_time_power_upper
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) (q : PParabolic.Space n → ℝ) (hq : Measurable q)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1)
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    {G : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hG : MemLp G p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp U d)
    (hshared : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (G τ) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => q x * PParabolic.FunctionSpaces.Evolution.HPath.interior U τ x)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hsθ : tsupport θ ⊆ Ioo b T) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    (∫ τ, d τ (G τ) * θ τ.val ^ p.val
      ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t) =
      θ t.val ^ p.val * PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy q (U t) -
        ∫ τ, (p.val * θ τ.val ^ (p.val-1) * deriv θ τ.val) *
          PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy q (PParabolic.FunctionSpaces.Evolution.HPath.interior U τ)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t := by
  have hθb : θ b = 0 := Function.notMem_support.mp fun hx =>
    (lt_irrefl b) (hsθ (subset_closure hx)).1
  have he := Wiener.LocalEnergy.weightedEnergy_time_power_boundary hp hbt U q hq hq0 hq1 hd hG hweak
    hshared hθ (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t t.property.1
  simpa only [PParabolic.FunctionSpaces.Evolution.initialTime, hθb, Real.zero_rpow (ne_of_gt p.pos), zero_mul, sub_zero]
    using he

/-- Integrability of the literal real-power temporal terms over the full
original interval, hence on every measurable closed-time slice. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy_time_power_integrable
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) (q : PParabolic.Space n → ℝ) (hq : Measurable q)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1)
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    {G : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hG : MemLp G p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) :
    Integrable (fun τ => d τ (G τ) * θ τ.val ^ p.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      Integrable (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => (p.val * θ τ.val ^ (p.val-1) * deriv θ τ.val) *
        PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy q (PParabolic.FunctionSpaces.Evolution.HPath.interior U τ)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  simpa only [PParabolic.FunctionSpaces.Internal.LocalEnergy.deriv_time_power p hθ] using
    PParabolic.FunctionSpaces.Internal.LocalEnergy.weightedEnergy_boundary_integrable U q hq hq0 hq1 hd hG (PParabolic.FunctionSpaces.Internal.LocalEnergy.contDiff_time_power p hθ)

end Wiener.LocalEnergy
end
