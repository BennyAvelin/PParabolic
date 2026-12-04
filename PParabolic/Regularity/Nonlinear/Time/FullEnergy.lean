/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Nonlinear.Time.FixedWeight
public import PParabolic.FunctionSpaces.Sobolev.Nonlinear.Bochner
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Nonlinear
end Wiener.LocalEnergy.Nonlinear
namespace Wiener.LocalEnergy.Nonlinear.Time
end Wiener.LocalEnergy.Nonlinear.Time


/-! Original full-energy nonlinear primitive chains. Nonlinear tests and their
Bochner membership are constructed internally from the original full profile. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal
namespace Wiener.LocalEnergy.Nonlinear.Time
open Wiener.Evolution
variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

/-- The actual nonlinear chain from the original full Sobolev/H/V-star data.
The test, its Bochner membership and its physical gradient are all produced.
Neither the primitive nor its derivative is normalized at zero. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.fullEnergy_primitive_time_identity
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {U : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (he : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp U z d)
    (J G : ℝ → ℝ) (hJ : ∀ s, HasDerivAt J (G s) s)
    (hG : ContDiff ℝ 1 G) (hm : Monotone G)
    {A : ℝ} (hA : ∀ s, |deriv G s| ≤ A)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ D) (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1) :
    let w := fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test hn hb q hq hcq hsq G hG hA (z t)
    MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ t, (w t).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        (q x * deriv G ((z t).val.fst x)) • (z t).val.snd x +
          G ((z t).val.fst x) • PParabolic.FunctionSpaces.smoothSpatialGradient q x) ∧
      Integrable (fun t => d t (w t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q J (U t) - PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q J (U s) =
          ∫ τ, d τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hw := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.fullEnergy_test hb hp he q hq hcq hsq G hG hA
  have hc := PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy_time_identity hp hbt U hJ
    (PParabolic.FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hG hA) hm q hq.continuous.measurable
    hq0 hq1 he.2.1 hw.1 he.2.2.2 hw.2.1
  exact ⟨hw.1, hw.2.2, hc⟩

/-- C2 convex primitives with globally bounded actual second derivative
satisfy the original-data localized chain, including arbitrary affine offsets. -/
private theorem fullEnergy_convex_C2_time_identity
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {U : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (he : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp U z d)
    (J : ℝ → ℝ) (hJ : ContDiff ℝ 2 J) (hc : ConvexOn ℝ univ J)
    {A : ℝ} (hA : ∀ s, |deriv (deriv J) s| ≤ A)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ D) (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1) :
    let hG : ContDiff ℝ 1 (deriv J) := hJ.deriv'
    let w := fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test hn hb q hq hcq hsq (deriv J) hG hA (z t)
    MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ t, (w t).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
        (q x * deriv (deriv J) ((z t).val.fst x)) • (z t).val.snd x +
          deriv J ((z t).val.fst x) • PParabolic.FunctionSpaces.smoothSpatialGradient q x) ∧
      Integrable (fun t => d t (w t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q J (U t) - PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q J (U s) =
          ∫ τ, d τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have hdJ : Differentiable ℝ J := hJ.differentiable (by norm_num)
  exact PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.fullEnergy_primitive_time_identity hp hbt he J (deriv J)
    (fun s => (hdJ s).hasDerivAt) (hJ.deriv')
    (fun x y hxy => hc.monotoneOn_deriv (fun s _ => hdJ s)
      (mem_univ x) (mem_univ y) hxy) hA q hq hcq hsq hq0 hq1

end Wiener.LocalEnergy.Nonlinear.Time
end
