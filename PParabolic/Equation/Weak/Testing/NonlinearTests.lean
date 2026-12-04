/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Testing.Range
public import PParabolic.Equation.Weak.Testing.NonnegativeDensity
public import PParabolic.FunctionSpaces.Sobolev.Nonlinear.Family
import PParabolic.Equation.Weak.Trace.Profile

/-! Nonnegative nonlinear tests constructed from forward averages of bounded
raw energy data and a smooth compactly supported cutoff family. The construction
provides the state range, Sobolev and Bochner membership, spatial gradients,
and nonnegative smooth approximation. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff BoundedContinuousFunction
namespace Wiener.LocalEnergy.Weak.Testing
open Evolution

/-- Construct nonlinear tests from the literal raw energy data, including
nonnegative supported-smooth approximation in the actual original V norm.
The extension need be nonnegative only on the preserved original state range.
No nonlinear test or test identity is supplied as a premise. -/
private theorem exists_steklov_nonlinear_tests
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {ho : IsOpen D}
    (hb : Bornology.IsBounded D) {a b d e m M h : ℝ}
    {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b V G)
    (hrange : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, m ≤ V y ∧ V y ≤ M)
    (hh : 0 < h) (had : a ≤ d) (hehb : e+h ≤ b)
    (q : PParabolic.FunctionSpaces.Evolution.ClosedTime d e → PParabolic.Space n →ᵇ ℝ)
    (dq : PParabolic.FunctionSpaces.Evolution.ClosedTime d e → PParabolic.Space n →ᵇ PParabolic.HilbertVec n)
    (hq : ∀ t, ContDiff ℝ 1 (q t : PParabolic.Space n → ℝ))
    (hcq : ∀ t, HasCompactSupport (q t : PParabolic.Space n → ℝ))
    (hsq : ∀ t, tsupport (q t : PParabolic.Space n → ℝ) ⊆ D)
    (hdq : ∀ t x, dq t x = PParabolic.FunctionSpaces.smoothSpatialGradient (q t) x)
    (hqc : Continuous q) (hdqc : Continuous dq) (hq0 : ∀ t x, 0 ≤ q t x)
    (N : ℝ → ℝ) (hN : ContDiff ℝ 1 N) {A : ℝ}
    (hA : ∀ s, |deriv N s| ≤ A) (hN0 : ∀ s ∈ Icc m M, 0 ≤ N s) :
    ∃ z : ℝ → PParabolic.Sobolev p ho, MemLp z p.q volume ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => V (x,t)) ∧
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => G (x,t))) ∧
      (let w : PParabolic.FunctionSpaces.Evolution.Time d e → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun t =>
        PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test hn hb (q (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (hq _) (hcq _) (hsq _)
          N hN hA (PParabolic.Analysis.Internal.movingTimeAverage h z t.val)
       MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure d e) ∧
       ∀ t : PParabolic.FunctionSpaces.Evolution.Time d e,
         ((w t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
           (fun x => q (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x * N ((PParabolic.Analysis.Internal.movingTimeAverage h z t.val).val.fst x)) ∧
         ((w t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
           (fun x => (q (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x *
             deriv N ((PParabolic.Analysis.Internal.movingTimeAverage h z t.val).val.fst x)) •
               (PParabolic.Analysis.Internal.movingTimeAverage h z t.val).val.snd x +
             N ((PParabolic.Analysis.Internal.movingTimeAverage h z t.val).val.fst x) • dq (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x) ∧
         (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (w t).scalarLp x) ∧
         ∃ (ψ : ℕ → PParabolic.Space n → ℝ) (hψ : ∀ k, ContDiff ℝ ∞ (ψ k))
           (hcψ : ∀ k, HasCompactSupport (ψ k))
           (hsψ : ∀ k, tsupport (ψ k) ⊆ D),
           (∀ k x, 0 ≤ ψ k x) ∧
           Tendsto (fun k => PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
             (ψ k) (hψ k) (hcψ k) (hsψ k)) atTop (𝓝 (w t))) := by
  obtain ⟨z, hz, hzs, hzrange⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.exists_energy_steklov_range ho hb hE hrange
  let zbar : PParabolic.FunctionSpaces.Evolution.Time d e → PParabolic.Sobolev p ho := fun t => PParabolic.Analysis.Internal.movingTimeAverage h z t.val
  have hzbar : MemLp zbar p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure d e) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_time ((PParabolic.Analysis.Internal.memLp_movingTimeAverage p hz hh).restrict (Ioo d e))
  let w : PParabolic.FunctionSpaces.Evolution.Time d e → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun t =>
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test hn hb (q (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (hq _) (hcq _) (hsq _) N hN hA (zbar t)
  have hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure d e) :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_test_family hn hb q dq hq hcq hsq hdq hqc hdqc N hN hA
      (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed d e).aestronglyMeasurable hzbar
  refine ⟨z, hz, hzs, hw, ?_⟩
  intro t
  have hval := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test_value_ae hn hb (q (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (hq _) (hcq _) (hsq _) N hN hA (zbar t)
  have hgrad : ((w t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => (q (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x * deriv N ((zbar t).val.fst x)) •
          (zbar t).val.snd x + N ((zbar t).val.fst x) • dq (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x) := by
    simpa only [hdq] using PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test_gradient_ae hn hb (q (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
      (hq _) (hcq _) (hsq _) N hN hA (zbar t)
  have hstate := hzrange h t.val hh (had.trans_lt t.property.1)
    ((add_lt_add_of_lt_of_le t.property.2 (le_refl h)).trans_le hehb)
  have hw0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (w t).scalarLp x := by
    filter_upwards [hval, hstate] with x hvx hx
    rw [hvx]
    exact mul_nonneg (hq0 _ x) (hN0 _ hx)
  exact ⟨hval, hgrad, hw0, PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.exists_nonneg_supportedSmooth_tendsto (w t) hw0⟩

end Wiener.LocalEnergy.Weak.Testing
