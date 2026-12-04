/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.PowerProfile
public import PParabolic.Comparison.DifferenceEnergy.TimeMargin
public import PParabolic.Comparison.DifferenceEnergy.TestedPairings
public import PParabolic.Comparison.DifferenceEnergy.DifferenceResidual
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- The original moving nonlinear value test, without a normalization of eta. -/
@[expose] def _root_.PParabolic.Comparison.Internal.Necessity.movingPowerTestValue {n : ℕ} (b T h ell : ℝ) (eta : ℝ → ℝ)
    (w : PParabolic.Space n × ℝ → ℝ) (y : PParabolic.Space n × ℝ) : ℝ :=
  ell*eta y.2*(PParabolic.Comparison.Internal.zeroExtendedAverageValue b T h w y)^(ell-1)

/-- The actual physical gradient of the moving nonlinear test. -/
@[expose] def _root_.PParabolic.Comparison.Internal.Necessity.movingPowerTestGradient {n : ℕ} (b T h ell : ℝ) (eta : ℝ → ℝ)
    (w : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (y : PParabolic.Space n × ℝ) : PParabolic.HilbertVec n :=
  (ell*(ell-1)*eta y.2*(PParabolic.Comparison.Internal.zeroExtendedAverageValue b T h w y)^(ell-2)) •
    PParabolic.Comparison.Internal.zeroExtendedAverageGradient b T h g y

/-- Original source data produce and consume the SAME genuine nonlinear moving graph test, including its two integrable physical pairings. -/
theorem _root_.PParabolic.Comparison.Internal.Necessity.difference_moving_nonlinear_test {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (b T : ℝ) (hbt : b < T)
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu)
    (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
    (hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
      MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
      MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
      (∫ x in D, |u (x,t)|^2)+(∫ x in D, |v (x,t)|^2) ≤ C)
    (hbounded : ∃ M : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
      0 ≤ v y-u y ∧ v y-u y ≤ M)
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => v (x,t)-u (x,t)) =ᵐ[volume.restrict D] w.toW1pFunction.toFun ∧
      (fun x i => (Gv (x,t)-Gu (x,t)) i) =ᵐ[volume.restrict D] w.toW1pFunction.grad)
    (hres : ∀ phi : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∀ y, 0 ≤ phi.val y) →
      (∫ y, -(v y-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val y+
        inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0)
    (ell : ℝ) (hell : 2 ≤ ell) (eta : ℝ → ℝ)
    (heta : ContDiff ℝ (⊤ : ℕ∞) eta) (hc : HasCompactSupport eta)
    (hs : tsupport eta ⊆ Ioo b T) (heta0 : ∀ t, 0 ≤ eta t) :
    ∃ delta B : ℝ, 0 < delta ∧ 0 ≤ B ∧ (∀ t, |eta t| ≤ B) ∧
    ∀ h : ℝ, 0 < h → h < delta → tsupport eta ⊆ Ioo b (T-h) ∧
      ∃ Z : PParabolic.FunctionSpaces.Evolution.Time b (T-h) → PParabolic.Comparison.Internal.zeroTraceL2Graph p hD,
        MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h)) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h),
          ((Z t).val.2 : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
            (fun x => PParabolic.Comparison.Internal.Necessity.movingPowerTestValue b T h ell eta (fun y => v y-u y) (x,t.val)) ∧
          ((Z t).val.1.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D]
            (fun x => PParabolic.Comparison.Internal.Necessity.movingPowerTestGradient b T h ell eta (fun y => v y-u y)
              (fun y => Gv y-Gu y) (x,t.val))) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h), ∀ᵐ x ∂volume.restrict D, 0 ≤ (Z t).val.2 x) ∧
        Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b (T-h) => ∫ x in D,
          PParabolic.Comparison.Internal.Necessity.differenceResidualValue b T h u v (x,t.val)*
            PParabolic.Comparison.Internal.Necessity.movingPowerTestValue b T h ell eta (fun y => v y-u y) (x,t.val))
            (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h)) ∧
        Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b (T-h) => ∫ x in D,
          inner ℝ (PParabolic.Comparison.Internal.Necessity.differenceResidualFlux p b T h Gu Gv (x,t.val))
            (PParabolic.Comparison.Internal.Necessity.movingPowerTestGradient b T h ell eta (fun y => v y-u y)
              (fun y => Gv y-Gu y) (x,t.val))) (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h)) ∧
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time b (T-h),
          (∫ x in D, PParabolic.Comparison.Internal.Necessity.differenceResidualValue b T h u v (x,t.val)*
            PParabolic.Comparison.Internal.Necessity.movingPowerTestValue b T h ell eta (fun y => v y-u y) (x,t.val))+
          (∫ x in D, inner ℝ (PParabolic.Comparison.Internal.Necessity.differenceResidualFlux p b T h Gu Gv (x,t.val))
            (PParabolic.Comparison.Internal.Necessity.movingPowerTestGradient b T h ell eta (fun y => v y-u y)
              (fun y => Gv y-Gu y) (x,t.val))) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h)) ≤ 0 := by
  obtain ⟨margin,B,hm,hB,hBe,hmargin⟩ := PParabolic.Comparison.Internal.compact_time_test_margin hbt heta.continuous hc hs
  refine ⟨min margin ((T-b)/2),B,lt_min hm (by linarith),hB,hBe,?_⟩
  intro h hh hhd
  have hhm : h < margin := hhd.trans_le (min_le_left _ _)
  have hhT : h < T-b := by have hi := hhd.trans_le (min_le_right _ _);linarith
  refine ⟨hmargin h hh hhm,?_⟩
  obtain ⟨M,hM⟩ := hbounded
  have hpower := PParabolic.Comparison.Internal.exists_moving_power_graph_profile p D hD b T
    (fun y => v y-u y) (fun y => Gv y-Gu y)
    (hv.value_memLp.sub hu.value_memLp) (hv.gradient_memLp.sub hu.gradient_memLp)
    htrace (PParabolic.Comparison.Internal.difference_uniform_slice_square_bound D b T u v hL2) M hM ell hell eta heta.continuous hc heta0 h hh
  refine Exists.elim hpower (fun Z hZfields => ?_)
  have hZ := hZfields.1
  have hZsec := hZfields.2.1
  have hZpos := hZfields.2.2
  have hcoeff := PParabolic.Comparison.Internal.Necessity.difference_averaged_graph_residual_nonpos (p := p) (D := D) (hD := hD)
    hp b T u v Gu Gv hu hv hL2 hres h hh hhT
  refine Exists.elim hcoeff (fun Q hFexists => ?_)
  refine Exists.elim hFexists (fun F hfields => ?_)
  have hU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h),
      (((hZ.toLp Z) t).val.2 : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
        (fun x => PParabolic.Comparison.Internal.Necessity.movingPowerTestValue b T h ell eta (fun y => v y-u y) (x,t.val)) ∧
      (((hZ.toLp Z) t).val.1.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D]
        (fun x => PParabolic.Comparison.Internal.Necessity.movingPowerTestGradient b T h ell eta (fun y => v y-u y)
          (fun y => Gv y-Gu y) (x,t.val)) := by
    filter_upwards [hZ.coeFn_toLp,hZsec] with t ht hst
    rw [ht]
    exact hst
  have hpair := PParabolic.Comparison.Internal.actual_residual_eq_weak_sections p hD b (T-h) Q F (hZ.toLp Z)
    (PParabolic.Comparison.Internal.Necessity.differenceResidualValue b T h u v) (PParabolic.Comparison.Internal.Necessity.movingPowerTestValue b T h ell eta (fun y => v y-u y))
    (PParabolic.Comparison.Internal.Necessity.differenceResidualFlux p b T h Gu Gv)
    (PParabolic.Comparison.Internal.Necessity.movingPowerTestGradient b T h ell eta (fun y => v y-u y) (fun y => Gv y-Gu y))
    hfields.1 hfields.2.1 hU
  have hsign := hfields.2.2 Z hZ hZpos
  exact ⟨Z,hZ,hZsec,hZpos,hpair.1,hpair.2.1,hpair.2.2.symm.le.trans hsign⟩
end Wiener.Necessity
