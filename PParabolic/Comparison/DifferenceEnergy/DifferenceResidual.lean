/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.Pairings
public import PParabolic.Comparison.DifferenceEnergy.RawFubini
public import PParabolic.Comparison.DifferenceEnergy.Coefficients
public import PParabolic.Comparison.DifferenceEnergy.SourceCoefficients
public import PParabolic.Comparison.DifferenceEnergy.CoefficientProfiles
public import PParabolic.Comparison.DifferenceEnergy.PowerCalculus
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener.Necessity
section
variable {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (hD : IsOpen D)
local instance _root_.PParabolic.Comparison.Internal.instDifferenceResiduale87834ad : NormedAddCommGroup (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) :=
  PParabolic.Comparison.Internal.timeDensityGraphNormedAddCommGroup p hD
local instance _root_.PParabolic.Comparison.Internal.instDifferenceResidual1dfba5bf : NormedSpace ℝ (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) :=
  PParabolic.Comparison.Internal.timeDensityGraphNormedSpace p hD

/-- Original raw source data internally produce both actual coefficient profiles and the sign on every genuine positive graph profile. -/
theorem _root_.PParabolic.Comparison.Internal.Necessity.difference_averaged_graph_residual_nonpos (hp : 2 < p.val) (b T : ℝ)
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu)
    (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
    (hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
      MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
      MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
      (∫ x in D, |u (x,t)|^2)+(∫ x in D, |v (x,t)|^2) ≤ C)
    (hres : ∀ phi : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∀ y, 0 ≤ phi.val y) →
      (∫ y, -(v y-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi.val y+
        inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0)
    (h : ℝ) (hh : 0 < h) (hsmall : h < T-b) :
    ∃ Q : Lp (Lp ℝ 2 (volume.restrict D)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h)),
    ∃ F : Lp (Lp (PParabolic.HilbertVec n) p.dual.q (volume.restrict D)) p.dual.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h)),
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h),
        (Q t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
          (fun x => PParabolic.Comparison.Internal.Necessity.differenceResidualValue b T h u v (x,t.val))) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h),
        (F t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D]
          (fun x => PParabolic.Comparison.Internal.Necessity.differenceResidualFlux p b T h Gu Gv (x,t.val))) ∧
      ∀ (Z : PParabolic.FunctionSpaces.Evolution.Time b (T-h) → PParabolic.Comparison.Internal.zeroTraceL2Graph p hD)
        (hZ : MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h))),
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h),
          ∀ᵐ x ∂volume.restrict D, 0 ≤ (Z t).val.2 x) →
        PParabolic.Comparison.Internal.actualMixedGraphResidual p hD b (T-h) Q F (hZ.toLp Z) ≤ 0 := by
  have hsource := @PParabolic.Comparison.Internal.Necessity.difference_averaged_coefficient_classes n p hp D b T u v Gu Gv hu hv hL2 hres h hh
  refine Exists.elim hsource (fun Q hsourceF => ?_)
  refine Exists.elim hsourceF (fun F hfields => ?_)
  have hQs := hfields.1
  have hFs := hfields.2.1
  have hQ := hfields.2.2.1
  have hF := hfields.2.2.2.1
  have hsmooth := hfields.2.2.2.2
  refine ⟨Q,F,hQs,hFs,?_⟩
  intro Z hZ hZ0
  let R := PParabolic.Comparison.Internal.actualMixedGraphResidual p hD b (T-h) Q F
  have htest (U : Lp (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h)))
      (hU : PParabolic.Comparison.Internal.HasPositiveSmoothGraphRepresentative p hD b (T-h) U) : R U ≤ 0 := by
    obtain ⟨Phi,hPhi,hcPhi,hsPhi,hPhi0,hUsections⟩ := hU
    have he := PParabolic.Comparison.Internal.actualMixedGraphResidual_eq_raw_pairings p hD b (T-h) Q F U
      (PParabolic.Comparison.Internal.Necessity.differenceResidualValue b T h u v) (PParabolic.Comparison.Internal.Necessity.differenceResidualFlux p b T h Gu Gv)
      Phi hQs hFs hUsections
    have he2 := PParabolic.Comparison.Internal.integral_raw_mixed_pairing p D b (T-h)
      (PParabolic.Comparison.Internal.Necessity.differenceResidualValue b T h u v) (PParabolic.Comparison.Internal.Necessity.differenceResidualFlux p b T h Gu Gv)
      Phi hQ hF hPhi hcPhi hsPhi
    exact (he.trans he2).le.trans (hsmooth ⟨Phi,hPhi,hcPhi,hsPhi⟩ hPhi0)
  have hbc : b < T-h := by linarith
  have hseq : ∃ U : ℕ → Lp (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b (T-h)),
      (∀ k, PParabolic.Comparison.Internal.HasPositiveSmoothGraphRepresentative p hD b (T-h) (U k)) ∧
      Tendsto U atTop (𝓝 (hZ.toLp Z)) :=
    @PParabolic.Comparison.Internal.exists_positive_joint_graph_density n p D hD b (T-h) hbc Z hZ hZ0
  obtain ⟨U,hU,hlim⟩ := hseq
  exact isClosed_Iic.mem_of_tendsto ((R.continuous.tendsto (hZ.toLp Z)).comp hlim)
    (Eventually.of_forall (fun k => htest (U k) (hU k)))
end
end Wiener.Necessity
