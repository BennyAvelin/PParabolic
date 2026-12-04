/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.ActualResidual
public import PParabolic.Comparison.DifferenceEnergy.PairingCore
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener
attribute [local instance] PParabolic.Comparison.Internal.timeDensityGraphNormedAddCommGroup PParabolic.Comparison.Internal.timeDensityGraphNormedSpace

theorem _root_.PParabolic.Comparison.Internal.actualMixedGraphResidual_eq_raw_pairings {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (b T : ℝ)
    (Q : Lp (Lp ℝ 2 (volume.restrict D)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (F : Lp (Lp (PParabolic.HilbertVec n) p.dual.q (volume.restrict D)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (U : Lp (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (q : PParabolic.Space n × ℝ → ℝ) (f : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (Phi : PParabolic.Space n × ℝ → ℝ)
    (hQ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (Q t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] (fun x => q (x,t.val)))
    (hF : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (F t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D] (fun x => f (x,t.val)))
    (hU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((U t).val.2 : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] (fun x => Phi (x,t.val)) ∧
      ((U t).val.1.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D]
        (fun x => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Phi (x,t.val))) :
    PParabolic.Comparison.Internal.actualMixedGraphResidual p hD b T Q F U =
      ∫ t, (∫ x in D, q (x,t.val)*Phi (x,t.val))+
        (∫ x in D, inner ℝ (f (x,t.val))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Phi (x,t.val))) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  have he : PParabolic.Comparison.Internal.actualMixedGraphResidual p hD b T Q F U =
      ∫ t, PParabolic.Comparison.Internal.mixedGraphValuePairing p hD (Q t) (U t)+
        PParabolic.Comparison.Internal.mixedGraphFluxPairing p hD (F t) (U t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T :=
    @PParabolic.Comparison.Internal.mixedProfileResidual_eq_integral_classes (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD)
      (Lp ℝ 2 (volume.restrict D)) (Lp (PParabolic.HilbertVec n) p.dual.q (volume.restrict D))
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      p b T (PParabolic.Comparison.Internal.mixedGraphValuePairing p hD) (PParabolic.Comparison.Internal.mixedGraphFluxPairing p hD) Q F U
  refine he.trans (integral_congr_ae ?_)
  filter_upwards [hQ,hF,hU] with t hQt hFt hUt
  apply congrArg₂ (fun a b : ℝ => a+b)
  · exact (PParabolic.Comparison.Internal.mixedGraphPairings_apply p hD (Q t) (F t) (U t)).1.trans
      (integral_congr_ae (hQt.mul hUt.1))
  · refine (PParabolic.Comparison.Internal.mixedGraphPairings_apply p hD (Q t) (F t) (U t)).2.trans
      (integral_congr_ae ?_)
    filter_upwards [hFt,hUt.2] with x hfx hux
    exact congrArg₂ (inner ℝ) hfx hux
end Wiener
