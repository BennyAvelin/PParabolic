/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.Pairings
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener

/-- Both genuine dual coefficient pairings are integrable before any representative identification. -/
private theorem mixed_pairings_integrable {E Q F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (p : PParabolic.Exponent) (b T : ℝ)
    (BQ : Q →L[ℝ] E →L[ℝ] ℝ) (BF : F →L[ℝ] E →L[ℝ] ℝ)
    (q : Lp Q p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (f : Lp F p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (u : Lp E p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    Integrable (fun t => BQ (q t) (u t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    Integrable (fun t => BF (f t) (u t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  exact ⟨memLp_one_iff_integrable.mp (BQ.memLp_of_bilin 1 (Lp.memLp q) (Lp.memLp u)),
    memLp_one_iff_integrable.mp (BF.memLp_of_bilin 1 (Lp.memLp f) (Lp.memLp u))⟩

attribute [local instance] PParabolic.Comparison.Internal.timeDensityGraphNormedAddCommGroup PParabolic.Comparison.Internal.timeDensityGraphNormedSpace
/-- Actual weak-gradient sections suffice for nonlinear testing; no pointwise classical spatial derivative is assumed. -/
theorem _root_.PParabolic.Comparison.Internal.actual_residual_eq_weak_sections {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (b T : ℝ)
    (Q : Lp (Lp ℝ 2 (volume.restrict D)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (F : Lp (Lp (PParabolic.HilbertVec n) p.dual.q (volume.restrict D)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (U : Lp (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (q a : PParabolic.Space n × ℝ → ℝ) (f g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hQ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (Q t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] (fun x => q (x,t.val)))
    (hF : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (F t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D] (fun x => f (x,t.val)))
    (hU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((U t).val.2 : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] (fun x => a (x,t.val)) ∧
      ((U t).val.1.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D] (fun x => g (x,t.val))) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x in D, q (x,t.val)*a (x,t.val)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x in D, inner ℝ (f (x,t.val)) (g (x,t.val))) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    PParabolic.Comparison.Internal.actualMixedGraphResidual p hD b T Q F U =
      ∫ t, (∫ x in D, q (x,t.val)*a (x,t.val))+
        (∫ x in D, inner ℝ (f (x,t.val)) (g (x,t.val))) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  have he : PParabolic.Comparison.Internal.actualMixedGraphResidual p hD b T Q F U =
      ∫ t, PParabolic.Comparison.Internal.mixedGraphValuePairing p hD (Q t) (U t)+PParabolic.Comparison.Internal.mixedGraphFluxPairing p hD (F t) (U t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T :=
    @PParabolic.Comparison.Internal.mixedProfileResidual_eq_integral_classes (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD)
      (Lp ℝ 2 (volume.restrict D)) (Lp (PParabolic.HilbertVec n) p.dual.q (volume.restrict D))
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      p b T (PParabolic.Comparison.Internal.mixedGraphValuePairing p hD) (PParabolic.Comparison.Internal.mixedGraphFluxPairing p hD) Q F U
  have hi := @Wiener.mixed_pairings_integrable (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD)
    (Lp ℝ 2 (volume.restrict D)) (Lp (PParabolic.HilbertVec n) p.dual.q (volume.restrict D))
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    p b T (PParabolic.Comparison.Internal.mixedGraphValuePairing p hD) (PParabolic.Comparison.Internal.mixedGraphFluxPairing p hD) Q F U
  have hv : (fun t => PParabolic.Comparison.Internal.mixedGraphValuePairing p hD (Q t) (U t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      (fun t => ∫ x in D, q (x,t.val)*a (x,t.val)) := by
    filter_upwards [hQ,hU] with t hqt hut
    exact (PParabolic.Comparison.Internal.mixedGraphPairings_apply p hD (Q t) (F t) (U t)).1.trans
      (integral_congr_ae (hqt.mul hut.1))
  have hg : (fun t => PParabolic.Comparison.Internal.mixedGraphFluxPairing p hD (F t) (U t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      (fun t => ∫ x in D, inner ℝ (f (x,t.val)) (g (x,t.val))) := by
    filter_upwards [hF,hU] with t hft hut
    refine (PParabolic.Comparison.Internal.mixedGraphPairings_apply p hD (Q t) (F t) (U t)).2.trans (integral_congr_ae ?_)
    filter_upwards [hft,hut.2] with x hx hy
    exact congrArg₂ (inner ℝ) hx hy
  exact ⟨hi.1.congr hv,hi.2.congr hg,he.trans (integral_congr_ae (hv.add hg))⟩
end Wiener
