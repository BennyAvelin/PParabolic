/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.GelfandTriple.SpatialDualOperators
public import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
public import PParabolic.Equation.Operator.FluxLpContinuity
public import PParabolic.Equation.Evolution.Equation
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Space-time densities define Bochner time-dual fields. All tests share one
full-measure time set. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace Wiener.Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

/-- The literal source-minus-flux combination of two bounded density operators. -/
def _root_.PParabolic.Equation.Internal.Evolution.dualDensityDifference
    (AF : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →L[ℝ]
      Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (AR : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →L[ℝ]
      Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ×
      Lp ℝ p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) →L[ℝ]
        Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
  AR.comp (ContinuousLinearMap.snd ℝ _ _) - AF.comp (ContinuousLinearMap.fst ℝ _ _)

@[simp] theorem _root_.PParabolic.Equation.Internal.Evolution.dualDensityDifference_apply
    (AF : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →L[ℝ]
      Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (AR : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →L[ℝ]
      Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (F R) :
    PParabolic.Equation.Internal.Evolution.dualDensityDifference AF AR (F, R) = AR R - AF F := rfl

/-- One pair of genuine CLMs, fixed before all source fields. Their physical
sections are integrable, and their difference satisfies every original V test
on one common full-measure set of times. -/
theorem _root_.PParabolic.Equation.Internal.Evolution.exists_spaceTimeDensityToDual :
    ∃ (AF : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →L[ℝ]
        Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
      (AR : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →L[ℝ]
        Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
      ‖AF‖ ≤ 1 ∧ ‖AR‖ ≤ PParabolic.FunctionSpaces.DirichletSpace.reactionDualConstant hn p ho hb ∧
      ∀ F R,
        ‖PParabolic.Equation.Internal.Evolution.dualDensityDifference AF AR (F, R)‖ ≤
          PParabolic.FunctionSpaces.DirichletSpace.reactionDualConstant hn p ho hb * ‖R‖ + ‖F‖ ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
          Integrable (fun x => inner ℝ (F (x, t)) (v.gradientLp x)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
          Integrable (fun x => R (x, t) * v.scalarLp x) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
          AF F t v = ∫ x, inner ℝ (F (x, t)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∧
          AR R t v = ∫ x, R (x, t) * v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D ∧
          PParabolic.Equation.Internal.Evolution.dualDensityDifference AF AR (F, R) t v +
            (∫ x, inner ℝ (F (x, t)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
              ∫ x, R (x, t) * v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D ∧
          ∀ hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
            Integrable (fun x => R (x, t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
            AR R t v = ∫ x, R (x, t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∧
            PParabolic.Equation.Internal.Evolution.dualDensityDifference AF AR (F, R) t v +
              (∫ x, inner ℝ (F (x, t)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
                ∫ x, R (x, t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  obtain ⟨eF, heF, _⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp
    hb b T (E := PParabolic.HilbertVec n) p.dual
  obtain ⟨eR, heR, _⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp hb b T (E := ℝ) p.dual
  let LF := PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual (hn := hn) (p := p) (ho := ho) (hb := hb)
  let LR := PParabolic.FunctionSpaces.DirichletSpace.reactionDensityToDual (hn := hn) (p := p) (ho := ho) (hb := hb)
  let AF := (LF.compLpL p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).comp eF.toLinearIsometry.toContinuousLinearMap
  let AR := (LR.compLpL p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).comp eR.toLinearIsometry.toContinuousLinearMap
  have hAF : ‖AF‖ ≤ 1 := by
    calc
      _ ≤ ‖LF.compLpL p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)‖ *
          ‖eF.toLinearIsometry.toContinuousLinearMap‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul
        (LF.norm_compLpL_le.trans PParabolic.FunctionSpaces.DirichletSpace.norm_fluxDensityToDual_le)
        eF.toLinearIsometry.norm_toContinuousLinearMap_le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hAR : ‖AR‖ ≤ PParabolic.FunctionSpaces.DirichletSpace.reactionDualConstant hn p ho hb := by
    calc
      _ ≤ ‖LR.compLpL p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)‖ *
          ‖eR.toLinearIsometry.toContinuousLinearMap‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ PParabolic.FunctionSpaces.DirichletSpace.reactionDualConstant hn p ho hb * 1 := mul_le_mul
        (LR.norm_compLpL_le.trans PParabolic.FunctionSpaces.DirichletSpace.norm_reactionDensityToDual_le)
        eR.toLinearIsometry.norm_toContinuousLinearMap_le (norm_nonneg _)
        PParabolic.FunctionSpaces.DirichletSpace.reactionDualConstant_nonneg
      _ = _ := mul_one _
  refine ⟨AF, AR, hAF, hAR, fun F R => ⟨?_, ?_⟩⟩
  · calc
      _ ≤ ‖AR R‖ + ‖AF F‖ := norm_sub_le _ _
      _ ≤ PParabolic.FunctionSpaces.DirichletSpace.reactionDualConstant hn p ho hb * ‖R‖ + 1 * ‖F‖ :=
        add_le_add (AR.le_of_opNorm_le hAR R) (AF.le_of_opNorm_le hAF F)
      _ = _ := by rw [one_mul]
  · filter_upwards [heF F, heR R, LF.coeFn_compLpL (eF F),
      LR.coeFn_compLpL (eR R), Lp.coeFn_sub (AR R) (AF F)]
      with t htF htR htAF htAR htd
    change AF F t = LF (eF F t) at htAF
    change AR R t = LR (eR R t) at htAR
    intro v
    have hflux : (fun x => inner ℝ (eF F t x) (v.gradientLp x)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => inner ℝ (F (x, t)) (v.gradientLp x)) := by
      filter_upwards [htF] with x hx
      rw [hx]
    have hreact : (fun x => eR R t x * v.scalarLp x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => R (x, t) * v.scalarLp x) := by
      filter_upwards [htR] with x hx
      rw [hx]
    have hF : AF F t v = ∫ x, inner ℝ (F (x, t)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      rw [htAF, PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual_apply]
      exact integral_congr_ae hflux
    have hR : AR R t v = ∫ x, R (x, t) * v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      rw [htAR, PParabolic.FunctionSpaces.DirichletSpace.reactionDensityToDual_apply]
      exact integral_congr_ae hreact
    have hd : PParabolic.Equation.Internal.Evolution.dualDensityDifference AF AR (F, R) t v = AR R t v - AF F t v := by
      change (AR R - AF F) t v = _
      rw [htd]
      rfl
    have heq : PParabolic.Equation.Internal.Evolution.dualDensityDifference AF AR (F, R) t v +
        (∫ x, inner ℝ (F (x, t)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
          ∫ x, R (x, t) * v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      rw [hd, hF, hR, sub_add_cancel]
    refine ⟨(PParabolic.FunctionSpaces.DirichletSpace.integrable_fluxDensity (eF F t) v).congr hflux,
      (PParabolic.FunctionSpaces.DirichletSpace.integrable_reactionDensity (eR R t) v).congr hreact,
      hF, hR, heq, ?_⟩
    intro hp
    have hval : (fun x => R (x, t) * v.scalarLp x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => R (x, t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)) := by
      filter_upwards [v.toValueLp_ae hp] with x hx
      rw [hx]
    exact ⟨((PParabolic.FunctionSpaces.DirichletSpace.integrable_reactionDensity (eR R t) v).congr hreact).congr hval,
      hR.trans (integral_congr_ae hval), heq.trans (integral_congr_ae hval)⟩

/-- Strong convergence is preserved by the actual bounded operators. -/
private theorem tendsto_densityOperator {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) {f : ℕ → X} {u : X}
    (h : Tendsto f atTop (𝓝 u)) : Tendsto (fun j => A (f j)) atTop (𝓝 (A u)) :=
  (A.continuous.tendsto u).comp h

/-- Assuming weak convergence of the input sequence (`h`), every continuous
dual test remains convergent after applying the bounded operator `A`. -/
private theorem tendsto_weak_densityOperator {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) {f : ℕ → X} {u : X}
    (h : ∀ L : StrongDual ℝ X, Tendsto (fun j => L (f j)) atTop (𝓝 (L u))) :
    ∀ L : StrongDual ℝ Y, Tendsto (fun j => L (A (f j))) atTop (𝓝 (L (A u))) := by
  intro L
  exact h (L.comp A)

/-- Separate strong convergence of the flux and reaction fields gives strong
convergence of their original time-dual difference. -/
private theorem tendsto_dualDensityDifference
    (AF : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →L[ℝ]
      Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (AR : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →L[ℝ]
      Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    {Fs : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)}
    {Rs : ℕ → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)} {F R}
    (hF : Tendsto Fs atTop (𝓝 F)) (hR : Tendsto Rs atTop (𝓝 R)) :
    Tendsto (fun j => PParabolic.Equation.Internal.Evolution.dualDensityDifference AF AR (Fs j, Rs j)) atTop
      (𝓝 (PParabolic.Equation.Internal.Evolution.dualDensityDifference AF AR (F, R))) :=
  tendsto_densityOperator (PParabolic.Equation.Internal.Evolution.dualDensityDifference AF AR) (hF.prodMk_nhds hR)

/-- Separate weak convergence is tested against all continuous functionals on
the original time-dual Lp, without a dual separability or representation premise. -/
theorem _root_.PParabolic.Equation.Internal.Evolution.tendsto_weak_dualDensityDifference
    (AF : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →L[ℝ]
      Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (AR : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →L[ℝ]
      Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    {Fs : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)}
    {Rs : ℕ → Lp ℝ p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)} {F R}
    (hF : ∀ L : StrongDual ℝ _, Tendsto (fun j => L (Fs j)) atTop (𝓝 (L F)))
    (hR : ∀ L : StrongDual ℝ _, Tendsto (fun j => L (Rs j)) atTop (𝓝 (L R))) :
    ∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
      Tendsto (fun j => L (PParabolic.Equation.Internal.Evolution.dualDensityDifference AF AR (Fs j, Rs j))) atTop
        (𝓝 (L (PParabolic.Equation.Internal.Evolution.dualDensityDifference AF AR (F, R)))) := by
  intro L
  simpa only [PParabolic.Equation.Internal.Evolution.dualDensityDifference_apply, map_sub, ContinuousLinearMap.comp_apply] using
    (hR (L.comp AR)).sub (hF (L.comp AF))

end Wiener.Evolution
end
