/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Discrete.Flux
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement


/-! Literal averaged-after-formation finite-test equation on the actual affine
path and unaveraged product flux. -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Wiener.Replacement

variable {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
  {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
  {b T M : ℝ} (hbt : b < T) {K : ℕ} (hK : 0 < K)
  {a : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n}
  (ha : MemLp a p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
  {f : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
  (hf : AEStronglyMeasurable (fun xt : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f xt.1 xt.2)
    (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
  (hbound : ∀ᵐ xt ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, |f xt.1 xt.2| ≤ M)

/-- Evaluation of the same Bochner force average gives the physical scalar
average. The all-V common AE set was produced from original data. -/
private theorem givenForcing_average_apply
    (F : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hF : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      F τ v = ∫ x, f x τ * v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D)
    (k : Fin K) (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hK (fun τ => F τ) k v =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hK
        (fun τ => ∫ x, f x τ * v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D) k := by
  have hi : Integrable (fun τ => F τ) (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ)) :=
    ((Lp.memLp F).integrable (show 1 ≤ p.dual.q from Fact.out)).mono_measure Measure.restrict_le_self
  simp only [PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage, smul_apply]
  rw [ContinuousLinearMap.integral_apply hi]
  congr 1
  apply integral_congr_ae
  exact (hF.mono fun τ hτ => hτ v).filter_mono (ae_mono Measure.restrict_le_self)

include ha in
/-- Every time and V test obey the literal source averaged equation. Both
averages retain the original forcing and the already formed nonlinear flux. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.givenFiniteEuler_time_equation
    (F : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hFphys : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      F τ v = ∫ x, f x τ * v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D)
    (hFcell : ∀ (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val),
      PParabolic.Existence.Internal.Replacement.stepLoad (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
        (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)) (PParabolic.Existence.Internal.Replacement.cellForcingLp hb hf hbound s t hst) =
        (t.val - s.val)⁻¹ • ∫ τ, F τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (huw : ∀ k, u k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w k)) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)))
    (heq : ∀ k, PParabolic.Existence.Internal.Replacement.SatisfiesGivenCellEuler hn p hp ho hb
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hbt hK k) (a := a) (f := f) (u k.castSucc) (w k)) :
    ∀ (τ : PParabolic.FunctionSpaces.Evolution.Time b T) (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb),
      PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)
          hbt hK u τ v +
        PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK
          (fun σ => ∫ x, inner ℝ (PParabolic.Existence.Internal.Replacement.shiftedStepProductFlux hbt hK a w (x, σ)) (v.gradientLp x)
            ∂PParabolic.FunctionSpaces.spatialMeasure D) τ =
        -PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK
          (fun σ => ∫ x, f x σ * v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D) τ := by
  intro τ v
  let k := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK τ
  let s := PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc
  let t := PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ
  let st := PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hbt hK k
  have hload : (∫ x, PParabolic.Existence.Internal.Replacement.cellForcing s t f x *
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp) x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hK (fun σ => ∫ x, f x σ * v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D) k := by
    calc
      _ = PParabolic.Existence.Internal.Replacement.stepLoad (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
          (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)) (PParabolic.Existence.Internal.Replacement.cellForcingLp hb hf hbound s t st) v := by
        rw [PParabolic.Existence.Internal.Replacement.stepLoad_apply, PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap_apply, L2.inner_def]
        apply integral_congr_ae
        filter_upwards [PParabolic.Existence.Internal.Replacement.cellForcingLp_ae hb hf hbound s t st] with x hx
        rw [hx, Real.inner_apply, mul_comm]
      _ = PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hbt hK (fun σ => F σ) k v := by
        rw [hFcell, PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage, PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub]
      _ = _ := Wiener.Replacement.givenForcing_average_apply hn p ho hb hbt hK F hFphys k v
  have hcell := heq k v
  change (t.val - s.val)⁻¹ *
    inner ℝ ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w k)) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)) - u k.castSucc)
      ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp))) +
      (∫ xt, inner ℝ (PParabolic.Equation.Internal.Replacement.shiftedFlux p (a xt) ((w k).gradientLp xt.1)) (v.gradientLp xt.1)
        ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.Existence.Internal.Replacement.normalizedCellMeasure s t st)) = _ at hcell
  rw [PParabolic.Existence.Internal.Replacement.givenCell_flux_time_average hbt hK ha w k v, hload,
    PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub] at hcell
  change PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes hn p ho hb (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp) b T u k v + _ = _
  rw [PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes_apply, huw]
  exact hcell

include ha in
/-- The source compact-time-test PDE identity. Finite sums follow by linearity.
This is the equation for the actual affine H path, not an assumed derivative. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.givenFiniteEuler_finite_test
    (F : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hFphys : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      F τ v = ∫ x, f x τ * v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D)
    (hFcell : ∀ (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val),
      PParabolic.Existence.Internal.Replacement.stepLoad (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
        (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)) (PParabolic.Existence.Internal.Replacement.cellForcingLp hb hf hbound s t hst) =
        (t.val - s.val)⁻¹ • ∫ τ, F τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    (u : Fin (K + 1) → PParabolic.FunctionSpaces.ValueLp D) (w : Fin K → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (huw : ∀ k, u k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w k)) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)))
    (heq : ∀ k, PParabolic.Existence.Internal.Replacement.SatisfiesGivenCellEuler hn p hp ho hb
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hbt hK k) (a := a) (f := f) (u k.castSucc) (w k))
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (ψ : ℝ → ℝ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ Ioo b T) :
    -(∫ τ, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt hK u) τ)
        ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp))) * deriv ψ τ.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
      (∫ τ, PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK
        (fun σ => ∫ x, inner ℝ (PParabolic.Existence.Internal.Replacement.shiftedStepProductFlux hbt hK a w (x, σ)) (v.gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) τ * ψ τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      -(∫ τ, PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK
        (fun σ => ∫ x, f x σ * v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D) τ * ψ τ.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  have ht := PParabolic.Existence.Internal.Replacement.givenFiniteEuler_time_equation hn p hp ho hb hbt hK ha hf hbound
    F hFphys hFcell u w huw heq
  have hd := PParabolic.FunctionSpaces.Internal.Evolution.hasDistributionalTimeDerivative_affinePath hn p ho hb
    (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp) hbt hK u v ψ hψ hcψ hsψ
  have hi (c : Fin K → ℝ) : Integrable
      (fun τ => PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK c τ * ψ τ.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ.continuous.continuousOn
    exact (PParabolic.FunctionSpaces.Internal.Evolution.integrable_uniformStepProfile hbt hK c).mul_bdd
      (hψ.continuous.comp continuous_subtype_val).aestronglyMeasurable
      (Filter.Eventually.of_forall fun τ => hB τ.val ⟨τ.property.1.le, τ.property.2.le⟩)
  have he : (∫ τ, PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb
      (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp) hbt hK u τ v * ψ τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
      (∫ τ, PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK
        (fun σ => ∫ x, inner ℝ (PParabolic.Existence.Internal.Replacement.shiftedStepProductFlux hbt hK a w (x, σ)) (v.gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) τ * ψ τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      -(∫ τ, PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK
        (fun σ => ∫ x, f x σ * v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D) τ * ψ τ.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    have hid : Integrable (fun τ => PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb
        (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp) hbt hK u τ v * ψ τ.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
      hi (fun k => PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes hn p ho hb
        (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp) b T u k v)
    have hif : Integrable (fun τ => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK
        (fun σ => ∫ x, inner ℝ (PParabolic.Existence.Internal.Replacement.shiftedStepProductFlux hbt hK a w (x, σ)) (v.gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) τ * ψ τ.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := hi _
    rw [← integral_add hid hif, ← integral_neg]
    apply integral_congr_ae
    exact ae_of_all _ fun τ => by
      have h := congrArg (fun r : ℝ => r * ψ τ.val) (ht τ v)
      dsimp only at h ⊢
      linarith only [h]
  linarith only [hd, he]

end Wiener.Replacement
end
