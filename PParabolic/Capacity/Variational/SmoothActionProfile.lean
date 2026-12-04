/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.TimeDependent.BochnerDirichlet
public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.FunctionSpaces.ParabolicSobolev.FiniteSmoothSourceAction

import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
import PParabolic.Equation.Weak.Basic.MeasureAdapters
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
import PParabolic.GeneralReference.Continuation.ZeroReferenceValues

/-! The canonical finite smooth action and its global profile energy identity. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal ContDiff

noncomputable section

namespace PParabolic.Internal.TierC

/-- The literal finite
smooth action and the exact space-time gradient energy use the same canonical
Bochner representative. -/
theorem _root_.PParabolic.GeneralReference.canonical_smooth_action_profile
    {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (D : GeneralReference.ReferenceDomain n) (b T : ℝ)
    (P : Space n × ℝ → ℝ) (A : Space n × ℝ → HilbertVec n)
    (hP : MemLp P p.q (volume.restrict (D.carrier ×ˢ Ioo b T)))
    (hA : MemLp A p.q (volume.restrict (D.carrier ×ˢ Ioo b T)))
    (f : FunctionSpaces.Evolution.Time b T → FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1)
    (hf : MemLp f p.q (FunctionSpaces.Evolution.timeMeasure b T))
    (hsec : ∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure b T,
      (((f t).scalarLp : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure D.carrier]
        fun x => P (x,t.val)) ∧
      (((f t).gradientLp : Space n → HilbertVec n) =ᵐ[
        FunctionSpaces.spatialMeasure D.carrier] fun x => A (x,t.val)))
    (φ : Space n × ℝ → ℝ) (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ)
    (hcφ : HasCompactSupport φ) :
    let Z := hf.toLp f
    let L := PParabolic.FunctionSpaces.Internal.Evolution.finiteSmoothSourceAction
      (hn := hn) (p := p) (D := D.carrier) (ho := D.geometry.1)
      (hb := D.geometry.2.2.1) b T φ hφ hcφ
    L Z = (∫ z in D.carrier ×ˢ Ioo b T,
      -Equation.LocalEnergy.Weak.testTimeDerivative φ z * P z) ∧
      ENNReal.ofReal ‖Z‖ ^ p.val =
        ∫⁻ z in D.carrier ×ˢ Ioo b T, ENNReal.ofReal ‖A z‖ ^ p.val := by
  dsimp only
  let μ := FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T
  let ν := FunctionSpaces.Evolution.timeMeasure b T
  let Z : Lp (FunctionSpaces.DirichletSpace hn p D.geometry.1
      D.geometry.2.2.1) p.q ν := hf.toLp f
  let scalarPath :=
    FunctionSpaces.DirichletSpace.scalarLpContinuousLinearMap.compLpL p.q ν Z
  let scalarIso := PParabolic.FunctionSpaces.Internal.Evolution.scalarSpaceTimeLpEquivIteratedLp
    (n := n) (p := p) (D := D.carrier) (hb := D.geometry.2.2.1) b T
  let scalarRep := scalarIso.symm scalarPath
  let L := PParabolic.FunctionSpaces.Internal.Evolution.finiteSmoothSourceAction
    (hn := hn) (p := p) (D := D.carrier) (ho := D.geometry.1)
    (hb := D.geometry.2.2.1) b T φ hφ hcφ
  let Pbar : Space n × FunctionSpaces.Evolution.Time b T → ℝ :=
    fun z => P (z.1,z.2.val)
  have hPμ : MemLp Pbar p.q μ := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff).2
    rw [PParabolic.GeneralReference.cylinderMeasure_eq_volume_restrict]
    exact hP
  have hPsections := PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hPμ.coeFn_toLp
  have hScalarRep : scalarRep = hPμ.toLp Pbar := by
    apply scalarIso.injective
    change scalarIso (scalarIso.symm scalarPath) = scalarIso (hPμ.toLp Pbar)
    rw [LinearIsometryEquiv.apply_symm_apply]
    apply Lp.ext
    have hscalar :=
      FunctionSpaces.DirichletSpace.scalarLpContinuousLinearMap.coeFn_compLpL Z
    have he := (Classical.choose_spec
      (FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp
        (D := D.carrier) D.geometry.2.2.1 b T (E := ℝ) p)).1 (hPμ.toLp Pbar)
    filter_upwards [hscalar, hf.coeFn_toLp, hsec, he, hPsections]
      with t htScalar htZ htsec htE htP
    rw [htZ] at htScalar
    rw [htScalar]
    apply Lp.ext
    filter_upwards [htE, htsec.1, htP] with x hxE hxsec hxP
    exact hxsec.trans (hxP.symm.trans hxE.symm)
  have hScalarRepAE : scalarRep =ᵐ[μ] Pbar := by
    rw [hScalarRep]
    exact hPμ.coeFn_toLp
  have hAction := PParabolic.FunctionSpaces.Internal.Evolution.finite_smooth_source_action_apply
    (n := n) (hn := hn) (p := p) (D := D.carrier) (ho := D.geometry.1)
    (hb := D.geometry.2.2.1) b T φ hφ hcφ Z
  have hActionValue : L Z = ∫ z,
      -Equation.LocalEnergy.Weak.testTimeDerivative φ (z.1,z.2.val) * scalarRep z ∂μ := by
    simpa [L, scalarRep, scalarPath, scalarIso, μ] using hAction
  have hScalarIntegral : L Z = ∫ z,
      -Equation.LocalEnergy.Weak.testTimeDerivative φ (z.1,z.2.val) * Pbar z ∂μ := by
    rw [hActionValue]
    apply integral_congr_ae
    filter_upwards [hScalarRepAE] with z hz
    rw [hz]
  have hActionRaw : L Z = ∫ z in D.carrier ×ˢ Ioo b T,
      -Equation.LocalEnergy.Weak.testTimeDerivative φ z * P z := by
    calc
      L Z = ∫ z, (fun y : Space n × ℝ =>
          -Equation.LocalEnergy.Weak.testTimeDerivative φ y * P y) (z.1,z.2.val) ∂μ := by
        simpa only [Pbar, FunctionSpaces.Evolution.spaceTimeMeasure] using hScalarIntegral
      _ = ∫ z, (fun y : Space n × ℝ =>
          -Equation.LocalEnergy.Weak.testTimeDerivative φ y * P y) z
          ∂Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T :=
        by
          simpa only [μ] using
            (Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D.carrier b T
              (fun y : Space n × ℝ =>
                -Equation.LocalEnergy.Weak.testTimeDerivative φ y * P y))
      _ = ∫ z in D.carrier ×ˢ Ioo b T,
          -Equation.LocalEnergy.Weak.testTimeDerivative φ z * P z := by
        rw [PParabolic.GeneralReference.cylinderMeasure_eq_volume_restrict]

  let grad : Space n × FunctionSpaces.Evolution.Time b T → HilbertVec n :=
    fun z => A (z.1,z.2.val)
  have hgrad : MemLp grad p.q μ := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff).2
    rw [PParabolic.GeneralReference.cylinderMeasure_eq_volume_restrict]
    exact hA
  let e : Lp (HilbertVec n) p.q μ ≃ₗᵢ[ℝ]
      Lp (Lp (HilbertVec n) p.q (FunctionSpaces.spatialMeasure D.carrier)) p.q ν :=
    Classical.choose (FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp
      (D := D.carrier) D.geometry.2.2.1 b T (E := HilbertVec n) p)
  have he := (Classical.choose_spec
    (FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp
      (D := D.carrier) D.geometry.2.2.1 b T (E := HilbertVec n) p)).1
  have hgradSections := PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hgrad.coeFn_toLp
  let timeGrad := FunctionSpaces.Internal.Evolution.timeGradientLinearIsometry
    (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1) b T
  have hiter : timeGrad Z = e (hgrad.toLp grad) := by
    apply Lp.ext
    have hTU := FunctionSpaces.Internal.Evolution.timeGradientLinearIsometry_ae
      (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1) b T Z
    have hE := he (hgrad.toLp grad)
    have hZae : ∀ᵐ t ∂ν, Z t = f t := by
      filter_upwards [hf.coeFn_toLp] with t ht
      exact ht
    filter_upwards [hTU, hE, hZae, hsec, hgradSections]
      with t hTUt hEt hZt htsec htgrad
    apply Lp.ext
    filter_upwards [hEt, htsec.2, htgrad] with x hxE hxsec hxgrad
    calc
      timeGrad Z t x = (Z t).gradientLp x := by rw [hTUt]
      _ = (f t).gradientLp x := by rw [hZt]
      _ = A (x,t.val) := hxsec
      _ = (e (hgrad.toLp grad) t) x := (hxE.trans hxgrad).symm
  have hnorm : ‖Z‖ = ‖hgrad.toLp grad‖ := by
    calc
      ‖Z‖ = ‖timeGrad Z‖ := (timeGrad.norm_map Z).symm
      _ = ‖e (hgrad.toLp grad)‖ := congrArg norm hiter
      _ = ‖hgrad.toLp grad‖ := e.norm_map _
  have hgradInt : Integrable (fun z => ‖grad z‖ ^ p.val) μ := by
    have hr := hgrad.norm_rpow (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
    exact memLp_one_iff_integrable.mp (by
      simpa only [Exponent.q_toReal] using hr)
  have hAInt : Integrable (fun z => ‖A z‖ ^ p.val)
      (volume.restrict (D.carrier ×ˢ Ioo b T)) := by
    have hr := hA.norm_rpow (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
    exact memLp_one_iff_integrable.mp (by
      simpa only [Exponent.q_toReal] using hr)
  have hgradRealENN :
      ENNReal.ofReal (∫ z, ‖grad z‖ ^ p.val ∂μ) =
        ∫⁻ z, ENNReal.ofReal (‖grad z‖ ^ p.val) ∂μ :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hgradInt
      (Filter.Eventually.of_forall fun z => by positivity)
  have hARealENN :
      ENNReal.ofReal (∫ z, ‖A z‖ ^ p.val
          ∂Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T) =
        ∫⁻ z, ENNReal.ofReal (‖A z‖ ^ p.val)
          ∂Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T := by
    rw [PParabolic.GeneralReference.cylinderMeasure_eq_volume_restrict]
    exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal hAInt
      (Filter.Eventually.of_forall fun z => by positivity)
  have hEnergyIntegral :
      (∫⁻ z, ENNReal.ofReal ‖grad z‖ ^ p.val ∂μ) =
        ∫⁻ z in D.carrier ×ˢ Ioo b T, ENNReal.ofReal ‖A z‖ ^ p.val := by
    calc
      _ = ∫⁻ z, ENNReal.ofReal (‖grad z‖ ^ p.val) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards with z
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (grad z)) p.pos.le]
      _ = ENNReal.ofReal (∫ z, ‖grad z‖ ^ p.val ∂μ) := hgradRealENN.symm
      _ = ENNReal.ofReal (∫ z, ‖A z‖ ^ p.val
          ∂Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T) := by
        congr 1
        exact Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure
          D.carrier b T (fun y : Space n × ℝ => ‖A y‖ ^ p.val)
      _ = ∫⁻ z, ENNReal.ofReal (‖A z‖ ^ p.val)
          ∂Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T := hARealENN
      _ = ∫⁻ z in D.carrier ×ˢ Ioo b T, ENNReal.ofReal ‖A z‖ ^ p.val := by
        rw [← PParabolic.GeneralReference.cylinderMeasure_eq_volume_restrict]
        apply lintegral_congr_ae
        filter_upwards with z
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (A z)) p.pos.le]
  have hEnergy : ENNReal.ofReal ‖Z‖ ^ p.val =
      ∫⁻ z in D.carrier ×ˢ Ioo b T, ENNReal.ofReal ‖A z‖ ^ p.val := by
    calc
      ENNReal.ofReal ‖Z‖ ^ p.val = ENNReal.ofReal (‖Z‖ ^ p.val) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg Z) p.pos.le]
      _ = ENNReal.ofReal (‖hgrad.toLp grad‖ ^ p.val) := by rw [hnorm]
      _ = ENNReal.ofReal (∫ z, ‖(hgrad.toLp grad : _ → _) z‖ ^ p.val ∂μ) := by
        rw [PParabolic.Analysis.Internal.lp_norm_rpow_integral p]
      _ = ENNReal.ofReal (∫ z, ‖grad z‖ ^ p.val ∂μ) := by
        congr 1
        exact integral_congr_ae (hgrad.coeFn_toLp.fun_comp fun v => ‖v‖ ^ p.val)
      _ = ∫⁻ z, ENNReal.ofReal ‖grad z‖ ^ p.val ∂μ := by
        rw [hgradRealENN]
        apply lintegral_congr_ae
        filter_upwards with z
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (grad z)) p.pos.le]
      _ = ∫⁻ z in D.carrier ×ˢ Ioo b T, ENNReal.ofReal ‖A z‖ ^ p.val :=
        hEnergyIntegral
  exact ⟨hActionRaw, hEnergy⟩
end PParabolic.Internal.TierC

end
