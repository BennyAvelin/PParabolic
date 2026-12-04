/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.FunctionSpaces.API.DirichletValueEmbedding
public import PParabolic.FunctionSpaces.TimeDependent.HPathJointRepresentatives

import PParabolic.Existence.Reaction.LinearizedEnergyIdentity
import PParabolic.Equation.Weak.Testing.GradientProductDuality
import PParabolic.Equation.Operator.FluxLpContinuity
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing

/-! Backward terminal energy identities and uniform gradient and derivative
bounds for homogeneous replacements. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace PParabolic.Existence.Internal.Replacement

/-- the producer's shared profile and derivative give the terminal integration-by-parts identity on
the same path. This is the endpoint identity used in the backward energy estimate; it does not
include the flux estimate or comparison conclusion. -/
theorem terminal_energy_identity
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b τ : ℝ} (hbt : b < τ)
    (V : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ)
    (z : PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
    (d : PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
        D.geometry.1 D.geometry.2.2.1)
    (h : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (hshared : (fun t =>
      PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap
        (PParabolic.old_energy_exponent_bridge hn hp2) (z t)) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure b τ] V.interior)
    (hderiv : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
      hn p D.geometry.1 D.geometry.2.2.1
      (PParabolic.old_energy_exponent_bridge hn hp2) V d)
    (hterminal : V (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) =
      h) :
    Integrable (fun t => d t (z t))
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ) ∧
      ∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime b τ,
        s.val ≤ τ →
          (1 / 2 : ℝ) * ‖h‖ ^ 2 - (1 / 2 : ℝ) * ‖V s‖ ^ 2 =
            ∫ t, d t (z t)
              ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s
                (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) := by
  let hp := PParabolic.old_energy_exponent_bridge hn hp2
  change (fun t =>
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
        hp (z t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b τ] V.interior
    at hshared
  have hshared' : (fun t =>
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure b τ] V.interior := by
    simpa only [PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap_apply]
      using hshared
  obtain ⟨hpair, henergy⟩ :=
    PParabolic.Existence.Internal.Evolution.raw_energy_identity_of_distributional_derivative
      hp hbt hz hd hshared' hderiv
  refine ⟨hpair, ?_⟩
  intro s hs
  have hst : s.val ≤ (PParabolic.FunctionSpaces.Evolution.terminalTime hbt).val := by
    simpa only [PParabolic.FunctionSpaces.Internal.Evolution.terminalTime_val] using hs
  have hresult := henergy s
    (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) hst
  rw [← hterminal]
  exact hresult



-- The nested producer tuple, source profile, and dual-map interface need this
-- bounded elaboration allowance when the full estimate is checked together.

/-- the Young inequality coefficient, fixed from `p` alone. -/
noncomputable def backwardYoungConstant (p : PParabolic.Exponent) : ℝ :=
  (p.val / 2) ^ (-p.conjugate / p.val) / p.conjugate

/-- the explicit gradient energy coefficient, fixed from `p` alone. -/
noncomputable def backwardGradientEnergyConstant (p : PParabolic.Exponent) : ℝ :=
  max 1 (2 * backwardYoungConstant p * 2 ^ p.conjugate)

/-- the explicit derivative and gradient energy coefficient, fixed from `p` alone. -/
noncomputable def backwardDerivativeEnergyConstant (p : PParabolic.Exponent) : ℝ :=
  2 ^ (p.conjugate - 1) * 2 ^ p.conjugate *
    (backwardGradientEnergyConstant p + 1)

/-- Terminal and source gradient energy, on the producer's cylinder. -/
noncomputable def terminalFluxEnergy
    {n : ℕ} (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b τ : ℝ} (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (H : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.HilbertVec n) : ℝ :=
  ‖g‖ ^ 2 + ∫ q, ‖H q‖ ^ p.val
    ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ

theorem backward_energy_order_cp_pos (p : PParabolic.Exponent) :
    0 < backwardDerivativeEnergyConstant p := by
  have hp' : 0 < p.conjugate := p.real_holder_conjugate.symm.pos
  have hk : 0 < backwardYoungConstant p := by
    unfold backwardYoungConstant
    exact div_pos (Real.rpow_pos_of_pos
      (div_pos (lt_trans zero_lt_one p.one_lt) (by norm_num)) _) hp'
  have hCg : 0 < backwardGradientEnergyConstant p := by
    unfold backwardGradientEnergyConstant
    exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  unfold backwardDerivativeEnergyConstant
  exact mul_pos (mul_pos
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)) (by linarith)

private theorem backward_gradient_energy_bound_explicit
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b τ : ℝ} (hbt : b < τ)
    (V : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ)
    (z : PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
    (d : PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
        D.geometry.1 D.geometry.2.2.1)
    (h : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (hshared : (fun t =>
      PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap
        (PParabolic.old_energy_exponent_bridge hn hp2) (z t)) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure b τ] V.interior)
    (hderiv : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
      hn p D.geometry.1 D.geometry.2.2.1
      (PParabolic.old_energy_exponent_bridge hn hp2) V d)
    (hterminal : V (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = h)
    (v : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ → ℝ)
    (Gv Gu : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.HilbertVec n)
    (hjoint : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives
      hn p D.geometry.1 D.geometry.2.2.1 V z v Gv)
    (hGv : MemLp Gv p.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ))
    (hGu : MemLp Gu p.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ))
    (heq : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b τ,
      ∀ η : PParabolic.FunctionSpaces.DirichletSpace hn p
        D.geometry.1 D.geometry.2.2.1,
        Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (Gv (x, t)))
          (η.gradientLp x)) (PParabolic.FunctionSpaces.spatialMeasure D.carrier) ∧
        Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (Gu (x, t)))
          (η.gradientLp x)) (PParabolic.FunctionSpaces.spatialMeasure D.carrier) ∧
        -(d t η) +
          ∫ x, inner ℝ (PParabolic.Equation.pFlux p (Gv (x, t)))
            (η.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier =
          2 * ∫ x, inner ℝ (PParabolic.Equation.pFlux p (Gu (x, t)))
            (η.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) :
    (∫ q, ‖Gv q‖ ^ p.val
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) ≤
      backwardGradientEnergyConstant p * (‖h‖ ^ 2 +
        ∫ q, ‖Gu q‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) := by
  classical
  let μD := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let μT := PParabolic.FunctionSpaces.Evolution.timeMeasure b τ
  let μQ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ
  let grad := fun q => Gv q
  let src := fun q => Gu q
  obtain ⟨hpair, henergy⟩ := terminal_energy_identity
    hn p hp2 D hbt V z d h hz hd hshared hderiv hterminal
  let s := PParabolic.FunctionSpaces.Evolution.initialTime hbt
  let t := PParabolic.FunctionSpaces.Evolution.terminalTime hbt
  have hfull : PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t = μT := by
    have hset : PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t = Set.univ := by
      ext r
      simp only [PParabolic.FunctionSpaces.Internal.Evolution.timeSlice,
        Set.mem_ofPred_eq, Set.mem_univ]
      constructor
      · intro _
        trivial
      · intro _
        exact ⟨r.property.1, r.property.2.le⟩
    unfold PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
    rw [hset, Measure.restrict_univ]
  have hterminalEnergy :
      (∫ t, d t (z t) ∂μT) ≤ (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
    have hE := henergy s (by change b ≤ τ; exact hbt.le)
    rw [hfull] at hE
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖V s‖ ^ 2 :=
      mul_nonneg (by norm_num) (sq_nonneg _)
    linarith
  let fv : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ → ℝ :=
    fun q => inner ℝ (PParabolic.Equation.pFlux p (grad q)) (grad q)
  let fu : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ → ℝ :=
    fun q => inner ℝ (PParabolic.Equation.pFlux p (src q)) (grad q)
  have hfv : Integrable fv μQ := by
    dsimp [fv, grad, μQ]
    exact PParabolic.Equation.Internal.integrable_pFlux_inner p hGv hGv
  have hfu : Integrable fu μQ := by
    dsimp [fu, grad, src, μQ]
    exact PParabolic.Equation.Internal.integrable_pFlux_inner p hGu hGv
  obtain ⟨_, hfvT, hfvFubini, _, _, _⟩ :=
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.bochner_fubini
      D.carrier b τ fv hfv
  obtain ⟨_, hfuT, hfuFubini, _, _, _⟩ :=
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.bochner_fubini
      D.carrier b τ fu hfu
  have hgradAE : ∀ᵐ t ∂μT,
      (fun x => grad (x, t)) =ᵐ[μD] (z t).gradientLp := by
    filter_upwards [hjoint.2.2] with t ht
    exact ht.2
  have htimeEq : ∀ᵐ t ∂μT,
      -(d t (z t)) + (∫ x, fv (x, t) ∂μD) =
        2 * (∫ x, fu (x, t) ∂μD) := by
    filter_upwards [heq, hgradAE] with t ht hg
    have h := ht (z t)
    have hfvEq : (∫ x, inner ℝ (PParabolic.Equation.pFlux p (grad (x, t)))
        ((z t).gradientLp x) ∂μD) = ∫ x, fv (x, t) ∂μD := by
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      dsimp [fv, grad]
      rw [← hx]
    have hfuEq : (∫ x, inner ℝ (PParabolic.Equation.pFlux p (src (x, t)))
        ((z t).gradientLp x) ∂μD) = ∫ x, fu (x, t) ∂μD := by
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      dsimp [fu, src, grad]
      rw [← hx]
    linarith [h.2.2, hfvEq, hfuEq]
  have htimeEqInt :
      -(∫ t, d t (z t) ∂μT) + (∫ t, ∫ x, fv (x, t) ∂μD ∂μT) =
        2 * (∫ t, ∫ x, fu (x, t) ∂μD ∂μT) := by
    have hi := integral_congr_ae htimeEq
    calc
      _ = (∫ t, -(d t (z t)) ∂μT) +
          (∫ t, ∫ x, fv (x, t) ∂μD ∂μT) := by rw [integral_neg]
      _ = ∫ t, (-(d t (z t)) + ∫ x, fv (x, t) ∂μD) ∂μT := by
        exact (integral_add hpair.neg hfvT).symm
      _ = ∫ t, (2 * ∫ x, fu (x, t) ∂μD) ∂μT := hi
      _ = _ := by rw [integral_const_mul]
  have hfvPoint : ∀ᵐ q ∂μQ, fv q = ‖grad q‖ ^ p.val := by
    filter_upwards [] with q
    dsimp [fv]
    rw [real_inner_comm, PParabolic.Equation.Internal.inner_self_pFlux]
  have hfvSpace :
      (∫ q, fv q ∂μQ) = ∫ q, ‖grad q‖ ^ p.val ∂μQ :=
    integral_congr_ae hfvPoint
  have hcrossYoungConst : 0 <
      ((p.val * (1 / 2 : ℝ)) ^ (-p.conjugate / p.val) / p.conjugate) := by
    have hp : 0 < p.val := lt_trans zero_lt_one p.one_lt
    have hq : 0 < p.conjugate := p.real_holder_conjugate.symm.pos
    have hbase : 0 < p.val * (1 / 2 : ℝ) := mul_pos hp (by norm_num)
    exact div_pos (Real.rpow_pos_of_pos hbase _) hq
  let K : ℝ :=
    (p.val * (1 / 2 : ℝ)) ^ (-p.conjugate / p.val) / p.conjugate
  have hYoungPoint : ∀ᵐ q ∂μQ,
      2 * fu q ≤ (1 / 2 : ℝ) * ‖grad q‖ ^ p.val +
        K * (2 * ‖PParabolic.Equation.pFlux p (src q)‖) ^ p.conjugate := by
    filter_upwards [] with q
    have hyoung := PParabolic.Analysis.Internal.young_epsilon_reciprocal_power
      p.val p.conjugate (1 / 2 : ℝ) ‖grad q‖
        (2 * ‖PParabolic.Equation.pFlux p (src q)‖)
      p.real_holder_conjugate (by norm_num) (norm_nonneg _) (by positivity)
    dsimp [fu, src, K]
    calc
      2 * inner ℝ (PParabolic.Equation.pFlux p (src q)) (grad q) ≤
          2 * ‖PParabolic.Equation.pFlux p (src q)‖ * ‖grad q‖ := by
        have hinner := abs_real_inner_le_norm
          (PParabolic.Equation.pFlux p (src q)) (grad q)
        calc
          _ ≤ 2 * |inner ℝ (PParabolic.Equation.pFlux p (src q)) (grad q)| := by
            exact mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
          _ ≤ 2 * (‖PParabolic.Equation.pFlux p (src q)‖ * ‖grad q‖) :=
            mul_le_mul_of_nonneg_left hinner (by norm_num)
          _ = _ := by ring
      _ = ‖grad q‖ * (2 * ‖PParabolic.Equation.pFlux p (src q)‖) := by ring
      _ ≤ (1 / 2 : ℝ) * ‖grad q‖ ^ p.val +
          (p.val * (1 / 2 : ℝ)) ^ (-p.conjugate / p.val) /
            p.conjugate * (2 * ‖PParabolic.Equation.pFlux p (src q)‖) ^ p.conjugate := by
        simpa only [mul_comm] using hyoung
  have hgradPowInt : Integrable (fun q => ‖grad q‖ ^ p.val) μQ := by
    dsimp [grad, μQ]
    simpa only [p.q_toReal] using
      hGv.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hsrcFluxPowInt : Integrable
      (fun q => ‖PParabolic.Equation.pFlux p (src q)‖ ^ p.conjugate) μQ := by
    dsimp [src, μQ]
    have hmem := PParabolic.Equation.Internal.memLp_pFlux p hGu
    simpa only [p.dual.q_toReal, p.dual_val,
      ENNReal.toReal_ofReal (le_of_lt p.real_holder_conjugate.symm.pos)] using
      hmem.integrable_norm_rpow p.dual.q_ne_zero p.dual.q_lt_top.ne
  have hmul :
      (fun q => K * (2 * ‖PParabolic.Equation.pFlux p (src q)‖) ^ p.conjugate) =
        fun q => (K * 2 ^ p.conjugate) *
          ‖PParabolic.Equation.pFlux p (src q)‖ ^ p.conjugate := by
    funext q
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _)]
    ring
  have hYoungInt : Integrable
      (fun q => (1 / 2 : ℝ) * ‖grad q‖ ^ p.val +
        K * (2 * ‖PParabolic.Equation.pFlux p (src q)‖) ^ p.conjugate) μQ := by
    apply (hgradPowInt.const_mul (1 / 2 : ℝ)).add
    rw [hmul]
    exact hsrcFluxPowInt.const_mul _
  have hYoungIntegral := integral_mono_ae (hfu.const_mul (2 : ℝ)) hYoungInt
    hYoungPoint
  have hpowEq : ∀ᵐ q ∂μQ,
      (2 * ‖PParabolic.Equation.pFlux p (src q)‖) ^ p.conjugate =
        2 ^ p.conjugate * ‖src q‖ ^ p.val := by
    filter_upwards [] with q
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _),
      PParabolic.Equation.Internal.norm_pFlux_rpow_conjugate]
  have hfluxPowerIntegral :
      (∫ q, (2 * ‖PParabolic.Equation.pFlux p (src q)‖) ^ p.conjugate ∂μQ) =
        2 ^ p.conjugate * ∫ q, ‖src q‖ ^ p.val ∂μQ := by
    calc
      _ = ∫ q, 2 ^ p.conjugate * ‖src q‖ ^ p.val ∂μQ :=
        integral_congr_ae hpowEq
      _ = _ := integral_const_mul _ _
  have hYoungIntegral' :
      2 * (∫ q, fu q ∂μQ) ≤
        (1 / 2 : ℝ) * (∫ q, ‖grad q‖ ^ p.val ∂μQ) +
          K * 2 ^ p.conjugate *
            (∫ q, ‖src q‖ ^ p.val ∂μQ) := by
    have hsrcTermInt : Integrable
        (fun q => K * (2 * ‖PParabolic.Equation.pFlux p (src q)‖) ^ p.conjugate) μQ := by
      rw [hmul]
      exact hsrcFluxPowInt.const_mul _
    have hsrcTermEq :
        (∫ q, K * (2 * ‖PParabolic.Equation.pFlux p (src q)‖) ^ p.conjugate ∂μQ) =
          K * 2 ^ p.conjugate * (∫ q, ‖src q‖ ^ p.val ∂μQ) := by
      calc
        _ = K * (∫ q, (2 * ‖PParabolic.Equation.pFlux p (src q)‖) ^
            p.conjugate ∂μQ) := integral_const_mul _ _
        _ = _ := by rw [hfluxPowerIntegral]; ring
    have hsumEq :
        (∫ q, (1 / 2 : ℝ) * ‖grad q‖ ^ p.val +
          K * (2 * ‖PParabolic.Equation.pFlux p (src q)‖) ^ p.conjugate ∂μQ) =
          (1 / 2 : ℝ) * (∫ q, ‖grad q‖ ^ p.val ∂μQ) +
            K * 2 ^ p.conjugate * (∫ q, ‖src q‖ ^ p.val ∂μQ) := by
      rw [integral_add (hgradPowInt.const_mul (1 / 2 : ℝ)) hsrcTermInt,
        integral_const_mul, hsrcTermEq]
    calc
      2 * (∫ q, fu q ∂μQ) = ∫ q, 2 * fu q ∂μQ := by rw [integral_const_mul]
      _ ≤ ∫ q, (1 / 2 : ℝ) * ‖grad q‖ ^ p.val +
          K * (2 * ‖PParabolic.Equation.pFlux p (src q)‖) ^ p.conjugate ∂μQ :=
        hYoungIntegral
      _ = _ := hsumEq
  have hsourceEq :
      (∫ t, ∫ x, fu (x, t) ∂μD ∂μT) = ∫ q, fu q ∂μQ := hfuFubini.symm
  have hgradientEq :
      (∫ t, ∫ x, fv (x, t) ∂μD ∂μT) =
        ∫ q, ‖grad q‖ ^ p.val ∂μQ := hfvFubini.symm.trans hfvSpace
  rw [hsourceEq, hgradientEq] at htimeEqInt
  have hgradBound :
      (∫ q, ‖grad q‖ ^ p.val ∂μQ) ≤
        ‖h‖ ^ 2 + (2 * K * 2 ^ p.conjugate) *
          (∫ q, ‖src q‖ ^ p.val ∂μQ) := by
    have hYoung := hYoungIntegral'
    have hcrossInt := hYoung
    have hidentity := htimeEqInt
    have htop := hterminalEnergy
    dsimp [grad, src] at *
    linarith
  have hK : K = backwardYoungConstant p := by
    dsimp [K, backwardYoungConstant]
    rw [show p.val * (1 / 2 : ℝ) = p.val / 2 by ring]
  have hCg : backwardGradientEnergyConstant p = max 1 (2 * K * 2 ^ p.conjugate) := by
    dsimp [backwardGradientEnergyConstant]
    rw [← hK]
  have hA : 0 ≤ ∫ q, ‖Gv q‖ ^ p.val ∂μQ := integral_nonneg fun _ => by positivity
  have hB : 0 ≤ ∫ q, ‖Gu q‖ ^ p.val ∂μQ := integral_nonneg fun _ => by positivity
  rw [hCg]
  have hcoef1 : 1 ≤ max 1 (2 * K * 2 ^ p.conjugate) := le_max_left _ _
  have hcoef2 : 2 * K * 2 ^ p.conjugate ≤ max 1 (2 * K * 2 ^ p.conjugate) :=
    le_max_right _ _
  calc
    (∫ q, ‖Gv q‖ ^ p.val ∂μQ) ≤
        ‖h‖ ^ 2 + (2 * K * 2 ^ p.conjugate) *
          (∫ q, ‖Gu q‖ ^ p.val ∂μQ) := hgradBound
    _ ≤ max 1 (2 * K * 2 ^ p.conjugate) *
        (‖h‖ ^ 2 + ∫ q, ‖Gu q‖ ^ p.val ∂μQ) := by
      have hnorm : 0 ≤ ‖h‖ ^ 2 := sq_nonneg _
      nlinarith [mul_nonneg (sub_nonneg.mpr hcoef1) hnorm,
        mul_nonneg (sub_nonneg.mpr hcoef2) hB]

set_option maxHeartbeats 400000 in
/-- for one producer tuple, this fixes a coefficient depending only on `p` and bounds its derivative
and backward gradient energies by the terminal/source energy. -/
theorem backward_energy_order_uniform_cost
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    0 < backwardDerivativeEnergyConstant p ∧
    ∀ (D : PParabolic.GeneralReference.ReferenceDomain n)
      {b τ : ℝ} (hbt : b < τ)
      (V : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ)
      (z : Lp
        (PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
        p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
      (d : Lp
        (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
          D.geometry.1 D.geometry.2.2.1)
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
      (h : PParabolic.FunctionSpaces.ValueLp D.carrier)
      (_hshared : (fun t =>
        PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap
          (PParabolic.old_energy_exponent_bridge hn hp2) (z t)) =ᵐ[
            PParabolic.FunctionSpaces.Evolution.timeMeasure b τ] V.interior)
      (_hderiv : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
        hn p D.geometry.1 D.geometry.2.2.1
        (PParabolic.old_energy_exponent_bridge hn hp2) V (fun t => d t))
      (_hterminal : V (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = h)
      (v : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ → ℝ)
      (Gv Gu : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ →
        PParabolic.HilbertVec n)
      (_hjoint : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives
        hn p D.geometry.1 D.geometry.2.2.1 V (fun t => z t) v Gv)
      (_hGv : MemLp Gv p.q
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ))
      (_hGu : MemLp Gu p.q
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ))
      (_heq : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b τ,
        ∀ η : PParabolic.FunctionSpaces.DirichletSpace hn p
          D.geometry.1 D.geometry.2.2.1,
          Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (Gv (x, t)))
            (η.gradientLp x)) (PParabolic.FunctionSpaces.spatialMeasure D.carrier) ∧
          Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (Gu (x, t)))
            (η.gradientLp x)) (PParabolic.FunctionSpaces.spatialMeasure D.carrier) ∧
          -(d t η) +
            ∫ x, inner ℝ (PParabolic.Equation.pFlux p (Gv (x, t)))
              (η.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier =
            2 * ∫ x, inner ℝ (PParabolic.Equation.pFlux p (Gu (x, t)))
              (η.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier),
      let Eτ : ℝ := terminalFluxEnergy p D h Gu
      ‖d‖ ^ p.conjugate ≤ backwardDerivativeEnergyConstant p * Eτ ∧
        (∫ q, ‖Gv q‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) ≤
          backwardDerivativeEnergyConstant p * Eτ := by
  classical
  refine ⟨backward_energy_order_cp_pos p, ?_⟩
  intro D b τ hbt V z d h hshared hderiv hterminal v Gv Gu hjoint hGv hGu heq
  let μD := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let μT := PParabolic.FunctionSpaces.Evolution.timeMeasure b τ
  let μQ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ
  let Λ := PParabolic.Equation.Internal.fluxFunctionalMap hn p
    D.geometry.1 D.geometry.2.2.1 b τ
  let A := PParabolic.Equation.Internal.pFluxLp p (hGv.toLp Gv)
  let B := PParabolic.Equation.Internal.pFluxLp p (hGu.toLp Gu)
  have hGradBound :=
    backward_gradient_energy_bound_explicit hn p hp2 D hbt V
      (fun t => z t) (fun t => d t) h (Lp.memLp z) (Lp.memLp d)
      hshared hderiv hterminal v Gv Gu hjoint hGv hGu heq
  have hInterface :=
    PParabolic.Equation.Internal.exists_gradient_product_dual_pairings.{0}
      hn p D.geometry.1 D.geometry.2.2.1 hbt
  have hΛnorm := hInterface.2.2.2.2.1
  have hΛ := hInterface.2.2.2.2.2
  have hAsections : ∀ᵐ t ∂μT,
      ∀ᵐ x ∂μD, A (x, t) = PParabolic.Equation.pFlux p (Gv (x, t)) := by
    refine PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections (α := PParabolic.Space n)
      (β := PParabolic.FunctionSpaces.Evolution.Time b τ) (μ := μD) (ν := μT)
      (P := fun q => A q = PParabolic.Equation.pFlux p (Gv q)) ?_
    change A =ᵐ[μD.prod μT]
      fun q => PParabolic.Equation.pFlux p (Gv q)
    have hLpFlux := PParabolic.Equation.Internal.coeFn_pFluxLp p (hGv.toLp Gv)
    filter_upwards [hLpFlux, hGv.coeFn_toLp] with q h₁ h₂
    dsimp [A] at h₁
    rw [h₁, h₂]
  have hBsections : ∀ᵐ t ∂μT,
      ∀ᵐ x ∂μD, B (x, t) = PParabolic.Equation.pFlux p (Gu (x, t)) := by
    refine PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections (α := PParabolic.Space n)
      (β := PParabolic.FunctionSpaces.Evolution.Time b τ) (μ := μD) (ν := μT)
      (P := fun q => B q = PParabolic.Equation.pFlux p (Gu q)) ?_
    change B =ᵐ[μD.prod μT]
      fun q => PParabolic.Equation.pFlux p (Gu q)
    have hLpFlux := PParabolic.Equation.Internal.coeFn_pFluxLp p (hGu.toLp Gu)
    filter_upwards [hLpFlux, hGu.coeFn_toLp] with q h₁ h₂
    dsimp [B] at h₁
    rw [h₁, h₂]
  have hΛA : ∀ᵐ t ∂μT, ∀ η : PParabolic.FunctionSpaces.DirichletSpace
      hn p D.geometry.1 D.geometry.2.2.1,
      Λ A t η = ∫ x, inner ℝ (PParabolic.Equation.pFlux p (Gv (x, t)))
        (η.gradientLp x) ∂μD := by
    filter_upwards [hΛ A, hAsections] with t ht hs
    intro η
    calc
      Λ A t η = ∫ x, inner ℝ (A (x, t)) (η.gradientLp x) ∂μD := (ht η).2
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hs] with x hx
        rw [hx]
  have hΛB : ∀ᵐ t ∂μT, ∀ η : PParabolic.FunctionSpaces.DirichletSpace
      hn p D.geometry.1 D.geometry.2.2.1,
      Λ B t η = ∫ x, inner ℝ (PParabolic.Equation.pFlux p (Gu (x, t)))
        (η.gradientLp x) ∂μD := by
    filter_upwards [hΛ B, hBsections] with t ht hs
    intro η
    calc
      Λ B t η = ∫ x, inner ℝ (B (x, t)) (η.gradientLp x) ∂μD := (ht η).2
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hs] with x hx
        rw [hx]
  have hderivAE : ∀ᵐ t ∂μT,
      d t = (Λ A) t - (2 : ℝ) • (Λ B) t := by
    filter_upwards [heq, hΛA, hΛB] with t ht hAeq hBeq
    ext η
    change d t η = (Λ A) t η - 2 * (Λ B) t η
    have he := ht η
    rw [hAeq η, hBeq η]
    linarith [he.2.2]
  have hRhs : (Λ A - (2 : ℝ) • Λ B) =ᵐ[μT]
      fun t => (Λ A) t - (2 : ℝ) • (Λ B) t := by
    filter_upwards [Lp.coeFn_sub (Λ A) ((2 : ℝ) • Λ B),
      Lp.coeFn_smul (2 : ℝ) (Λ B)] with t hsub hsm
    calc
      (Λ A - (2 : ℝ) • Λ B) t = (Λ A) t - ((2 : ℝ) • Λ B) t := hsub
      _ = (Λ A) t - (2 : ℝ) • (Λ B) t := by
        congr 1
  have hdEq : d = Λ A - (2 : ℝ) • Λ B := by
    apply Lp.ext
    filter_upwards [hderivAE, hRhs] with t hderiv hflux
    calc
      d t = (Λ A) t - (2 : ℝ) • (Λ B) t := hderiv
      _ = (Λ A - (2 : ℝ) • Λ B) t := hflux.symm
  have hΛA_norm : ‖Λ A‖ ≤ ‖A‖ := by
    calc
      ‖Λ A‖ ≤ ‖Λ‖ * ‖A‖ := Λ.le_opNorm A
      _ ≤ 1 * ‖A‖ := mul_le_mul_of_nonneg_right hΛnorm (norm_nonneg _)
      _ = ‖A‖ := by ring
  have hΛB_norm : ‖Λ B‖ ≤ ‖B‖ := by
    calc
      ‖Λ B‖ ≤ ‖Λ‖ * ‖B‖ := Λ.le_opNorm B
      _ ≤ 1 * ‖B‖ := mul_le_mul_of_nonneg_right hΛnorm (norm_nonneg _)
      _ = ‖B‖ := by ring
  have hdNorm : ‖d‖ ≤ ‖A‖ + 2 * ‖B‖ := by
    rw [hdEq]
    calc
      ‖Λ A - (2 : ℝ) • Λ B‖ ≤ ‖Λ A‖ + ‖(2 : ℝ) • Λ B‖ := norm_sub_le _ _
      _ = ‖Λ A‖ + 2 * ‖Λ B‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ ‖A‖ + 2 * ‖B‖ := add_le_add hΛA_norm (mul_le_mul_of_nonneg_left
        hΛB_norm (by norm_num))
  have hqpos : 0 < p.conjugate := p.real_holder_conjugate.symm.pos
  have hholder : Real.HolderConjugate p.conjugate p.val :=
    p.real_holder_conjugate.symm
  have hsum :
      (‖A‖ + 2 * ‖B‖) ^ p.conjugate ≤
        2 ^ (p.conjugate - 1) *
          (‖A‖ ^ p.conjugate + (2 * ‖B‖) ^ p.conjugate) := by
    exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow
      (⟨‖A‖, norm_nonneg _⟩ : NNReal)
      (⟨2 * ‖B‖, by positivity⟩ : NNReal) hholder.lt.le
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _)] at hsum
  have hdualEstimate :
      ‖d‖ ^ p.conjugate ≤
        2 ^ (p.conjugate - 1) *
          (‖A‖ ^ p.conjugate + 2 ^ p.conjugate * ‖B‖ ^ p.conjugate) := by
    calc
      ‖d‖ ^ p.conjugate ≤ (‖A‖ + 2 * ‖B‖) ^ p.conjugate :=
        Real.rpow_le_rpow (norm_nonneg _) hdNorm hqpos.le
      _ ≤ _ := hsum
  have hAenergy := PParabolic.Equation.Internal.norm_pFluxLp_rpow_conjugate_eq_integral p Gv hGv
  have hBenergy := PParabolic.Equation.Internal.norm_pFluxLp_rpow_conjugate_eq_integral p Gu hGu
  have hGenergy :
      (∫ q, ‖Gv q‖ ^ p.val ∂μQ) ≤
        backwardGradientEnergyConstant p *
          (‖h‖ ^ 2 + ∫ q, ‖Gu q‖ ^ p.val ∂μQ) := by
    exact hGradBound
  have hIgv : 0 ≤ ∫ q, ‖Gv q‖ ^ p.val ∂μQ :=
    integral_nonneg fun _ => by positivity
  have hIgu : 0 ≤ ∫ q, ‖Gu q‖ ^ p.val ∂μQ :=
    integral_nonneg fun _ => by positivity
  have hq2 : 1 ≤ (2 : ℝ) ^ p.conjugate :=
    Real.one_le_rpow (by norm_num) hqpos.le
  let C_g := backwardGradientEnergyConstant p
  let C₀ := (2 : ℝ) ^ (p.conjugate - 1)
  let C₁ := C₀ * (2 : ℝ) ^ p.conjugate
  let C_p := backwardDerivativeEnergyConstant p
  have hC₀ : 0 < C₀ := by
    dsimp [C₀]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hC₁ : 0 < C₁ := by
    dsimp [C₁]
    exact mul_pos hC₀ (Real.rpow_pos_of_pos (by norm_num) _)
  have hCgOne : 1 ≤ C_g := by
    dsimp [C_g, backwardGradientEnergyConstant]
    exact le_max_left _ _
  have hCgPos : 0 < C_g := lt_of_lt_of_le zero_lt_one hCgOne
  have hCpEq : C_p = C₁ * (C_g + 1) := by
    dsimp [C_p, backwardDerivativeEnergyConstant, backwardGradientEnergyConstant,
      C_g, C₁, C₀]
  have hC₀one : 1 ≤ C₀ := by
    dsimp [C₀]
    exact Real.one_le_rpow (by norm_num) (sub_nonneg.mpr hholder.lt.le)
  have hCfactorOne : 1 ≤ (2 : ℝ) ^ p.conjugate :=
    Real.one_le_rpow (by norm_num) hqpos.le
  have hC₁one : 1 ≤ C₁ := by
    dsimp [C₁]
    nlinarith
  have hGradCoeff : C_g ≤ C₁ * (C_g + 1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hC₁one) (le_of_lt hCgPos)]
  have hEnergyNonneg : 0 ≤ ‖h‖ ^ 2 +
      ∫ q, ‖Gu q‖ ^ p.val ∂μQ := add_nonneg (sq_nonneg _) hIgu
  refine ⟨?_, ?_⟩
  rw [hAenergy, hBenergy] at hdualEstimate
  have hsumEnergy :
      ∫ q, ‖Gv q‖ ^ p.val ∂μQ +
        (2 : ℝ) ^ p.conjugate * ∫ q, ‖Gu q‖ ^ p.val ∂μQ ≤
      (2 : ℝ) ^ p.conjugate *
        (∫ q, ‖Gv q‖ ^ p.val ∂μQ + ∫ q, ‖Gu q‖ ^ p.val ∂μQ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hq2) hIgv]
  have hsumGrad :
      (∫ q, ‖Gv q‖ ^ p.val ∂μQ + ∫ q, ‖Gu q‖ ^ p.val ∂μQ) ≤
        (C_g + 1) * (‖h‖ ^ 2 + ∫ q, ‖Gu q‖ ^ p.val ∂μQ) := by
    have hbase : ∫ q, ‖Gu q‖ ^ p.val ∂μQ ≤
        ‖h‖ ^ 2 + ∫ q, ‖Gu q‖ ^ p.val ∂μQ := by
      linarith [sq_nonneg ‖h‖]
    calc
      _ ≤ C_g * (‖h‖ ^ 2 + ∫ q, ‖Gu q‖ ^ p.val ∂μQ) +
          (‖h‖ ^ 2 + ∫ q, ‖Gu q‖ ^ p.val ∂μQ) := add_le_add hGenergy hbase
      _ = _ := by ring
  calc
    ‖d‖ ^ p.conjugate ≤
        C₀ * (∫ q, ‖Gv q‖ ^ p.val ∂μQ +
          (2 : ℝ) ^ p.conjugate * ∫ q, ‖Gu q‖ ^ p.val ∂μQ) := by
      dsimp [C₀] at hdualEstimate ⊢
      linarith [hdualEstimate]
    _ ≤ C₀ * (2 : ℝ) ^ p.conjugate *
        (∫ q, ‖Gv q‖ ^ p.val ∂μQ + ∫ q, ‖Gu q‖ ^ p.val ∂μQ) := by
      calc
        _ ≤ C₀ * ((2 : ℝ) ^ p.conjugate *
            (∫ q, ‖Gv q‖ ^ p.val ∂μQ + ∫ q, ‖Gu q‖ ^ p.val ∂μQ)) :=
          mul_le_mul_of_nonneg_left hsumEnergy (le_of_lt hC₀)
        _ = _ := by ring
    _ ≤ C₁ * (C_g + 1) *
        (‖h‖ ^ 2 + ∫ q, ‖Gu q‖ ^ p.val ∂μQ) := by
      dsimp [C₁]
      calc
        _ = (C₀ * (2 : ℝ) ^ p.conjugate) *
            (∫ q, ‖Gv q‖ ^ p.val ∂μQ + ∫ q, ‖Gu q‖ ^ p.val ∂μQ) := by ring
        _ ≤ (C₀ * (2 : ℝ) ^ p.conjugate) *
            ((C_g + 1) * (‖h‖ ^ 2 + ∫ q, ‖Gu q‖ ^ p.val ∂μQ)) :=
          mul_le_mul_of_nonneg_left hsumGrad (by positivity)
        _ = _ := by ring
    _ = C_p * (‖h‖ ^ 2 + ∫ q, ‖Gu q‖ ^ p.val ∂μQ) := by
      rw [← hCpEq]
  · calc
      (∫ q, ‖Gv q‖ ^ p.val ∂μQ) ≤
          C_g * (‖h‖ ^ 2 + ∫ q, ‖Gu q‖ ^ p.val ∂μQ) := hGradBound
      _ ≤ C₁ * (C_g + 1) *
          (‖h‖ ^ 2 + ∫ q, ‖Gu q‖ ^ p.val ∂μQ) :=
        mul_le_mul_of_nonneg_right hGradCoeff hEnergyNonneg
      _ = C_p * (‖h‖ ^ 2 + ∫ q, ‖Gu q‖ ^ p.val ∂μQ) := by
        rw [← hCpEq]

end PParabolic.Existence.Internal.Replacement
