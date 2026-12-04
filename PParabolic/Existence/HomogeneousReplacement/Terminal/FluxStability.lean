/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Terminal.JointFields
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
public import PParabolic.Equation.Weak.Testing.GradientProductDuality
import PParabolic.Comparison.DifferenceEnergy.ReactionFree
import PParabolic.Equation.Operator.ShiftedCoercivity
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives

/-! Uniqueness of terminal flux solutions for fixed data and energy stability under changes in the forcing flux. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace PParabolic.Existence.Internal.Replacement

private theorem ae_eq_prod_of_ae_sections
    {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β}
    [SFinite μ] [SFinite ν] {f g : α × β → E}
    (hf : AEStronglyMeasurable f (μ.prod ν))
    (hg : AEStronglyMeasurable g (μ.prod ν))
    (h : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, f (x, y) = g (x, y)) :
    f =ᵐ[μ.prod ν] g := by
  have hm : MeasurableSet {z | hf.mk f z = hg.mk g z} :=
    hf.stronglyMeasurable_mk.measurableSet_eq_fun hg.stronglyMeasurable_mk
  have hfe : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, hf.mk f (x, y) = f (x, y) := by
    filter_upwards [Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae
        hf.ae_eq_mk)] with y hy
    filter_upwards [hy] with x hx
    simpa only [Prod.swap_prod_mk] using hx.symm
  have hge : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, hg.mk g (x, y) = g (x, y) := by
    filter_upwards [Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae
        hg.ae_eq_mk)] with y hy
    filter_upwards [hy] with x hx
    simpa only [Prod.swap_prod_mk] using hx.symm
  have hh : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, hf.mk f (x, y) = hg.mk g (x, y) := by
    filter_upwards [h, hfe, hge] with y hy hfy hgy
    filter_upwards [hy, hfy, hgy] with x hx hfx hgx
    exact hfx.trans (hx.trans hgx.symm)
  have hmk : hf.mk f =ᵐ[μ.prod ν] hg.mk g :=
    (MeasureTheory.Measure.ae_prod_iff_ae_ae hm).2 ((MeasureTheory.Measure.ae_ae_comm hm).2 hh)
  exact hf.ae_eq_mk.trans (hmk.trans hg.ae_eq_mk.symm)

-- The explicit tuple signature timed out at the default during elaboration;
-- this theorem uses 400,000 heartbeats, within the brief's stated ceiling.
set_option maxHeartbeats 400000
/-- Any two forward flux tuples with the same source and initial trace coincide, including their
actual joint value and gradient representatives almost everywhere. -/
theorem terminal_flux_solution_eq_of_same_data
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b τ : ℝ) (hbt : b < τ)
    (F : Lp (PParabolic.HilbertVec n) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ))
    (h : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (W₁ W₂ : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ)
    (z₁ z₂ : Lp
      (PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (d₁ d₂ : Lp
      (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p D.geometry.1 D.geometry.2.2.1)
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (U₁ U₂ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ → ℝ)
    (G₁ G₂ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.HilbertVec n)
    (hforward₁ : PParabolic.Existence.Internal.Replacement.IsForwardFluxSolution hn p hp2 D b τ hbt F h W₁ z₁ d₁)
    (hforward₂ : PParabolic.Existence.Internal.Replacement.IsForwardFluxSolution hn p hp2 D b τ hbt F h W₂ z₂ d₂)
    (hjoint₁ : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives
      hn p D.geometry.1 D.geometry.2.2.1 W₁ (fun t => z₁ t) U₁ G₁)
    (hjoint₂ : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives
      hn p D.geometry.1 D.geometry.2.2.1 W₂ (fun t => z₂ t) U₂ G₂) :
    W₁ = W₂ ∧ z₁ = z₂ ∧ d₁ = d₂ ∧
      U₁ =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ] U₂ ∧
      G₁ =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ] G₂ := by
  classical
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b τ
  let μD := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let μQ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ
  let E := PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1
  let Γ := PParabolic.Equation.Internal.timeSliceGradientMap hn p D.geometry.1 D.geometry.2.2.1 b τ
  let Λ := PParabolic.Equation.Internal.fluxFunctionalMap hn p D.geometry.1 D.geometry.2.2.1 b τ
  let A₁ := PParabolic.Equation.Internal.pFluxLp p (Γ z₁)
  let A₂ := PParabolic.Equation.Internal.pFluxLp p (Γ z₂)
  let A := A₁ - A₂
  let Z := z₁ - z₂
  let s := PParabolic.FunctionSpaces.Evolution.initialTime hbt
  rcases hforward₁ with ⟨hvalue₁, hderiv₁, hinitial₁, hflux₁⟩
  rcases hforward₂ with ⟨hvalue₂, hderiv₂, hinitial₂, hflux₂⟩
  have hshared₁ : (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
      (PParabolic.old_energy_exponent_bridge hn hp2) (z₁ t)) =ᵐ[μ] W₁.interior := by
    exact hvalue₁
  have hshared₂ : (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
      (PParabolic.old_energy_exponent_bridge hn hp2) (z₂ t)) =ᵐ[μ] W₂.interior := by
    exact hvalue₂
  have henergy := PParabolic.Comparison.Internal.reaction_free_difference_energy_identity hn hp2 D hbt
    (hz₁ := Lp.memLp z₁) (hz₂ := Lp.memLp z₂)
    (hd₁ := Lp.memLp d₁) (hd₂ := Lp.memLp d₂)
    hshared₁ hshared₂ hderiv₁ hderiv₂
  have hjointOutput₁ := PParabolic.Existence.Internal.Replacement.exists_forward_flux_joint_fields
    hn p hp2 D b τ hbt F h W₁ z₁ d₁ hvalue₁ hderiv₁ hinitial₁ hflux₁
  have hjointOutput₂ := PParabolic.Existence.Internal.Replacement.exists_forward_flux_joint_fields
    hn p hp2 D b τ hbt F h W₂ z₂ d₂ hvalue₂ hderiv₂ hinitial₂ hflux₂
  rcases hjointOutput₁ with ⟨_, Ubar₁, Gbar₁, hjbar₁, _, _, hequation₁⟩
  rcases hjointOutput₂ with ⟨_, Ubar₂, Gbar₂, hjbar₂, _, _, hequation₂⟩
  rcases hjbar₁ with ⟨_, _, hsectionsbar₁⟩
  rcases hjbar₂ with ⟨_, _, hsectionsbar₂⟩
  have hZsections : ∀ᵐ t ∂μ, Z t = z₁ t - z₂ t := by
    filter_upwards [Lp.coeFn_sub z₁ z₂] with t ht
    exact ht
  let K : PParabolic.FunctionSpaces.Evolution.Time b τ → ℝ := fun t =>
    ∫ x, inner ℝ (PParabolic.Equation.pFlux p (Gbar₁ (x, t)) -
      PParabolic.Equation.pFlux p (Gbar₂ (x, t))) ((Z t).gradientLp x) ∂μD
  have hdualAE : (fun t => (d₁ t - d₂ t) (z₁ t - z₂ t)) =ᵐ[μ]
      fun t => -K t := by
    filter_upwards [hequation₁, hequation₂, hZsections] with t heq₁ heq₂ hZ
    have h1 := heq₁ (Z t)
    have h2 := heq₂ (Z t)
    have hI₁ := h1.2.1
    have hI₂ := h2.2.1
    have hEq : d₁ t (Z t) - d₂ t (Z t) =
        -((∫ x, inner ℝ (PParabolic.Equation.pFlux p (Gbar₁ (x, t)))
              ((Z t).gradientLp x) ∂μD) -
          (∫ x, inner ℝ (PParabolic.Equation.pFlux p (Gbar₂ (x, t)))
              ((Z t).gradientLp x) ∂μD)) := by
      linarith only [h1.2.2, h2.2.2]
    have hIntegralDiff :
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p (Gbar₁ (x, t)) -
            PParabolic.Equation.pFlux p (Gbar₂ (x, t))) ((Z t).gradientLp x) ∂μD) =
          (∫ x, inner ℝ (PParabolic.Equation.pFlux p (Gbar₁ (x, t)))
              ((Z t).gradientLp x) ∂μD) -
            (∫ x, inner ℝ (PParabolic.Equation.pFlux p (Gbar₂ (x, t)))
              ((Z t).gradientLp x) ∂μD) := by
      calc
        _ = ∫ x, (inner ℝ (PParabolic.Equation.pFlux p (Gbar₁ (x, t)))
              ((Z t).gradientLp x) -
            inner ℝ (PParabolic.Equation.pFlux p (Gbar₂ (x, t)))
              ((Z t).gradientLp x)) ∂μD := by
          apply integral_congr_ae
          filter_upwards [] with x
          simp only [inner_sub_left]
        _ = _ := integral_sub hI₁ hI₂
    change d₁ t (z₁ t - z₂ t) - d₂ t (z₁ t - z₂ t) = -K t
    rw [← hZ]
    dsimp [K]
    calc
      _ = -((∫ x, inner ℝ (PParabolic.Equation.pFlux p (Gbar₁ (x, t)))
              ((Z t).gradientLp x) ∂μD) -
          (∫ x, inner ℝ (PParabolic.Equation.pFlux p (Gbar₂ (x, t)))
              ((Z t).gradientLp x) ∂μD)) := hEq
      _ = _ := by rw [hIntegralDiff]
  have hKInt : Integrable K μ := by
    have hneg : Integrable (fun t => -K t) μ := henergy.1.congr hdualAE
    have hpos : Integrable (fun t => -(-K t)) μ := by
      change Integrable (-fun t => -K t) μ
      exact hneg.neg
    simpa only [neg_neg] using hpos
  have hgradLower : ∀ᵐ t ∂μ,
      PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p * ‖Z t‖ ^ p.val ≤ K t := by
    filter_upwards [hequation₁, hequation₂, hsectionsbar₁, hsectionsbar₂,
      hZsections] with t heq₁ heq₂ hsections₁ hsections₂ hZ
    let v : E := Z t
    have htest : (v.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μD]
        fun x => (z₁ t).gradientLp x - (z₂ t).gradientLp x := by
      change (Z t).gradientLp =ᵐ[μD] _
      rw [hZ, PParabolic.FunctionSpaces.DirichletSpace.gradientLp_sub]
      exact Lp.coeFn_sub _ _
    have hpoint : ∀ᵐ x ∂μD,
        PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p *
          ‖v.gradientLp x‖ ^ p.val ≤
        inner ℝ (PParabolic.Equation.pFlux p ((z₁ t).gradientLp x) -
          PParabolic.Equation.pFlux p ((z₂ t).gradientLp x)) (v.gradientLp x) := by
      filter_upwards [htest] with x htestx
      have hmono := PParabolic.Equation.Internal.Replacement.pFlux_uniform_monotonicity
        p hp2 ((z₁ t).gradientLp x) ((z₂ t).gradientLp x)
      rw [htestx]
      exact hmono
    have hfluxSections : (fun x => PParabolic.Equation.pFlux p (Gbar₁ (x, t)) -
        PParabolic.Equation.pFlux p (Gbar₂ (x, t))) =ᵐ[μD]
        fun x => PParabolic.Equation.pFlux p ((z₁ t).gradientLp x) -
          PParabolic.Equation.pFlux p ((z₂ t).gradientLp x) := by
      filter_upwards [hsections₁.2, hsections₂.2] with x hx₁ hx₂
      rw [hx₁, hx₂]
    have hrightInt : Integrable (fun x => inner ℝ
        (PParabolic.Equation.pFlux p ((z₁ t).gradientLp x) -
          PParabolic.Equation.pFlux p ((z₂ t).gradientLp x)) (v.gradientLp x)) μD := by
      have hi₁ := (heq₁ v).2.1
      have hi₂ := (heq₂ v).2.1
      apply (hi₁.sub hi₂).congr
      filter_upwards [hfluxSections] with x hx
      simp only [Pi.sub_apply]
      calc
        _ = inner ℝ (PParabolic.Equation.pFlux p (Gbar₁ (x, t)) -
            PParabolic.Equation.pFlux p (Gbar₂ (x, t))) (v.gradientLp x) := by
          rw [← inner_sub_left]
        _ = _ := by rw [hx]
    have hnormInt := PParabolic.Analysis.Internal.lp_norm_rpow_integral p v.gradientLp
    have hnormv := PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient v
    have hmonoInt := integral_mono_ae
      ((PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p
        (Lp.memLp v.gradientLp)).const_mul
          (PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p))
      hrightInt hpoint
    calc
      PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p * ‖Z t‖ ^ p.val =
          PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p *
            ‖v.gradientLp‖ ^ p.val := by rw [hnormv]
      _ = PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p *
          ∫ x, ‖v.gradientLp x‖ ^ p.val ∂μD := by rw [hnormInt]
      _ = ∫ x, PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p *
          ‖v.gradientLp x‖ ^ p.val ∂μD := by rw [integral_const_mul]
      _ ≤ ∫ x, inner ℝ
          (PParabolic.Equation.pFlux p ((z₁ t).gradientLp x) -
            PParabolic.Equation.pFlux p ((z₂ t).gradientLp x)) (v.gradientLp x) ∂μD := hmonoInt
      _ = K t := by
        dsimp [K]
        apply integral_congr_ae
        filter_upwards [hfluxSections] with x hx
        change inner ℝ (PParabolic.Equation.pFlux p ((z₁ t).gradientLp x) -
          PParabolic.Equation.pFlux p ((z₂ t).gradientLp x)) (v.gradientLp x) =
            inner ℝ (PParabolic.Equation.pFlux p (Gbar₁ (x, t)) -
              PParabolic.Equation.pFlux p (Gbar₂ (x, t))) (v.gradientLp x)
        rw [← hx]
  have hκ : 0 < PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p :=
    PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant_pos p
  have hfluxLowerIntegral :
      PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p * ‖Z‖ ^ p.val ≤
        ∫ t, K t ∂μ := by
    have hzPow : Integrable (fun t => ‖Z t‖ ^ p.val) μ := by
      simpa only [p.q_toReal] using
        (Lp.memLp Z).integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
    have hmono := integral_mono_ae
      (hzPow.const_mul (PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p))
      hKInt hgradLower
    calc
      PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p * ‖Z‖ ^ p.val =
          PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p *
            ∫ t, ‖Z t‖ ^ p.val ∂μ := by
          rw [PParabolic.Analysis.Internal.lp_norm_rpow_integral p Z]
      _ = ∫ t, PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p *
          ‖Z t‖ ^ p.val ∂μ := by rw [integral_const_mul]
      _ ≤ ∫ t, K t ∂μ := hmono
  have hfluxNonneg : 0 ≤ ∫ t, K t ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hgradLower] with t ht
    exact le_trans (mul_nonneg hκ.le (Real.rpow_nonneg (norm_nonneg (Z t)) _)) ht
  have hinitialZero : (W₁ - W₂) s = 0 := by
    simp [s, hinitial₁, hinitial₂]
  have hterminalEnergy := henergy.2 s
    (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) (by
      simp [s]
      exact hbt.le)
  have hterminalPair :
      (∫ t, (d₁ t - d₂ t) (z₁ t - z₂ t)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s
          (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) =
      -∫ t, K t
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s
          (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) := by
    have hμslice : PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s
        (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) ≤ μ := by
      dsimp [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure, μ]
      exact Measure.restrict_le_self
    calc
      _ = ∫ t, -K t
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s
            (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) := by
        apply integral_congr_ae
        exact hdualAE.filter_mono (ae_mono hμslice)
      _ = _ := integral_neg _
  have hterminalFluxNonneg : 0 ≤
      ∫ t, K t
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s
          (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) := by
    apply integral_nonneg_of_ae
    have hμslice : PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s
        (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) ≤ μ := by
      dsimp [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure, μ]
      exact Measure.restrict_le_self
    filter_upwards [hgradLower.filter_mono (ae_mono hμslice)] with t ht
    exact le_trans (mul_nonneg hκ.le (Real.rpow_nonneg (norm_nonneg (Z t)) _)) ht
  have hterminalNormZero :
      ‖(W₁ - W₂) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)‖ = 0 := by
    have hnormSq : (1 / 2 : ℝ) *
        ‖(W₁ - W₂) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)‖ ^ 2 =
        -∫ t, K t
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s
            (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) := by
      rw [hinitialZero] at hterminalEnergy
      rw [norm_zero, hterminalPair] at hterminalEnergy
      linarith only [hterminalEnergy]
    have hnonneg : 0 ≤ (1 / 2 : ℝ) *
        ‖(W₁ - W₂) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)‖ ^ 2 := by positivity
    have hnonpos : (1 / 2 : ℝ) *
        ‖(W₁ - W₂) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)‖ ^ 2 ≤ 0 := by
      rw [hnormSq]
      linarith only [hterminalFluxNonneg]
    have hsq : ‖(W₁ - W₂) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)‖ ^ 2 = 0 := by
      nlinarith only [hnonneg, hnonpos]
    nlinarith only [hsq, sq_nonneg ‖(W₁ - W₂)
      (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)‖]
  have hterminalFluxZero :
      ∫ t, K t
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s
          (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = 0 := by
    have henergyZero :
        (1 / 2 : ℝ) * ‖(W₁ - W₂)
          (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)‖ ^ 2 = 0 := by
      rw [hterminalNormZero]
      norm_num
    rw [hinitialZero, norm_zero, hterminalPair] at hterminalEnergy
    have hE : (1 / 2 : ℝ) * ‖(W₁ - W₂)
        (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)‖ ^ 2 =
        -∫ t, K t
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s
            (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) := by
      linarith only [hterminalEnergy]
    linarith only [henergyZero, hE]
  have htimeSliceUniv :
      PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s
        (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = Set.univ := by
    ext t
    simp only [PParabolic.FunctionSpaces.Internal.Evolution.timeSlice,
      Set.mem_ofPred_eq, Set.mem_univ,
      PParabolic.FunctionSpaces.Internal.Evolution.terminalTime_val]
    constructor
    · intro _
      trivial
    · intro _
      exact ⟨t.property.1, t.property.2.le⟩
  have hterminalFluxZero' : ∫ t, K t ∂μ = 0 := by
    have heq : PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s
        (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = μ := by
      unfold PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
      rw [htimeSliceUniv, Measure.restrict_univ]
    rw [← heq]
    exact hterminalFluxZero
  have hZnormZero : ‖Z‖ = 0 := by
    have h := hfluxLowerIntegral
    rw [hterminalFluxZero'] at h
    have hpow : ‖Z‖ ^ p.val = 0 := by
      exact (mul_eq_zero.mp (le_antisymm h (by positivity))).resolve_left hκ.ne'
    have hp0 : 0 < p.val := lt_trans (by norm_num : (0 : ℝ) < 2) hp2
    exact (Real.rpow_eq_zero (norm_nonneg Z) (ne_of_gt hp0)).mp hpow
  have hZzero : Z = 0 := norm_eq_zero.mp hZnormZero
  have hzEq : z₁ = z₂ := by
    dsimp [Z] at hZzero
    exact sub_eq_zero.mp hZzero
  have hpathAt : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b τ,
      ‖(W₁ - W₂) t‖ = 0 := by
    intro t
    have hst : s.val ≤ t.val := by
      change b ≤ t.val
      exact t.property.1
    have hEnergy_t := henergy.2 s t hst
    have hμslice : PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t ≤ μ := by
      dsimp [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure, μ]
      exact Measure.restrict_le_self
    have hpairSlice :
        (∫ σ, (d₁ σ - d₂ σ) (z₁ σ - z₂ σ)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) =
        -∫ σ, K σ
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
      calc
        _ = ∫ σ, -K σ
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
          apply integral_congr_ae
          exact hdualAE.filter_mono (ae_mono hμslice)
        _ = _ := integral_neg _
    have hstart : (W₁ - W₂) s = 0 := hinitialZero
    have henergy_eq :
        (1 / 2 : ℝ) * ‖(W₁ - W₂) t‖ ^ 2 =
          -∫ σ, K σ
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
      rw [hstart, norm_zero, hpairSlice] at hEnergy_t
      linarith only [hEnergy_t]
    have hfluxSliceNonneg : 0 ≤
        ∫ σ, K σ
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
      apply integral_nonneg_of_ae
      filter_upwards [hgradLower.filter_mono (ae_mono hμslice)] with σ hσ
      exact le_trans (mul_nonneg hκ.le (Real.rpow_nonneg (norm_nonneg (Z σ)) _)) hσ
    have hsq : ‖(W₁ - W₂) t‖ ^ 2 = 0 := by
      nlinarith only [henergy_eq, hfluxSliceNonneg, sq_nonneg ‖(W₁ - W₂) t‖]
    nlinarith only [hsq, sq_nonneg ‖(W₁ - W₂) t‖]
  have hW : W₁ = W₂ := by
    apply ContinuousMap.ext
    intro t
    have ht0 : (W₁ - W₂) t = 0 := norm_eq_zero.mp (hpathAt t)
    exact sub_eq_zero.mp ht0
  have hAeq : A₁ = A₂ := by
    apply congrArg (PParabolic.Equation.Internal.pFluxLp p)
    exact congrArg Γ hzEq
  have hdEq : d₁ = d₂ := by
    calc
      d₁ = Λ F - Λ A₁ := hflux₁
      _ = Λ F - Λ A₂ := by rw [hAeq]
      _ = d₂ := hflux₂.symm
  rcases hjoint₁ with ⟨hUmeas₁, hGmeas₁, hsections₁⟩
  rcases hjoint₂ with ⟨hUmeas₂, hGmeas₂, hsections₂⟩
  have hUsections : ∀ᵐ t ∂μ,
      (fun x => U₁ (x, t)) =ᵐ[μD] fun x => U₂ (x, t) := by
    filter_upwards [hsections₁, hsections₂] with t ht₁ ht₂
    have hWt : W₁.interior t = W₂.interior t := by
      exact congrArg (fun f : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ =>
        f (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) hW
    have hmiddle : (fun x => W₁.interior t x) =ᵐ[μD]
        fun x => W₂.interior t x := by
      filter_upwards [] with x
      exact congrArg (fun q : PParabolic.FunctionSpaces.ValueLp D.carrier => q x) hWt
    exact ht₁.1.trans (hmiddle.trans ht₂.1.symm)
  have hzAE : (fun t => z₁ t) =ᵐ[μ] fun t => z₂ t := Lp.ext_iff.mp hzEq
  have hGsections : ∀ᵐ t ∂μ,
      (fun x => G₁ (x, t)) =ᵐ[μD] fun x => G₂ (x, t) := by
    filter_upwards [hsections₁, hsections₂, hzAE] with t ht₁ ht₂ hzt
    have hgrad : (z₁ t).gradientLp =ᵐ[μD] (z₂ t).gradientLp :=
      Lp.ext_iff.mp (congrArg (fun q : E => q.gradientLp) hzt)
    exact ht₁.2.trans (hgrad.trans ht₂.2.symm)
  have hUeq : U₁ =ᵐ[μQ] U₂ :=
    ae_eq_prod_of_ae_sections hUmeas₁ hUmeas₂ hUsections
  have hGeq : G₁ =ᵐ[μQ] G₂ :=
    ae_eq_prod_of_ae_sections hGmeas₁ hGmeas₂ hGsections
  exact ⟨hW, hzEq, hdEq, hUeq, hGeq⟩
set_option maxHeartbeats 200000

set_option maxHeartbeats 600000

/-- Uniform stability for two already-produced forward flux tuples with the same initial trace. The
constant is fixed from `p` before the dimension, domain, interval, trace. -/
theorem sq_path_sub_add_rpow_profile_sub_le_flux_error (p : PParabolic.Exponent)
    (hp2 : 2 < p.val) :
    ∃ C_p : ℝ, 0 < C_p ∧
    ∀ {n : ℕ} (hn : 2 ≤ n)
      (D : PParabolic.GeneralReference.ReferenceDomain n)
      {b τ : ℝ} (hbt : b < τ)
      (h : PParabolic.FunctionSpaces.ValueLp D.carrier)
      (F₁ F₂ : Lp (PParabolic.HilbertVec n) p.dual.q
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ))
      (W₁ W₂ : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ)
      (z₁ z₂ : Lp
        (PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
        p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
      (d₁ d₂ : PParabolic.FunctionSpaces.Evolution.Time b τ →
        PParabolic.FunctionSpaces.Evolution.DirichletDual hn p D.geometry.1 D.geometry.2.2.1),
      (MemLp d₁ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ) ∧
        (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
          (PParabolic.old_energy_exponent_bridge hn hp2) (z₁ t)) =ᵐ[
            PParabolic.FunctionSpaces.Evolution.timeMeasure b τ] W₁.interior ∧
        PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
          hn p D.geometry.1 D.geometry.2.2.1
          (PParabolic.old_energy_exponent_bridge hn hp2) W₁ d₁ ∧
        W₁ (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = h ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b τ,
          ∀ η : PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1,
            d₁ t η =
              (PParabolic.Equation.Internal.fluxFunctionalMap hn p D.geometry.1 D.geometry.2.2.1 b τ F₁) t η -
              (PParabolic.Equation.Internal.fluxFunctionalMap hn p D.geometry.1 D.geometry.2.2.1 b τ
                (PParabolic.Equation.Internal.pFluxLp p
                  (PParabolic.Equation.Internal.timeSliceGradientMap hn p D.geometry.1 D.geometry.2.2.1 b τ z₁))) t η)) →
      (MemLp d₂ p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ) ∧
        (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
          (PParabolic.old_energy_exponent_bridge hn hp2) (z₂ t)) =ᵐ[
            PParabolic.FunctionSpaces.Evolution.timeMeasure b τ] W₂.interior ∧
        PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
          hn p D.geometry.1 D.geometry.2.2.1
          (PParabolic.old_energy_exponent_bridge hn hp2) W₂ d₂ ∧
        W₂ (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = h ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b τ,
          ∀ η : PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1,
            d₂ t η =
              (PParabolic.Equation.Internal.fluxFunctionalMap hn p D.geometry.1 D.geometry.2.2.1 b τ F₂) t η -
              (PParabolic.Equation.Internal.fluxFunctionalMap hn p D.geometry.1 D.geometry.2.2.1 b τ
                (PParabolic.Equation.Internal.pFluxLp p
                  (PParabolic.Equation.Internal.timeSliceGradientMap hn p D.geometry.1 D.geometry.2.2.1 b τ z₂))) t η)) →
      ‖W₁ - W₂‖ ^ 2 + ‖z₁ - z₂‖ ^ p.val ≤ C_p * ‖F₁ - F₂‖ ^ p.dual.val := by
  classical
  let κ : ℝ := PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p
  let ε : ℝ := κ / 2
  let K : ℝ := ((p.val * ε) ^ (-p.conjugate / p.val) / p.conjugate)
  let C_p : ℝ := 4 * K + 2 * K / κ
  have hκ : 0 < κ := by
    dsimp [κ]
    exact PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant_pos p
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hK : 0 < K := by
    dsimp [K]
    have hp : 0 < p.val := lt_trans zero_lt_one p.one_lt
    have hq : 0 < p.conjugate := p.real_holder_conjugate.symm.pos
    have hbase : 0 < p.val * (κ / 2) := mul_pos hp (by linarith)
    exact div_pos (Real.rpow_pos_of_pos hbase _) hq
  have hCp : 0 < C_p := by
    dsimp [C_p]
    positivity
  refine ⟨C_p, hCp, ?_⟩
  intro n hn D b τ hbt h F₁ F₂ W₁ W₂ z₁ z₂ d₁ d₂ htuple₁ htuple₂
  rcases htuple₁ with ⟨hd₁, hshared₁, hderiv₁, hinitial₁, hflux₁⟩
  rcases htuple₂ with ⟨hd₂, hshared₂, hderiv₂, hinitial₂, hflux₂⟩
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b τ
  let μQ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ
  let E := PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1
  let Γ := PParabolic.Equation.Internal.timeSliceGradientMap hn p D.geometry.1 D.geometry.2.2.1 b τ
  let Λ := PParabolic.Equation.Internal.fluxFunctionalMap hn p D.geometry.1 D.geometry.2.2.1 b τ
  let G₁ := Γ z₁
  let G₂ := Γ z₂
  let A₁ := PParabolic.Equation.Internal.pFluxLp p G₁
  let A₂ := PParabolic.Equation.Internal.pFluxLp p G₂
  let z := z₁ - z₂
  let F := F₁ - F₂
  let A := A₁ - A₂
  let d := fun t => d₁ t - d₂ t
  let s := PParabolic.FunctionSpaces.Evolution.initialTime hbt
  have hinterface := PParabolic.Equation.Internal.exists_gradient_product_dual_pairings.{0}
    hn p D.geometry.1 D.geometry.2.2.1 hbt
  rcases hinterface with ⟨hgradSections, hgradNorm, _, _, hΛnorm, hΛ⟩
  have henergy := PParabolic.Comparison.Internal.reaction_free_difference_energy_identity hn hp2 D hbt
    (hz₁ := Lp.memLp z₁) (hz₂ := Lp.memLp z₂) (hd₁ := hd₁) (hd₂ := hd₂)
    hshared₁ hshared₂ hderiv₁ hderiv₂
  let _ : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hsourcePair :=
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.bochner_holder_dual_pairing
      μ p.q p.dual.q z (Λ F)
  have hfluxPair :=
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.bochner_holder_dual_pairing
      μ p.q p.dual.q z (Λ A)
  have hΛFnorm : ‖Λ F‖ ≤ ‖F‖ := by
    calc
      ‖Λ F‖ ≤ ‖Λ‖ * ‖F‖ := Λ.le_opNorm F
      _ ≤ 1 * ‖F‖ := mul_le_mul_of_nonneg_right hΛnorm (norm_nonneg _)
      _ = ‖F‖ := by ring
  have hΛFpow : ‖Λ F‖ ^ p.conjugate ≤ ‖F‖ ^ p.conjugate := by
    exact Real.rpow_le_rpow (norm_nonneg _) hΛFnorm (le_of_lt p.real_holder_conjugate.symm.pos)
  have hdualEq : ∀ᵐ t ∂μ, d t (z t) = (Λ F) t (z t) - (Λ A) t (z t) := by
    have hmapF : Λ F = Λ F₁ - Λ F₂ := by
      dsimp [F, Λ]
      exact (PParabolic.Equation.Internal.fluxFunctionalMap hn p D.geometry.1 D.geometry.2.2.1 b τ).map_sub F₁ F₂
    have hmapA : Λ A = Λ A₁ - Λ A₂ := by
      dsimp [A, Λ, A₁, A₂]
      exact (PParabolic.Equation.Internal.fluxFunctionalMap hn p D.geometry.1 D.geometry.2.2.1 b τ).map_sub _ _
    have hmapFae : ∀ᵐ t ∂μ, (Λ F) t = (Λ F₁) t - (Λ F₂) t := by
      filter_upwards [Lp.coeFn_sub (Λ F₁) (Λ F₂)] with t ht
      exact (congrArg (fun q => q t) hmapF).trans ht
    have hmapAae : ∀ᵐ t ∂μ, (Λ A) t = (Λ A₁) t - (Λ A₂) t := by
      filter_upwards [Lp.coeFn_sub (Λ A₁) (Λ A₂)] with t ht
      exact (congrArg (fun q => q t) hmapA).trans ht
    filter_upwards [hflux₁, hflux₂, hmapFae, hmapAae] with t h₁ h₂ hmf hma
    have h₁' : d₁ t (z t) = (Λ F₁) t (z t) - (Λ A₁) t (z t) := by
      simpa [Λ, A₁, G₁, Γ] using h₁ (z t)
    have h₂' : d₂ t (z t) = (Λ F₂) t (z t) - (Λ A₂) t (z t) := by
      simpa [Λ, A₂, G₂, Γ] using h₂ (z t)
    have hmf' : (Λ F) t (z t) = (Λ F₁) t (z t) - (Λ F₂) t (z t) :=
      congrArg (fun q : PParabolic.FunctionSpaces.Evolution.DirichletDual
        hn p D.geometry.1 D.geometry.2.2.1 => q (z t)) hmf
    have hma' : (Λ A) t (z t) = (Λ A₁) t (z t) - (Λ A₂) t (z t) :=
      congrArg (fun q : PParabolic.FunctionSpaces.Evolution.DirichletDual
        hn p D.geometry.1 D.geometry.2.2.1 => q (z t)) hma
    calc
      d t (z t) = d₁ t (z t) - d₂ t (z t) := rfl
      _ = ((Λ F₁) t (z t) - (Λ A₁) t (z t)) -
          ((Λ F₂) t (z t) - (Λ A₂) t (z t)) := by rw [h₁', h₂']
      _ = ((Λ F₁) t (z t) - (Λ F₂) t (z t)) -
          ((Λ A₁) t (z t) - (Λ A₂) t (z t)) := by ring
      _ = (Λ F) t (z t) - (Λ A) t (z t) := by rw [← hmf', ← hma']
  have hgradLower : ∀ᵐ t ∂μ,
      κ * ‖z t‖ ^ p.val ≤ (Λ A) t (z t) := by
    have hΛA := hΛ A
    have hco₁ := PParabolic.Equation.Internal.coeFn_pFluxLp p G₁
    have hco₂ := PParabolic.Equation.Internal.coeFn_pFluxLp p G₂
    have hco₁sec := PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hco₁
    have hco₂sec := PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hco₂
    have hAsec := PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections (Lp.coeFn_sub A₁ A₂)
    have hgrad₁ := hgradSections z₁
    have hgrad₂ := hgradSections z₂
    filter_upwards [hΛA, hco₁sec, hco₂sec, hgrad₁, hgrad₂, hAsec,
      Lp.coeFn_sub z₁ z₂]
      with t ht hco₁t hco₂t hgrad₁t hgrad₂t hAsect hzt
    let v : E := z t
    have htest : (v.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        fun x => (z₁ t).gradientLp x - (z₂ t).gradientLp x := by
      have hv : z t = z₁ t - z₂ t := hzt
      change (z t).gradientLp =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] _
      rw [hv, PParabolic.FunctionSpaces.DirichletSpace.gradientLp_sub]
      exact Lp.coeFn_sub (z₁ t).gradientLp (z₂ t).gradientLp
    have hpoint : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
        κ * ‖v.gradientLp x‖ ^ p.val ≤
          inner ℝ (PParabolic.Equation.pFlux p ((z₁ t).gradientLp x) -
            PParabolic.Equation.pFlux p ((z₂ t).gradientLp x)) (v.gradientLp x) := by
      filter_upwards [htest] with x htestx
      have hmono := PParabolic.Equation.Internal.Replacement.pFlux_uniform_monotonicity
        p hp2 ((z₁ t).gradientLp x) ((z₂ t).gradientLp x)
      rw [htestx]
      exact hmono
    have hsub_t : (fun x => A (x, t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        fun x => PParabolic.Equation.pFlux p ((z₁ t).gradientLp x) -
          PParabolic.Equation.pFlux p ((z₂ t).gradientLp x) := by
      filter_upwards [hAsect, hco₁t, hco₂t, hgrad₁t, hgrad₂t]
        with x hAsub hA₁ hA₂ hG₁ hG₂
      calc
        A (x, t) = A₁ (x, t) - A₂ (x, t) := hAsub
        _ = PParabolic.Equation.pFlux p ((z₁ t).gradientLp x) -
            PParabolic.Equation.pFlux p ((z₂ t).gradientLp x) := by
          rw [hA₁, hA₂, hG₁, hG₂]
    have hrightInt : Integrable (fun x => inner ℝ
        (PParabolic.Equation.pFlux p ((z₁ t).gradientLp x) -
          PParabolic.Equation.pFlux p ((z₂ t).gradientLp x)) (v.gradientLp x))
        (PParabolic.FunctionSpaces.spatialMeasure D.carrier) := by
      have hbase := (ht (z t)).1
      apply hbase.congr
      filter_upwards [hsub_t] with x hx
      exact congrArg (fun w => inner ℝ w (v.gradientLp x)) hx
    have hLambdaEq : (Λ A) t (z t) =
        ∫ x, inner ℝ
          (PParabolic.Equation.pFlux p ((z₁ t).gradientLp x) -
            PParabolic.Equation.pFlux p ((z₂ t).gradientLp x)) (v.gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier := by
      calc
        _ = ∫ x, inner ℝ (A (x, t)) (v.gradientLp x)
            ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier := (ht (z t)).2
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [hsub_t] with x hx
          exact congrArg (fun w => inner ℝ w (v.gradientLp x)) hx
    have hnormInt := PParabolic.Analysis.Internal.lp_norm_rpow_integral p v.gradientLp
    have hnormv := PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient v
    have hmonoInt := integral_mono_ae
      ((PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p
        (Lp.memLp v.gradientLp)).const_mul κ) hrightInt hpoint
    calc
      κ * ‖z t‖ ^ p.val = κ * ‖v.gradientLp‖ ^ p.val := by rw [hnormv]
      _ = κ * ∫ x, ‖v.gradientLp x‖ ^ p.val
          ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier := by rw [hnormInt]
      _ = ∫ x, κ * ‖v.gradientLp x‖ ^ p.val
          ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier := by rw [integral_const_mul]
      _ ≤ ∫ x, inner ℝ
          (PParabolic.Equation.pFlux p ((z₁ t).gradientLp x) -
            PParabolic.Equation.pFlux p ((z₂ t).gradientLp x)) (v.gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier := hmonoInt
      _ = (Λ A) t (z t) := hLambdaEq.symm
  have hzPow : Integrable (fun t => ‖z t‖ ^ p.val) μ := by
    simpa only [p.q_toReal] using
      (Lp.memLp z).integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hyPow : Integrable (fun t => ‖(Λ F) t‖ ^ p.conjugate) μ := by
    simpa only [p.dual.q_toReal, p.dual_val] using
      (Lp.memLp (Λ F)).integrable_norm_rpow p.dual.q_ne_zero p.dual.q_lt_top.ne
  have hfluxLowerIntegral : κ * ‖z‖ ^ p.val ≤ ∫ t, (Λ A) t (z t) ∂μ := by
    have hmono := integral_mono_ae (hzPow.const_mul κ) hfluxPair.1 hgradLower
    calc
      κ * ‖z‖ ^ p.val = κ * ∫ t, ‖z t‖ ^ p.val ∂μ := by
        rw [PParabolic.Analysis.Internal.lp_norm_rpow_integral p z]
      _ = ∫ t, κ * ‖z t‖ ^ p.val ∂μ := by rw [integral_const_mul]
      _ ≤ _ := hmono
  have hYoung (t : PParabolic.FunctionSpaces.Evolution.Time b τ) :
      ‖z t‖ * ‖(Λ F) t‖ ≤ ε * ‖z t‖ ^ p.val + K * ‖(Λ F) t‖ ^ p.conjugate := by
    dsimp [ε, K]
    exact PParabolic.Analysis.Internal.young_epsilon_reciprocal_power
      p.val p.conjugate (κ / 2) ‖z t‖ ‖(Λ F) t‖ p.real_holder_conjugate
      (by linarith) (norm_nonneg _) (norm_nonneg _)
  have hsourceBound {s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b τ}
      (hst : s.val ≤ t.val) :
      ∫ τ', (Λ F) τ' (z τ')
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t ≤
      ε * ‖z‖ ^ p.val + K * ‖F‖ ^ p.conjugate := by
    let μst := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t
    have hμstLe : μst ≤ μ := by
      dsimp [μst, μ]
      unfold PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
      exact Measure.restrict_le_self
    have hpoint : ∀ᵐ τ' ∂μst,
        (Λ F) τ' (z τ') ≤ ε * ‖z τ'‖ ^ p.val + K * ‖(Λ F) τ'‖ ^ p.conjugate := by
      filter_upwards [ae_of_all μst hYoung] with τ' hτ'
      calc
        _ ≤ |(Λ F) τ' (z τ')| := le_abs_self _
        _ ≤ ‖(Λ F) τ'‖ * ‖z τ'‖ := by
          simpa only [Real.norm_eq_abs] using ((Λ F) τ').le_opNorm (z τ')
        _ = ‖z τ'‖ * ‖(Λ F) τ'‖ := by ring
        _ ≤ _ := hτ'
    have hrightInt : Integrable
        (fun τ' => ε * ‖z τ'‖ ^ p.val + K * ‖(Λ F) τ'‖ ^ p.conjugate) μ := by
      exact (hzPow.const_mul ε).add (hyPow.const_mul K)
    have hleftInt := hsourcePair.1
    have hrightSlice := hrightInt.mono_measure hμstLe
    have hleftSlice := hleftInt.mono_measure hμstLe
    have hmonoSlice := integral_mono_ae hleftSlice hrightSlice hpoint
    calc
      _ ≤ ∫ τ', ε * ‖z τ'‖ ^ p.val + K * ‖(Λ F) τ'‖ ^ p.conjugate ∂μst := hmonoSlice
      _ = ε * ∫ τ', ‖z τ'‖ ^ p.val ∂μst +
          K * ∫ τ', ‖(Λ F) τ'‖ ^ p.conjugate ∂μst := by
          rw [integral_add (hzPow.mono_measure hμstLe |>.const_mul ε)
            (hyPow.mono_measure hμstLe |>.const_mul K), integral_const_mul,
            integral_const_mul]
      _ ≤ ε * ∫ τ', ‖z τ'‖ ^ p.val ∂μ +
          K * ∫ τ', ‖(Λ F) τ'‖ ^ p.conjugate ∂μ := by
          have hIz := integral_mono_measure hμstLe
            (ae_of_all μ fun _ => Real.rpow_nonneg (norm_nonneg _) _) hzPow
          have hIy := integral_mono_measure hμstLe
            (ae_of_all μ fun _ => Real.rpow_nonneg (norm_nonneg _) _) hyPow
          exact add_le_add
            (mul_le_mul_of_nonneg_left hIz hε.le)
            (mul_le_mul_of_nonneg_left hIy hK.le)
      _ = ε * ‖z‖ ^ p.val + K * ‖Λ F‖ ^ p.conjugate := by
        have hFnorm : ∫ τ', ‖(Λ F) τ'‖ ^ p.conjugate ∂μ =
            ‖Λ F‖ ^ p.conjugate := by
          simpa only [p.dual_val] using
            (PParabolic.Analysis.Internal.lp_norm_rpow_integral p.dual (Λ F)).symm
        rw [PParabolic.Analysis.Internal.lp_norm_rpow_integral p z, hFnorm]
      _ ≤ _ := by
        calc
          ε * ‖z‖ ^ p.val + K * ‖Λ F‖ ^ p.conjugate =
              K * ‖Λ F‖ ^ p.conjugate + ε * ‖z‖ ^ p.val := by ring
          _ ≤ K * ‖F‖ ^ p.conjugate + ε * ‖z‖ ^ p.val :=
            add_le_add (mul_le_mul_of_nonneg_left hΛFpow hK.le) le_rfl
          _ = ε * ‖z‖ ^ p.val + K * ‖F‖ ^ p.conjugate := by ring
  have hsliceEnergy {t : PParabolic.FunctionSpaces.Evolution.ClosedTime b τ}
      (ht : t.val ≤ τ) :
      (1 / 2 : ℝ) * ‖(W₁ - W₂) t‖ ^ 2 +
        ∫ σ, (Λ A) σ (z σ)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t =
        ∫ σ, (Λ F) σ (z σ)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
    have hs : s.val ≤ t.val := by
      dsimp [s]
      exact le_trans (le_of_eq rfl) t.property.1
    have hsliceLe : PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t ≤ μ := by
      dsimp [μ]
      unfold PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
      exact Measure.restrict_le_self
    have hE := henergy.2 s t hs
    have henergyPair : ∫ σ,
        (d₁ σ - d₂ σ) (z₁ σ - z₂ σ)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t =
        ∫ σ, d σ (z σ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub z₁ z₂ |>.filter_mono (ae_mono hsliceLe)] with σ hσ
      rw [hσ]
      rfl
    have hstart : (W₁ - W₂) s = 0 := by
      simp [s, hinitial₁, hinitial₂]
    have hpairSlice : ∫ σ, d σ (z σ)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t =
      ∫ σ, ((Λ F) σ (z σ) - (Λ A) σ (z σ))
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
      apply integral_congr_ae
      exact hdualEq.filter_mono (ae_mono Measure.restrict_le_self)
    have hsourceSlice : Integrable (fun σ => (Λ F) σ (z σ))
        (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) :=
      hsourcePair.1.mono_measure hsliceLe
    have hfluxSlice : Integrable (fun σ => (Λ A) σ (z σ))
        (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) :=
      hfluxPair.1.mono_measure hsliceLe
    have hdecomp : ∫ σ, d σ (z σ)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t =
      ∫ σ, (Λ F) σ (z σ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t -
      ∫ σ, (Λ A) σ (z σ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
      calc
        _ = ∫ σ, ((Λ F) σ (z σ) - (Λ A) σ (z σ))
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := hpairSlice
        _ = _ := integral_sub
          hsourceSlice hfluxSlice
    rw [henergyPair, hdecomp] at hE
    have hnormstart : ‖(W₁ - W₂) s‖ = 0 := by rw [hstart]; simp
    have hzero : (1 / 2 : ℝ) * ‖(W₁ - W₂) s‖ ^ 2 = 0 := by
      rw [hnormstart]
      norm_num
    have hτ' : (1 / 2 : ℝ) * ‖(W₁ - W₂) t‖ ^ 2 =
        ∫ σ, (Λ F) σ (z σ)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t -
        ∫ σ, (Λ A) σ (z σ)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
      linarith only [hE, hzero]
    calc
      (1 / 2 : ℝ) * ‖(W₁ - W₂) t‖ ^ 2 +
          ∫ σ, (Λ A) σ (z σ)
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t =
        (∫ σ, (Λ F) σ (z σ)
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t -
          ∫ σ, (Λ A) σ (z σ)
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) +
          ∫ σ, (Λ A) σ (z σ)
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by rw [hτ']
      _ = ∫ σ, (Λ F) σ (z σ)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by ring
  have hfluxNonnegSlice {t : PParabolic.FunctionSpaces.Evolution.ClosedTime b τ}
      (ht : t.val ≤ τ) :
      0 ≤ ∫ σ, (Λ A) σ (z σ)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
    have hs : s.val ≤ t.val := by
      dsimp [s]
      exact le_trans (le_of_eq rfl) t.property.1
    apply integral_nonneg_of_ae
    filter_upwards [hgradLower.filter_mono (ae_mono Measure.restrict_le_self)] with σ hσ
    exact le_trans (by positivity) hσ
  have hterminal := hsliceEnergy
    (t := PParabolic.FunctionSpaces.Evolution.terminalTime hbt) (by simp)
  have hterminalFluxLower : κ * ‖z‖ ^ p.val ≤
      ∫ σ, (Λ A) σ (z σ)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s
          (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) := by
    have hset : PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s
        (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = Set.univ := by
      ext σ
      simp only [PParabolic.FunctionSpaces.Internal.Evolution.timeSlice,
        Set.mem_ofPred_eq, Set.mem_univ,
        PParabolic.FunctionSpaces.Internal.Evolution.terminalTime_val]
      constructor
      · intro _
        trivial
      · intro _
        exact ⟨σ.property.1, σ.property.2.le⟩
    have hfull : PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s
        (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = μ := by
      unfold PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
      rw [hset, Measure.restrict_univ]
    rw [hfull]
    exact hfluxLowerIntegral
  have hZbound : ‖z‖ ^ p.val ≤ (K / ε) * ‖F‖ ^ p.conjugate := by
    have hsrc := hsourceBound (s := s) (t := PParabolic.FunctionSpaces.Evolution.terminalTime hbt)
      (le_of_lt hbt)
    have hWnonneg : 0 ≤ (1 / 2 : ℝ) * ‖(W₁ - W₂)
        (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)‖ ^ 2 := by positivity
    have hmul : ε * ‖z‖ ^ p.val ≤ K * ‖F‖ ^ p.conjugate := by
      have hκeq : κ = 2 * ε := by dsimp [ε]; ring
      have hcoercive : 2 * (ε * ‖z‖ ^ p.val) ≤
          ∫ σ, (Λ A) σ (z σ)
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s
              (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) := by
        calc
          2 * (ε * ‖z‖ ^ p.val) = κ * ‖z‖ ^ p.val := by rw [hκeq]; ring
          _ ≤ _ := hterminalFluxLower
      have hcombined : (1 / 2 : ℝ) * ‖(W₁ - W₂)
            (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)‖ ^ 2 +
          2 * (ε * ‖z‖ ^ p.val) ≤ ε * ‖z‖ ^ p.val + K * ‖F‖ ^ p.conjugate := by
        calc
          _ ≤ (1 / 2 : ℝ) * ‖(W₁ - W₂)
                (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)‖ ^ 2 +
              ∫ σ, (Λ A) σ (z σ)
                ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s
                  (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) :=
            add_le_add (le_of_eq rfl) hcoercive
          _ = ∫ σ, (Λ F) σ (z σ)
                ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s
                  (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) := hterminal
          _ ≤ _ := hsrc
      linarith only [hcombined, hWnonneg]
    have hdiv : ‖z‖ ^ p.val ≤ (K * ‖F‖ ^ p.conjugate) / ε :=
      (le_div_iff₀ hε).2 (by simpa only [mul_comm] using hmul)
    calc
      ‖z‖ ^ p.val ≤ (K * ‖F‖ ^ p.conjugate) / ε := hdiv
      _ = (K / ε) * ‖F‖ ^ p.conjugate := by ring
  have hWpoint : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b τ,
      ‖(W₁ - W₂) t‖ ^ 2 ≤ 4 * K * ‖F‖ ^ p.conjugate := by
    intro t
    have ht : t.val ≤ τ := t.property.2
    have hE := hsliceEnergy ht
    have hflux := hfluxNonnegSlice ht
    have hsrc := hsourceBound (s := s) (t := t)
      (by dsimp [s]; exact le_trans (le_of_eq rfl) t.property.1)
    have hZ := hZbound
    have hZsrc : ε * ‖z‖ ^ p.val ≤ K * ‖F‖ ^ p.conjugate := by
      have hh := mul_le_mul_of_nonneg_left hZ hε.le
      have hfield : ε * ((K / ε) * ‖F‖ ^ p.conjugate) =
          K * ‖F‖ ^ p.conjugate := by field_simp
      linarith only [hh, hfield]
    linarith only [hE, hflux, hsrc, hZsrc]
  have hRnonneg : 0 ≤ 4 * K * ‖F‖ ^ p.conjugate := by positivity
  have hRrootNonneg : 0 ≤ (4 * K * ‖F‖ ^ p.conjugate) ^ (1 / 2 : ℝ) := by positivity
  have hWnorm : ‖W₁ - W₂‖ ≤ (4 * K * ‖F‖ ^ p.conjugate) ^ (1 / 2 : ℝ) :=
    (ContinuousMap.norm_le (W₁ - W₂) hRrootNonneg).2 (by
      intro t
      have hh := hWpoint t
      have hsqrt := Real.sq_sqrt hRnonneg
      rw [Real.sqrt_eq_rpow] at hsqrt
      nlinarith [norm_nonneg ((W₁ - W₂) t), hRrootNonneg])
  have hWsq : ‖W₁ - W₂‖ ^ 2 ≤ 4 * K * ‖F‖ ^ p.conjugate := by
    have hn0 := norm_nonneg (W₁ - W₂)
    have hsqrt := Real.sq_sqrt hRnonneg
    rw [Real.sqrt_eq_rpow] at hsqrt
    nlinarith [hWnorm]
  have hZscaled : ‖z‖ ^ p.val ≤ (2 * K / κ) * ‖F‖ ^ p.conjugate := by
    have hcoeff : K / ε = 2 * K / κ := by
      dsimp [ε]
      field_simp [ne_of_gt hκ]
    calc
      ‖z‖ ^ p.val ≤ (K / ε) * ‖F‖ ^ p.conjugate := hZbound
      _ = (2 * K / κ) * ‖F‖ ^ p.conjugate := by rw [hcoeff]
  have hfinal : ‖W₁ - W₂‖ ^ 2 + ‖z‖ ^ p.val ≤
      (4 * K + 2 * K / κ) * ‖F‖ ^ p.conjugate := by
    linarith [hWsq, hZscaled]
  simpa [C_p, z, F, κ] using hfinal

set_option maxHeartbeats 200000

end PParabolic.Existence.Internal.Replacement
