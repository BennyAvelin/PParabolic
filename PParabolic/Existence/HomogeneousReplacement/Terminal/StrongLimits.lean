/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Testing.GradientProductDuality
public import PParabolic.FunctionSpaces.API.DirichletValueEmbedding
public import PParabolic.GeneralReference.ReferenceDomain
import PParabolic.FunctionSpaces.TimeDependent.DistributionalWeakLimit
import PParabolic.FunctionSpaces.TimeDependent.HPathJointRepresentatives
import PParabolic.Existence.HomogeneousReplacement.Terminal.FluxStability
import PParabolic.Existence.HomogeneousReplacement.Degenerate.ShiftedDualProfileSource

/-! Strong limits of backward flux approximants and their distributional derivatives. -/

public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace PParabolic.Existence.Internal.Replacement
private theorem tendsto_of_rpow_bound {ι : Type*} {l : Filter ι}
    {f : ι → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : Tendsto (fun i => f i ^ r) l (𝓝 0)) (hfn : ∀ i, 0 ≤ f i) :
    Tendsto f l (𝓝 0) := by
  have hroot : Tendsto (fun i => (f i ^ r) ^ r⁻¹) l (𝓝 0) := by
    have h := ((Real.continuous_rpow_const (inv_nonneg.mpr hr.le)).continuousAt.tendsto
      (x := (0 : ℝ))).comp hf
    change Tendsto (fun i => (f i ^ r) ^ r⁻¹) l (𝓝 (0 ^ r⁻¹)) at h
    simpa only [Real.zero_rpow (inv_ne_zero (ne_of_gt hr))] using h
  have heq : (fun i => (f i ^ r) ^ r⁻¹) = f := by
    funext i
    rw [← Real.rpow_mul (hfn i), mul_inv_cancel₀ (ne_of_gt hr), Real.rpow_one]
  exact hroot.congr' (Eventually.of_forall fun i => congrFun heq i)

/-- The forward properties of a fixed family, separated from its nested existential packaging to
keep downstream statements compact. -/
@[expose, irreducible] def IsForwardFluxApproximationFamily {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b τ : ℝ) (hbt : b < τ)
    (h : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (Fseq : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (Fclass : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q
      (volume.restrict (D.carrier ×ˢ Ioo b τ)))
    (Wseq : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ)
    (zseq : ℕ → PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
    (dseq : ℕ → PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.FunctionSpaces.Evolution.DirichletDual hn p D.geometry.1 D.geometry.2.2.1)
    (zmemseq : ∀ j, MemLp (zseq j) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (zclassseq : ℕ → Lp
      (PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ)) : Prop :=
  ∀ j,
    zclassseq j = (zmemseq j).toLp (zseq j) ∧
    MemLp (dseq j) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b τ,
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
          (PParabolic.old_energy_exponent_bridge hn hp2) (zseq j t) =
        PParabolic.FunctionSpaces.Evolution.HPath.interior (Wseq j) t) ∧
    PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
      hn p D.geometry.1 D.geometry.2.2.1
      (PParabolic.old_energy_exponent_bridge hn hp2) (Wseq j) (dseq j) ∧
    Wseq j (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = h ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b τ,
      ∀ η : PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1,
        dseq j t η + (∫ x, inner ℝ
          (PParabolic.Equation.pFlux p ((zseq j t).gradientLp x)) (η.gradientLp x)
            ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) =
        ∫ x, inner ℝ (Fseq j (x, t.val)) (η.gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b τ,
      ∀ η : PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1,
        dseq j t η =
          (PParabolic.Equation.Internal.fluxFunctionalMap hn p
            D.geometry.1 D.geometry.2.2.1 b τ
            (PParabolic.Equation.Internal.spaceTimeCylinderLpEquiv
              (D := D.carrier) hbt p.dual.q (Fclass j))) t η -
          (PParabolic.Equation.Internal.fluxFunctionalMap hn p
            D.geometry.1 D.geometry.2.2.1 b τ
            (PParabolic.Equation.Internal.pFluxLp p
              (PParabolic.Equation.Internal.timeSliceGradientMap hn p
                D.geometry.1 D.geometry.2.2.1 b τ (zclassseq j)))) t η)

private theorem backward_stable_tuple {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b τ : ℝ) (hbt : b < τ)
    (h : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (Fseq : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (Fclass : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q
      (volume.restrict (D.carrier ×ˢ Ioo b τ)))
    (Wseq : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ)
    (zseq : ℕ → PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
    (dseq : ℕ → PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.FunctionSpaces.Evolution.DirichletDual hn p D.geometry.1 D.geometry.2.2.1)
    (zmemseq : ∀ j, MemLp (zseq j) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (zclassseq : ℕ → Lp
      (PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (hforward : IsForwardFluxApproximationFamily hn p hp2 D b τ hbt h
      Fseq Fclass Wseq zseq dseq zmemseq zclassseq) :
    ∀ j,
      MemLp (dseq j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ) ∧
      (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
        (PParabolic.old_energy_exponent_bridge hn hp2) (zclassseq j t)) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure b τ] (Wseq j).interior ∧
      PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
        hn p D.geometry.1 D.geometry.2.2.1
        (PParabolic.old_energy_exponent_bridge hn hp2) (Wseq j) (dseq j) ∧
      Wseq j (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = h ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b τ,
        ∀ η : PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1,
          dseq j t η =
            (PParabolic.Equation.Internal.fluxFunctionalMap hn p
              D.geometry.1 D.geometry.2.2.1 b τ
              (PParabolic.Equation.Internal.spaceTimeCylinderLpEquiv
                (D := D.carrier) hbt p.dual.q (Fclass j))) t η -
            (PParabolic.Equation.Internal.fluxFunctionalMap hn p
              D.geometry.1 D.geometry.2.2.1 b τ
              (PParabolic.Equation.Internal.pFluxLp p
                (PParabolic.Equation.Internal.timeSliceGradientMap hn p
                  D.geometry.1 D.geometry.2.2.1 b τ (zclassseq j)))) t η) := by
  classical
  unfold IsForwardFluxApproximationFamily at hforward
  let hpE := PParabolic.old_energy_exponent_bridge hn hp2
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b τ
  let E := PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1
  intro j
  rcases hforward j with ⟨hzclass, hd, hvalue, hderivative, hinitial, _, hflux⟩
  have hzrep : (zclassseq j : PParabolic.FunctionSpaces.Evolution.Time b τ → E) =ᵐ[μ]
      zseq j := by
    rw [hzclass]
    exact (zmemseq j).coeFn_toLp
  have hvalueClass : (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
      hpE (zclassseq j t)) =ᵐ[μ] (Wseq j).interior := by
    filter_upwards [hzrep, hvalue] with t ht hv
    rw [ht]
    exact hv
  exact ⟨hd, hvalueClass, hderivative, hinitial, hflux⟩

private theorem backward_error_rpow_tendsto {n : ℕ}
    (p : PParabolic.Exponent) (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b τ : ℝ) (hbt : b < τ)
    (F : Lp (PParabolic.HilbertVec n) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ))
    (Fclass : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q
      (volume.restrict (D.carrier ×ˢ Ioo b τ)))
    (happrox : ∀ j, ‖PParabolic.Equation.Internal.spaceTimeCylinderLpEquiv
      (D := D.carrier) hbt p.dual.q (Fclass j) - F‖ ≤ (2 : ℝ) ^ (-(j : ℤ)))
    (C_p : ℝ) :
    Tendsto (fun ij : ℕ × ℕ => C_p *
      (‖PParabolic.Equation.Internal.spaceTimeCylinderLpEquiv
          (D := D.carrier) hbt p.dual.q (Fclass ij.1) - F‖ +
        ‖PParabolic.Equation.Internal.spaceTimeCylinderLpEquiv
          (D := D.carrier) hbt p.dual.q (Fclass ij.2) - F‖) ^ p.dual.val)
      atTop (𝓝 0) := by
  classical
  let sourceTransfer := PParabolic.Equation.Internal.spaceTimeCylinderLpEquiv
    (D := D.carrier) hbt p.dual.q (E := PParabolic.HilbertVec n)
  let err : ℕ → ℝ := fun j => ‖sourceTransfer (Fclass j) - F‖
  have hdecay : Tendsto (fun j : ℕ => (2 : ℝ) ^ (-(j : ℤ))) atTop (𝓝 0) := by
    have heq : (fun j : ℕ => (2 : ℝ) ^ (-(j : ℤ))) = fun j => (1 / 2 : ℝ) ^ j := by
      funext j
      simp [zpow_neg, zpow_natCast, div_eq_mul_inv]
    rw [heq]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
  have herr : Tendsto err atTop (𝓝 0) := by
    apply squeeze_zero (fun j => norm_nonneg (sourceTransfer (Fclass j) - F))
    · intro j
      change ‖sourceTransfer (Fclass j) - F‖ ≤ _
      exact happrox j
    · exact hdecay
  have hpair : Tendsto (fun ij : ℕ × ℕ => (err ij.1, err ij.2))
      atTop (𝓝 (0, 0)) := by
    rw [← Filter.prod_atTop_atTop_eq, nhds_prod_eq]
    exact herr.prodMap herr
  have herrPair : Tendsto (fun ij : ℕ × ℕ => err ij.1 + err ij.2)
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((continuous_fst.add continuous_snd).tendsto (0, 0)).comp hpair
  have hsourceRpow : Tendsto
      (fun ij : ℕ × ℕ => (err ij.1 + err ij.2) ^ p.dual.val)
      atTop (𝓝 0) := by
    have h := (Real.continuous_rpow_const p.dual.pos.le).continuousAt.tendsto
      (x := (0 : ℝ))
    have hp := h.comp herrPair
    change Tendsto (fun ij : ℕ × ℕ => (err ij.1 + err ij.2) ^ p.dual.val)
      atTop (𝓝 ((0 : ℝ) ^ p.dual.val)) at hp
    simpa only [Real.zero_rpow (ne_of_gt p.dual.pos)] using hp
  simpa only [sourceTransfer, err, mul_zero] using hsourceRpow.const_mul C_p

private theorem backward_stability_sequence_estimate {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b τ : ℝ) (hbt : b < τ)
    (h : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (Fseq : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (Fclass : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q
      (volume.restrict (D.carrier ×ˢ Ioo b τ)))
    (Wseq : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ)
    (zseq : ℕ → PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
    (dseq : ℕ → PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.FunctionSpaces.Evolution.DirichletDual hn p D.geometry.1 D.geometry.2.2.1)
    (zmemseq : ∀ j, MemLp (zseq j) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (zclassseq : ℕ → Lp
      (PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (hforward : IsForwardFluxApproximationFamily hn p hp2 D b τ hbt h
      Fseq Fclass Wseq zseq dseq zmemseq zclassseq) :
    ∃ C_p : ℝ, 0 < C_p ∧
      ∀ ij : ℕ × ℕ,
        ‖Wseq ij.1 - Wseq ij.2‖ ^ (2 : ℝ) +
          ‖zclassseq ij.1 - zclassseq ij.2‖ ^ p.val ≤
        C_p * ‖PParabolic.Equation.Internal.spaceTimeCylinderLpEquiv
          (D := D.carrier) hbt p.dual.q (Fclass ij.1) -
          PParabolic.Equation.Internal.spaceTimeCylinderLpEquiv
            (D := D.carrier) hbt p.dual.q (Fclass ij.2)‖ ^ p.dual.val := by
  classical
  let hpE := PParabolic.old_energy_exponent_bridge hn hp2
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b τ
  let E := PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1
  let Gseq : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) :=
    fun j => PParabolic.Equation.Internal.spaceTimeCylinderLpEquiv
      (D := D.carrier) hbt p.dual.q (Fclass j)
  obtain ⟨C_p, hCp, hstable⟩ :=
    PParabolic.Existence.Internal.Replacement.sq_path_sub_add_rpow_profile_sub_le_flux_error p hp2
  have htuple (j : ℕ) :
      MemLp (dseq j) p.dual.q μ ∧
      (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpE
        (zclassseq j t)) =ᵐ[μ] (Wseq j).interior ∧
      PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
        hn p D.geometry.1 D.geometry.2.2.1 hpE (Wseq j) (dseq j) ∧
      Wseq j (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = h ∧
      (∀ᵐ t ∂μ, ∀ η : E,
        dseq j t η =
          (PParabolic.Equation.Internal.fluxFunctionalMap hn p
            D.geometry.1 D.geometry.2.2.1 b τ (Gseq j)) t η -
          (PParabolic.Equation.Internal.fluxFunctionalMap hn p
            D.geometry.1 D.geometry.2.2.1 b τ
            (PParabolic.Equation.Internal.pFluxLp p
              (PParabolic.Equation.Internal.timeSliceGradientMap hn p
                D.geometry.1 D.geometry.2.2.1 b τ (zclassseq j)))) t η) := by
    have htuple := backward_stable_tuple hn p hp2 D b τ hbt h
      Fseq Fclass Wseq zseq dseq zmemseq zclassseq hforward
    simpa only [Gseq] using htuple j
  refine ⟨C_p, hCp, ?_⟩
  intro ij
  have h := hstable hn D hbt h (Gseq ij.1) (Gseq ij.2)
    (Wseq ij.1) (Wseq ij.2) (zclassseq ij.1) (zclassseq ij.2)
    (dseq ij.1) (dseq ij.2) (htuple ij.1) (htuple ij.2)
  have hNpow : ‖Wseq ij.1 - Wseq ij.2‖ ^ (2 : ℝ) =
      ‖Wseq ij.1 - Wseq ij.2‖ ^ (2 : ℕ) := Real.rpow_natCast _ 2
  rw [hNpow]
  exact h

private theorem backward_cauchy_sequences {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b τ : ℝ) (hbt : b < τ)
    (h : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (F : Lp (PParabolic.HilbertVec n) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ))
    (Fseq : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (Fclass : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q
      (volume.restrict (D.carrier ×ˢ Ioo b τ)))
    (Wseq : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ)
    (zseq : ℕ → PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
    (dseq : ℕ → PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.FunctionSpaces.Evolution.DirichletDual hn p D.geometry.1 D.geometry.2.2.1)
    (zmemseq : ∀ j, MemLp (zseq j) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (zclassseq : ℕ → Lp
      (PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (happrox : ∀ j, ‖PParabolic.Equation.Internal.spaceTimeCylinderLpEquiv
      (D := D.carrier) hbt p.dual.q (Fclass j) - F‖ ≤ (2 : ℝ) ^ (-(j : ℤ)))
    (hforward : IsForwardFluxApproximationFamily hn p hp2 D b τ hbt h
      Fseq Fclass Wseq zseq dseq zmemseq zclassseq) :
    CauchySeq Wseq ∧ CauchySeq zclassseq := by
  classical
  let Gseq : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) :=
    fun j => PParabolic.Equation.Internal.spaceTimeCylinderLpEquiv
      (D := D.carrier) hbt p.dual.q (Fclass j)
  let err : ℕ → ℝ := fun j => ‖Gseq j - F‖
  obtain ⟨C_p, hCp, hstablePair⟩ :=
    backward_stability_sequence_estimate hn p hp2 D b τ hbt h
      Fseq Fclass Wseq zseq dseq zmemseq zclassseq hforward
  have hboundRpow : Tendsto
      (fun ij : ℕ × ℕ => C_p * (err ij.1 + err ij.2) ^ p.dual.val)
      atTop (𝓝 0) := by
    simpa only [Gseq, err] using
      backward_error_rpow_tendsto p D b τ hbt F Fclass happrox C_p
  have hsourceBound (j k : ℕ) :
      ‖Gseq j - Gseq k‖ ≤ err j + err k := by
    dsimp [err]
    change ‖Gseq j - Gseq k‖ ≤ ‖Gseq j - F‖ + ‖Gseq k - F‖
    have hdecomp : Gseq j - Gseq k = (Gseq j - F) - (Gseq k - F) := by abel
    rw [hdecomp]
    exact norm_sub_le _ _
  have hstablePair' (ij : ℕ × ℕ) :
      ‖Wseq ij.1 - Wseq ij.2‖ ^ (2 : ℝ) +
          ‖zclassseq ij.1 - zclassseq ij.2‖ ^ p.val ≤
        C_p * ‖Gseq ij.1 - Gseq ij.2‖ ^ p.dual.val := by
    simpa only [Gseq] using hstablePair ij
  have hWpower (ij : ℕ × ℕ) :
      dist (Wseq ij.1) (Wseq ij.2) ^ (2 : ℝ) ≤
        C_p * (err ij.1 + err ij.2) ^ p.dual.val := by
    have hsourcePow := Real.rpow_le_rpow (norm_nonneg _) (hsourceBound ij.1 ij.2)
      p.dual.pos.le
    have hleft : ‖Wseq ij.1 - Wseq ij.2‖ ^ (2 : ℝ) ≤
        ‖Wseq ij.1 - Wseq ij.2‖ ^ (2 : ℝ) +
          ‖zclassseq ij.1 - zclassseq ij.2‖ ^ p.val :=
      le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
    rw [dist_eq_norm]
    exact hleft.trans ((hstablePair' ij).trans
      (mul_le_mul_of_nonneg_left hsourcePow (le_of_lt hCp)))
  have hzpower (ij : ℕ × ℕ) :
      ‖zclassseq ij.1 - zclassseq ij.2‖ ^ p.val ≤
        C_p * (err ij.1 + err ij.2) ^ p.dual.val := by
    have hsourcePow := Real.rpow_le_rpow (norm_nonneg _) (hsourceBound ij.1 ij.2)
      p.dual.pos.le
    have hleft : ‖zclassseq ij.1 - zclassseq ij.2‖ ^ p.val ≤
        ‖Wseq ij.1 - Wseq ij.2‖ ^ (2 : ℝ) +
          ‖zclassseq ij.1 - zclassseq ij.2‖ ^ p.val :=
      le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
    exact hleft.trans ((hstablePair' ij).trans
      (mul_le_mul_of_nonneg_left hsourcePow (le_of_lt hCp)))
  have hWpowerLim : Tendsto
      (fun ij : ℕ × ℕ => dist (Wseq ij.1) (Wseq ij.2) ^ (2 : ℝ))
      atTop (𝓝 0) := by
    apply squeeze_zero (fun ij => Real.rpow_nonneg (dist_nonneg) (2 : ℝ))
    · exact hWpower
    · exact hboundRpow
  have hzpowerLim : Tendsto
      (fun ij : ℕ × ℕ => ‖zclassseq ij.1 - zclassseq ij.2‖ ^ p.val)
      atTop (𝓝 0) := by
    apply squeeze_zero (fun ij => Real.rpow_nonneg (norm_nonneg _) p.val)
    · exact hzpower
    · exact hboundRpow
  have hWdist : Tendsto (fun ij : ℕ × ℕ => dist (Wseq ij.1) (Wseq ij.2))
      atTop (𝓝 0) :=
    tendsto_of_rpow_bound (by norm_num : 0 < (2 : ℝ)) hWpowerLim
      (fun ij => dist_nonneg)
  have hzdist : Tendsto
      (fun ij : ℕ × ℕ => dist (zclassseq ij.1) (zclassseq ij.2))
      atTop (𝓝 0) := by
    have hnormLim : Tendsto
        (fun ij : ℕ × ℕ => ‖zclassseq ij.1 - zclassseq ij.2‖ ^ p.val)
        atTop (𝓝 0) := hzpowerLim
    have hnorm := tendsto_of_rpow_bound p.pos hnormLim
      (fun ij => norm_nonneg (zclassseq ij.1 - zclassseq ij.2))
    simpa only [dist_eq_norm] using hnorm
  exact ⟨cauchySeq_iff_tendsto_dist_atTop_0.mpr hWdist,
    cauchySeq_iff_tendsto_dist_atTop_0.mpr hzdist⟩

private theorem backward_initial_trace {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b τ : ℝ) (hbt : b < τ)
    (h : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (Fseq : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (Fclass : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q
      (volume.restrict (D.carrier ×ˢ Ioo b τ)))
    (Wseq : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ)
    (zseq : ℕ → PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
    (dseq : ℕ → PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.FunctionSpaces.Evolution.DirichletDual hn p D.geometry.1 D.geometry.2.2.1)
    (zmemseq : ∀ j, MemLp (zseq j) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (zclassseq : ℕ → Lp
      (PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (hforward : IsForwardFluxApproximationFamily hn p hp2 D b τ hbt h
      Fseq Fclass Wseq zseq dseq zmemseq zclassseq)
    (W : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ)
    (hWlim : Tendsto Wseq atTop (𝓝 W)) :
    W (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = h := by
  classical
  have htuple := backward_stable_tuple hn p hp2 D b τ hbt h
    Fseq Fclass Wseq zseq dseq zmemseq zclassseq hforward
  have hinitlim : Tendsto
      (fun j => Wseq j (PParabolic.FunctionSpaces.Evolution.initialTime hbt))
      atTop (𝓝 (W (PParabolic.FunctionSpaces.Evolution.initialTime hbt))) :=
    ((ContinuousMap.evalCLM (R := ℝ)
      (M := PParabolic.FunctionSpaces.ValueLp D.carrier)
      (PParabolic.FunctionSpaces.Evolution.initialTime hbt)).continuous.tendsto W).comp
      hWlim
  have hinitseq : Tendsto
      (fun j => Wseq j (PParabolic.FunctionSpaces.Evolution.initialTime hbt))
      atTop (𝓝 h) := by
    have heq : (fun j => Wseq j (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) =
        fun _ => h := by
      funext j
      exact (htuple j).2.2.2.1
    rw [heq]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hinitlim hinitseq

private theorem backward_path_interior_measure_tendsto {n : ℕ}
    (p : PParabolic.Exponent) (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b τ : ℝ)
    (Wseq : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ)
    (W : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ)
    (hWlim : Tendsto Wseq atTop (𝓝 W)) :
    TendstoInMeasure (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ)
      (fun j t => (Wseq j).interior t) atTop W.interior := by
  classical
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b τ
  have hWae : ∀ᵐ t ∂μ, Tendsto (fun j => (Wseq j).interior t) atTop
      (𝓝 (W.interior t)) := by
    filter_upwards [] with t
    have heval := ((ContinuousMap.evalCLM (R := ℝ)
      (M := PParabolic.FunctionSpaces.ValueLp D.carrier)
      (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).continuous.tendsto W).comp hWlim
    change Tendsto (fun j => Wseq j
      (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) atTop
      (𝓝 (W (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) at heval
    simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior] using heval
  exact tendstoInMeasure_of_tendsto_ae
    (fun j => (Wseq j).memLp_interior p.q |>.aestronglyMeasurable) hWae

private theorem backward_lp_map_measure_tendsto {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b τ : ℝ)
    (J : PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1
      →L[ℝ] PParabolic.FunctionSpaces.ValueLp D.carrier)
    (zclassseq : ℕ → Lp
      (PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (z : Lp
      (PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (hzlim : Tendsto zclassseq atTop (𝓝 z)) :
    TendstoInMeasure (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ)
      (fun j => (J.compLpL p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ)) (zclassseq j))
      atTop ((J.compLpL p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ)) z) := by
  exact tendstoInMeasure_of_tendsto_Lp
    ((J.compLpL p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ)).continuous.tendsto z
      |>.comp hzlim)

private theorem backward_shared_value_sequence {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b τ : ℝ) (hbt : b < τ)
    (h : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (Fseq : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (Fclass : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q
      (volume.restrict (D.carrier ×ˢ Ioo b τ)))
    (Wseq : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ)
    (zseq : ℕ → PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
    (dseq : ℕ → PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.FunctionSpaces.Evolution.DirichletDual hn p D.geometry.1 D.geometry.2.2.1)
    (zmemseq : ∀ j, MemLp (zseq j) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (zclassseq : ℕ → Lp
      (PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (hforward : IsForwardFluxApproximationFamily hn p hp2 D b τ hbt h
      Fseq Fclass Wseq zseq dseq zmemseq zclassseq)
    (J : PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1
      →L[ℝ] PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hJ : J = PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap
      (hn := hn) (p := p) (D := D.carrier) (ho := D.geometry.1)
      (hb := D.geometry.2.2.1) (PParabolic.old_energy_exponent_bridge hn hp2)) :
    ∀ j, (J.compLpL p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ)) (zclassseq j) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure b τ] (Wseq j).interior := by
  classical
  let hpE := PParabolic.old_energy_exponent_bridge hn hp2
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b τ
  have htuple := backward_stable_tuple hn p hp2 D b τ hbt h
    Fseq Fclass Wseq zseq dseq zmemseq zclassseq hforward
  intro j
  rcases htuple j with ⟨_, hvalue, _, _, _⟩
  have hcomp := J.coeFn_compLpL (zclassseq j)
  filter_upwards [hcomp, hvalue] with t hcomp hvalue
  rw [hcomp, hJ]
  change PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
    hpE (zclassseq j t) = (Wseq j).interior t
  rw [PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap_apply]
  exact hvalue

private theorem tendstoInMeasure_ae_unique_of_sequence_congr
    {α β : Type*} [MeasurableSpace α] [EMetricSpace β]
    {μ : Measure α} {f g : ℕ → α → β} {fLimit gLimit : α → β}
    (hf : TendstoInMeasure μ f atTop fLimit)
    (hg : TendstoInMeasure μ g atTop gLimit)
    (hfg : ∀ j, f j =ᵐ[μ] g j) :
    fLimit =ᵐ[μ] gLimit := by
  exact tendstoInMeasure_ae_unique (TendstoInMeasure.congr_left hfg hf) hg

/-- Construct the simultaneous strong limits for a fixed scalar-approximant family, including the
initial trace and common value representative. -/
theorem exists_strong_limits_of_flux_approximants {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b τ : ℝ) (hbt : b < τ)
    (h : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (F : Lp (PParabolic.HilbertVec n) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ))
    (Fseq : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (Fclass : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q
      (volume.restrict (D.carrier ×ˢ Ioo b τ)))
    (Wseq : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ)
    (zseq : ℕ → PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
    (dseq : ℕ → PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.FunctionSpaces.Evolution.DirichletDual hn p D.geometry.1 D.geometry.2.2.1)
    (zmemseq : ∀ j, MemLp (zseq j) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (zclassseq : ℕ → Lp
      (PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (happrox : ∀ j, ‖PParabolic.Equation.Internal.spaceTimeCylinderLpEquiv
      (D := D.carrier) hbt p.dual.q (Fclass j) - F‖ ≤ (2 : ℝ) ^ (-(j : ℤ)))
    (hforward : IsForwardFluxApproximationFamily hn p hp2 D b τ hbt h
      Fseq Fclass Wseq zseq dseq zmemseq zclassseq) :
    ∃ W : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ,
    ∃ z : Lp
      (PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ),
      Tendsto Wseq atTop (𝓝 W) ∧
      Tendsto zclassseq atTop (𝓝 z) ∧
      W (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = h ∧
      (fun t => PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap
          (PParabolic.old_energy_exponent_bridge hn hp2) (z t)) =ᵐ[
            PParabolic.FunctionSpaces.Evolution.timeMeasure b τ]
        PParabolic.FunctionSpaces.Evolution.HPath.interior W := by
  classical
  let hpE := PParabolic.old_energy_exponent_bridge hn hp2
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b τ
  let E := PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1
  have ⟨hWcauchy, hzcauchy⟩ :=
    backward_cauchy_sequences hn p hp2 D b τ hbt h F Fseq Fclass
      Wseq zseq dseq zmemseq zclassseq happrox hforward
  obtain ⟨W, hWlim⟩ := cauchySeq_tendsto_of_complete hWcauchy
  obtain ⟨z, hzlim⟩ := cauchySeq_tendsto_of_complete hzcauchy
  have hinit := backward_initial_trace hn p hp2 D b τ hbt h
    Fseq Fclass Wseq zseq dseq zmemseq zclassseq hforward W hWlim
  let J : E →L[ℝ] PParabolic.FunctionSpaces.ValueLp D.carrier :=
    PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap
      (hn := hn) (p := p) (D := D.carrier) (ho := D.geometry.1)
      (hb := D.geometry.2.2.1) hpE
  let JLp := J.compLpL p.q μ
  have hJmeasure := backward_lp_map_measure_tendsto hn p D b τ J
    zclassseq z hzlim
  have hWmeasure := backward_path_interior_measure_tendsto p D b τ
    Wseq W hWlim
  have hshared := backward_shared_value_sequence hn p hp2 D b τ hbt h
    Fseq Fclass Wseq zseq dseq zmemseq zclassseq hforward J (by
      ext η
      rfl)
  have hlimitAE := tendstoInMeasure_ae_unique_of_sequence_congr
    hJmeasure hWmeasure hshared
  have hrepresentative :
      (fun t => PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap
          hpE (z t)) =ᵐ[μ] W.interior := by
    filter_upwards [J.coeFn_compLpL z, hlimitAE] with t hcomp hlimit
    change J (z t) = W.interior t
    exact hcomp.symm.trans hlimit
  exact ⟨W, z, hWlim, hzlim, hinit, hrepresentative⟩

private theorem backward_approximation_tendsto {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {b τ : ℝ}
    (hbt : b < τ)
    (F : Lp (PParabolic.HilbertVec n) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b τ))
    (Fclass : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q
      (volume.restrict (D ×ˢ Ioo b τ)))
    (happrox : ∀ j, ‖PParabolic.Equation.Internal.spaceTimeCylinderLpEquiv
      (D := D) hbt p.dual.q (Fclass j) - F‖ ≤ (2 : ℝ) ^ (-(j : ℤ))) :
    Tendsto (fun j => PParabolic.Equation.Internal.spaceTimeCylinderLpEquiv
      (D := D) hbt p.dual.q (Fclass j)) atTop (𝓝 F) := by
  have hdecay : Tendsto (fun j : ℕ => (2 : ℝ) ^ (-(j : ℤ))) atTop (𝓝 0) := by
    have heq : (fun j : ℕ => (2 : ℝ) ^ (-(j : ℤ))) = fun j => (1 / 2 : ℝ) ^ j := by
      funext j
      simp [zpow_neg, zpow_natCast, div_eq_mul_inv]
    rw [heq]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have herr : Tendsto (fun j => ‖PParabolic.Equation.Internal.spaceTimeCylinderLpEquiv
      (D := D) hbt p.dual.q (Fclass j) - F‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun j => norm_nonneg _)
    · intro j
      exact happrox j
    · exact hdecay
  exact tendsto_iff_norm_sub_tendsto_zero.mpr herr

private theorem backward_derivative_limit_for_fixed_limits
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b τ : ℝ) (hbt : b < τ)
    (F : Lp (PParabolic.HilbertVec n) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ))
    (Fclass : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q
      (volume.restrict (D.carrier ×ˢ Ioo b τ)))
    (zclassseq : ℕ → Lp
      (PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (dseq : ℕ → PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.FunctionSpaces.Evolution.DirichletDual hn p D.geometry.1 D.geometry.2.2.1)
    (hdseq : ∀ j, MemLp (dseq j) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (Wseq : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ)
    (W : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ)
    (z : Lp
      (PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (hz : Tendsto zclassseq atTop (𝓝 z))
    (hrep : (fun t => PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap
        (PParabolic.old_energy_exponent_bridge hn hp2) (z t)) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure b τ] W.interior)
    (hvalueClass : ∀ j, (fun t =>
      PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap
        (PParabolic.old_energy_exponent_bridge hn hp2) (zclassseq j t)) =ᵐ[
            PParabolic.FunctionSpaces.Evolution.timeMeasure b τ] (Wseq j).interior)
    (happrox : ∀ j, ‖PParabolic.Equation.Internal.spaceTimeCylinderLpEquiv
      (D := D.carrier) hbt p.dual.q (Fclass j) - F‖ ≤ (2 : ℝ) ^ (-(j : ℤ)))
    (hflux : ∀ j, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b τ,
      ∀ η : PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1,
        dseq j t η =
          (PParabolic.Equation.Internal.fluxFunctionalMap hn p
            D.geometry.1 D.geometry.2.2.1 b τ
            (PParabolic.Equation.Internal.spaceTimeCylinderLpEquiv
              (D := D.carrier) hbt p.dual.q (Fclass j))) t η -
          (PParabolic.Equation.Internal.fluxFunctionalMap hn p
            D.geometry.1 D.geometry.2.2.1 b τ
            (PParabolic.Equation.Internal.pFluxLp p
              (PParabolic.Equation.Internal.timeSliceGradientMap hn p
                D.geometry.1 D.geometry.2.2.1 b τ (zclassseq j)))) t η)
    (hderiv : ∀ j, PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
      hn p D.geometry.1 D.geometry.2.2.1
      (PParabolic.old_energy_exponent_bridge hn hp2) (Wseq j) (dseq j)) :
    ∃ d : Lp
        (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p D.geometry.1 D.geometry.2.2.1)
        p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ),
      d = PParabolic.Equation.Internal.fluxFunctionalMap hn p
          D.geometry.1 D.geometry.2.2.1 b τ F -
        PParabolic.Equation.Internal.fluxFunctionalMap hn p
          D.geometry.1 D.geometry.2.2.1 b τ
          (PParabolic.Equation.Internal.pFluxLp p
            (PParabolic.Equation.Internal.timeSliceGradientMap hn p
              D.geometry.1 D.geometry.2.2.1 b τ z)) ∧
      Tendsto (fun j => (hdseq j).toLp (dseq j)) atTop (𝓝 d) ∧
      PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
        hn p D.geometry.1 D.geometry.2.2.1
        (PParabolic.old_energy_exponent_bridge hn hp2) W (fun t => d t) := by
  classical
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b τ
  let E := PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1
  let hpE := PParabolic.old_energy_exponent_bridge hn hp2
  let J : E →L[ℝ] PParabolic.FunctionSpaces.ValueLp D.carrier :=
    PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap hpE
  let JL := J.compLpL p.q μ
  let Γ := PParabolic.Equation.Internal.timeSliceGradientMap hn p
    D.geometry.1 D.geometry.2.2.1 b τ
  let Λ := PParabolic.Equation.Internal.fluxFunctionalMap hn p
    D.geometry.1 D.geometry.2.2.1 b τ
  let transfer : Lp (PParabolic.HilbertVec n) p.dual.q
      (volume.restrict (D.carrier ×ˢ Ioo b τ)) ≃ₗᵢ[ℝ]
      Lp (PParabolic.HilbertVec n) p.dual.q
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) :=
    PParabolic.Equation.Internal.spaceTimeCylinderLpEquiv
      (D := D.carrier) hbt p.dual.q
  let dClass : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
      D.geometry.1 D.geometry.2.2.1) p.dual.q μ :=
    Λ F - Λ (PParabolic.Equation.Internal.pFluxLp p (Γ z))
  let dClassSeq (j : ℕ) : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
      D.geometry.1 D.geometry.2.2.1) p.dual.q μ :=
    Λ (transfer (Fclass j)) - Λ
      (PParabolic.Equation.Internal.pFluxLp p (Γ (zclassseq j)))
  have hClassSeqAE (j : ℕ) : dClassSeq j =ᵐ[μ] fun t =>
      Λ (transfer (Fclass j)) t -
        Λ (PParabolic.Equation.Internal.pFluxLp p (Γ (zclassseq j))) t := by
    dsimp [dClassSeq]
    exact Lp.coeFn_sub _ _
  have hFconv : Tendsto (fun j => transfer (Fclass j)) atTop (𝓝 F) :=
    backward_approximation_tendsto p hbt F Fclass happrox
  have hgradconv : Tendsto (fun j => Γ (zclassseq j)) atTop (𝓝 (Γ z)) :=
    (Γ.continuous.tendsto z).comp hz
  have hpfluxconv : Tendsto
      (fun j => PParabolic.Equation.Internal.pFluxLp p (Γ (zclassseq j))) atTop
      (𝓝 (PParabolic.Equation.Internal.pFluxLp p (Γ z))) :=
    ((PParabolic.Existence.Internal.Replacement.continuous_pFluxLp_source
      (μ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) (n := n) p hp2).tendsto
        (Γ z)).comp hgradconv
  have hLambdaF := (Λ.continuous.tendsto F).comp hFconv
  have hLambdaGrad := (Λ.continuous.tendsto
      (PParabolic.Equation.Internal.pFluxLp p (Γ z))).comp hpfluxconv
  have hdClassConv : Tendsto dClassSeq atTop (𝓝 dClass) := by
    change Tendsto (fun j => Λ (transfer (Fclass j)) -
      Λ (PParabolic.Equation.Internal.pFluxLp p (Γ (zclassseq j)))) atTop
      (𝓝 (Λ F - Λ (PParabolic.Equation.Internal.pFluxLp p (Γ z))))
    exact hLambdaF.sub hLambdaGrad
  have hdSeqConv : Tendsto (fun j => (hdseq j).toLp (dseq j)) atTop (𝓝 dClass) := by
    apply hdClassConv.congr'
    filter_upwards [] with j
    apply Lp.ext
    filter_upwards [hdseq j |>.coeFn_toLp, hflux j, hClassSeqAE j] with t ht hft hcs
    ext η
    rw [ht]
    rw [hcs]
    exact (hft η).symm
  refine ⟨dClass, rfl, hdSeqConv, ?_⟩
  intro η φ hφ hc hs
  let Lvalue : PParabolic.FunctionSpaces.ValueLp D.carrier →L[ℝ] ℝ :=
    (innerSL ℝ).flip (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpE η)
  let Leval : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
      D.geometry.1 D.geometry.2.2.1 →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ η
  let obsValue := PParabolic.FunctionSpaces.Internal.Evolution.compactTimeObservation
    (b := b) (T := τ) p Lvalue (deriv φ) (hφ.continuous_deriv (by simp))
  let obsDual := PParabolic.FunctionSpaces.Internal.Evolution.compactTimeObservation
    (b := b) (T := τ) p.dual Leval φ hφ.continuous
  have hleftConv : Tendsto (fun j => obsValue (JL (zclassseq j))) atTop
      (𝓝 (obsValue (JL z))) :=
    (obsValue.continuous.tendsto (JL z)).comp
      ((JL.continuous.tendsto z).comp hz)
  have hrightConv : Tendsto (fun j => obsDual (dClassSeq j)) atTop
      (𝓝 (obsDual dClass)) :=
    (obsDual.continuous.tendsto dClass).comp hdClassConv
  have hfinite (j : ℕ) : obsValue (JL (zclassseq j)) = -obsDual (dClassSeq j) := by
    rcases hderiv j η φ hφ hc hs with hidentity
    have hobsLeft : obsValue (JL (zclassseq j)) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time b τ,
          inner ℝ ((Wseq j).interior t)
            (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpE η) *
            deriv φ t.val ∂μ := by
      rw [PParabolic.FunctionSpaces.Internal.Evolution.compactTimeObservation_apply]
      apply integral_congr_ae
      filter_upwards [J.coeFn_compLpL (zclassseq j), hvalueClass j] with t hcomp ht
      change inner ℝ ((JL (zclassseq j)) t)
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpE η) *
          deriv φ t.val = _
      rw [hcomp, ht]
    have hobsRight : obsDual (dClassSeq j) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time b τ,
          dClassSeq j t η * φ t.val ∂μ := by
      rw [PParabolic.FunctionSpaces.Internal.Evolution.compactTimeObservation_apply]
      rfl
    have hfluxIntegral : (∫ t : PParabolic.FunctionSpaces.Evolution.Time b τ,
        dClassSeq j t η * φ t.val ∂μ) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time b τ,
          dseq j t η * φ t.val ∂μ := by
      apply integral_congr_ae
      filter_upwards [hflux j, hClassSeqAE j] with t hft hcs
      have hpoint : dClassSeq j t η = dseq j t η := by
        rw [hcs]
        exact (hft η).symm
      rw [hpoint]
    rw [hobsLeft, hobsRight, hfluxIntegral]
    exact hidentity
  have hlimit : obsValue (JL z) = -obsDual dClass :=
    tendsto_nhds_unique hleftConv
      (hrightConv.neg.congr fun j => (hfinite j).symm)
  have hleftLimit : (∫ t : PParabolic.FunctionSpaces.Evolution.Time b τ,
      inner ℝ (W.interior t)
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpE η) *
        deriv φ t.val ∂μ) = obsValue (JL z) := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.compactTimeObservation_apply]
    apply integral_congr_ae
    filter_upwards [J.coeFn_compLpL z, hrep] with t ht hr
    change (JL z) t = J (z t) at ht
    change inner ℝ (W.interior t)
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpE η) *
        deriv φ t.val = inner ℝ ((JL z) t)
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpE η) * _
    rw [ht, hr]
  have hrightLimit : obsDual dClass =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b τ,
        dClass t η * φ t.val ∂μ := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.compactTimeObservation_apply]
    rfl
  calc
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time b τ,
        inner ℝ ((PParabolic.FunctionSpaces.Evolution.HPath.interior W) t)
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpE η) *
          deriv φ t.val ∂μ) = obsValue (JL z) := hleftLimit
    _ = -obsDual dClass := hlimit
    _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b τ,
          dClass t η * φ t.val ∂μ) := by rw [hrightLimit]

/-- Strong convergence of the fixed derivative sequence and closure of the distributional time
derivative for the limits.
-/
theorem exists_strong_limits_with_distributional_time_derivative_of_flux_approximants
    {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b τ : ℝ) (hbt : b < τ)
    (h : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (F : Lp (PParabolic.HilbertVec n) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ))
    (Fseq : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (Fclass : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q
      (volume.restrict (D.carrier ×ˢ Ioo b τ)))
    (Wseq : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ)
    (zseq : ℕ → PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
    (dseq : ℕ → PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.FunctionSpaces.Evolution.DirichletDual hn p D.geometry.1 D.geometry.2.2.1)
    (zmemseq : ∀ j, MemLp (zseq j) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (zclassseq : ℕ → Lp
      (PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (happrox : ∀ j, ‖PParabolic.Equation.Internal.spaceTimeCylinderLpEquiv
      (D := D.carrier) hbt p.dual.q (Fclass j) - F‖ ≤ (2 : ℝ) ^ (-(j : ℤ)))
    (hforward : PParabolic.Existence.Internal.Replacement.IsForwardFluxApproximationFamily
      hn p hp2 D b τ hbt h Fseq Fclass Wseq zseq dseq zmemseq zclassseq) :
    ∃ W z d,
      Tendsto Wseq atTop (𝓝 W) ∧
      Tendsto zclassseq atTop (𝓝 z) ∧
      W (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = h ∧
      (fun t => PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap
          (PParabolic.old_energy_exponent_bridge hn hp2) (z t)) =ᵐ[
            PParabolic.FunctionSpaces.Evolution.timeMeasure b τ] W.interior ∧
      d = PParabolic.Equation.Internal.fluxFunctionalMap hn p
          D.geometry.1 D.geometry.2.2.1 b τ F -
        PParabolic.Equation.Internal.fluxFunctionalMap hn p
          D.geometry.1 D.geometry.2.2.1 b τ
          (PParabolic.Equation.Internal.pFluxLp p
            (PParabolic.Equation.Internal.timeSliceGradientMap hn p
              D.geometry.1 D.geometry.2.2.1 b τ z)) ∧
      ∃ hdseq : ∀ j, MemLp (dseq j) p.dual.q
          (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ),
        Tendsto (fun j => (hdseq j).toLp (dseq j)) atTop (𝓝 d) ∧
        PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
          hn p D.geometry.1 D.geometry.2.2.1
          (PParabolic.old_energy_exponent_bridge hn hp2) W (fun t => d t) := by
  classical
  obtain ⟨W, z, hW, hz, hinit, hrep⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_strong_limits_of_flux_approximants
      hn p hp2 D b τ hbt h F Fseq Fclass Wseq zseq dseq zmemseq zclassseq happrox hforward
  have hpE := PParabolic.old_energy_exponent_bridge hn hp2
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b τ
  let J : PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1 →L[ℝ]
      PParabolic.FunctionSpaces.ValueLp D.carrier :=
    PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap
      (hn := hn) (p := p) (D := D.carrier) (ho := D.geometry.1)
      (hb := D.geometry.2.2.1) hpE
  have hvalueClass (j : ℕ) : (fun t => J (zclassseq j t)) =ᵐ[μ] (Wseq j).interior := by
    unfold PParabolic.Existence.Internal.Replacement.IsForwardFluxApproximationFamily at hforward
    rcases hforward j with ⟨hzclass, _, hvalue, _, _, _, _⟩
    have hzrep : (zclassseq j : PParabolic.FunctionSpaces.Evolution.Time b τ →
        PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1) =ᵐ[μ]
        zseq j := by
      rw [hzclass]
      exact (zmemseq j).coeFn_toLp
    filter_upwards [hzrep, hvalue] with t ht hv
    rw [ht]
    change PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
      hpE (zseq j t) = _
    rw [PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap_apply]
    exact hv
  have hseqData (j : ℕ) :
      MemLp (dseq j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ) ∧
      PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
        hn p D.geometry.1 D.geometry.2.2.1 hpE (Wseq j) (dseq j) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b τ,
        ∀ η : PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1,
          dseq j t η =
            (PParabolic.Equation.Internal.fluxFunctionalMap hn p
              D.geometry.1 D.geometry.2.2.1 b τ
              (PParabolic.Equation.Internal.spaceTimeCylinderLpEquiv
                (D := D.carrier) hbt p.dual.q (Fclass j))) t η -
            (PParabolic.Equation.Internal.fluxFunctionalMap hn p
              D.geometry.1 D.geometry.2.2.1 b τ
              (PParabolic.Equation.Internal.pFluxLp p
                (PParabolic.Equation.Internal.timeSliceGradientMap hn p
                  D.geometry.1 D.geometry.2.2.1 b τ (zclassseq j)))) t η) := by
    unfold PParabolic.Existence.Internal.Replacement.IsForwardFluxApproximationFamily at hforward
    rcases hforward j with ⟨_, hd, _, hderiv, _, _, hflux⟩
    exact ⟨hd, hderiv, hflux⟩
  have hderivLimit := backward_derivative_limit_for_fixed_limits
    hn p hp2 D b τ hbt F Fclass zclassseq dseq (fun j => (hseqData j).1)
    Wseq W z hz hrep hvalueClass happrox (fun j => (hseqData j).2.2)
    (fun j => (hseqData j).2.1)
  rcases hderivLimit with ⟨d, hddef, hdtendsto, hderiv⟩
  exact ⟨W, z, d, hW, hz, hinit, hrep, hddef,
    (fun j => (hseqData j).1), hdtendsto, hderiv⟩

end PParabolic.Existence.Internal.Replacement

end
