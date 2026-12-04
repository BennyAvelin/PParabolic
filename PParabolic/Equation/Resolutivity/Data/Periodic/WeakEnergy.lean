/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Resolutivity.Data.Periodic.GraphReflexivity
import PParabolic.Analysis.BochnerFoundations.WeakCompactness
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

open Filter
open scoped ENNReal Topology

noncomputable section

namespace PParabolic.Equation.Internal.Resolutivity.Periodic

open PParabolic.FunctionSpaces.Internal.Periodic

private theorem convexOn_norm_rpow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (q : ℝ) (hq : 1 ≤ q) :
    ConvexOn ℝ Set.univ (fun x : E => ‖x‖ ^ q) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc
      ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb]
  have hpow_mono : ‖a • x + b • y‖ ^ q ≤
      (a * ‖x‖ + b * ‖y‖) ^ q :=
    Real.rpow_le_rpow (norm_nonneg _) hnorm (le_trans (by norm_num) hq)
  have hpow_convex := (convexOn_rpow hq).2 (norm_nonneg x) (norm_nonneg y) ha hb hab
  have hpow_convex' :
      (a * ‖x‖ + b * ‖y‖) ^ q ≤ a * ‖x‖ ^ q + b * ‖y‖ ^ q := by
    simpa only [smul_eq_mul] using hpow_convex
  exact le_trans hpow_mono hpow_convex'

set_option maxHeartbeats 1000000 in
theorem energy_le_liminf_of_graph_weak {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] {p : Exponent}
    {lam : ℝ} (hlam : 0 < lam) (g : ValueL2 n ℓ) (uSeq : ℕ → Graph n ℓ p)
    (u : Graph n ℓ p) (hbound : ∃ R : ℝ, ∀ k, ‖uSeq k‖ ≤ R)
    (hweak : ∀ L : StrongDual ℝ (Graph n ℓ p),
      Tendsto (fun k => L (uSeq k)) atTop (𝓝 (L u))) :
    energy lam g u ≤ liminf (fun k => energy lam g (uSeq k)) atTop := by
  let fValue2 : Graph n ℓ p →L[ℝ] ValueL2 n ℓ :=
    (WithLp.sndL 1 ℝ (GradientLp n ℓ p) (ValueL2 n ℓ)).comp
      ((WithLp.sndL 1 ℝ (ValueLp n ℓ p)
        (WithLp 1 (GradientLp n ℓ p × ValueL2 n ℓ))).comp
        (Graph n ℓ p).subtypeL)
  let fGradient : Graph n ℓ p →L[ℝ] GradientLp n ℓ p :=
    (WithLp.fstL 1 ℝ (GradientLp n ℓ p) (ValueL2 n ℓ)).comp
      ((WithLp.sndL 1 ℝ (ValueLp n ℓ p)
        (WithLp 1 (GradientLp n ℓ p × ValueL2 n ℓ))).comp
        (Graph n ℓ p).subtypeL)
  have hfValue2 : (fun z : Graph n ℓ p => value2 z) = fValue2 := by
    funext z
    simp [fValue2, value2]
  have hfGradient : (fun z : Graph n ℓ p => gradient z) = fGradient := by
    funext z
    simp [fGradient, gradient]
  have hValue2Cont : Continuous (fun z : Graph n ℓ p => value2 z) := by
    rw [hfValue2]
    exact fValue2.continuous
  have hGradientCont : Continuous (fun z : Graph n ℓ p => gradient z) := by
    rw [hfGradient]
    exact fGradient.continuous
  have hresCont : Continuous (fun z : Graph n ℓ p => value2 z - g) :=
    hValue2Cont.sub continuous_const
  have hresNormCont : Continuous (fun z : Graph n ℓ p => ‖value2 z - g‖) :=
    continuous_norm.comp hresCont
  have hgradNormCont : Continuous (fun z : Graph n ℓ p => ‖gradient z‖) :=
    continuous_norm.comp hGradientCont
  have hpval_nonneg : 0 ≤ p.val := le_trans (by norm_num) p.one_lt.le
  have hEnergyEq : energy (p := p) lam g = fun z : Graph n ℓ p =>
      (1 / 2 : ℝ) * ‖value2 z - g‖ ^ (2 : ℕ) +
        (lam / p.val) * ‖gradient z‖ ^ p.val := by
    funext z
    exact energy_eq_norms lam g z
  have hEnergyCont : Continuous (energy (p := p) lam g) := by
    rw [hEnergyEq]
    fun_prop (disch := aesop)
  let fResidualLin : Graph n ℓ p →ₗ[ℝ] ValueL2 n ℓ := fValue2.toLinearMap
  let fResidual : Graph n ℓ p →ᵃ[ℝ] ValueL2 n ℓ :=
    { toFun := fun z => value2 z - g
      linear := fResidualLin
      map_vadd' := by
        intro z v
        change fResidualLin v + fResidualLin z - g = fResidualLin v + (fResidualLin z - g)
        abel }
  let fGradientAff : Graph n ℓ p →ᵃ[ℝ] GradientLp n ℓ p :=
    { toFun := gradient
      linear := fGradient.toLinearMap
      map_vadd' := by
        intro z v
        change fGradient.toLinearMap (v + z) =
          fGradient.toLinearMap v + fGradient.toLinearMap z
        exact fGradient.toLinearMap.map_add v z }
  have hResidualConv : ConvexOn ℝ Set.univ
      (fun z : Graph n ℓ p => ‖value2 z - g‖ ^ (2 : ℕ)) := by
    have h := ConvexOn.comp_affineMap fResidual
      (convexOn_norm_rpow (E := ValueL2 n ℓ) 2 (by norm_num))
    simpa [Function.comp_def, fResidual] using h
  have hGradientConv : ConvexOn ℝ Set.univ
      (fun z : Graph n ℓ p => ‖gradient z‖ ^ p.val) := by
    have h := ConvexOn.comp_affineMap fGradientAff
      (convexOn_norm_rpow (E := GradientLp n ℓ p) p.val (le_of_lt p.one_lt))
    simpa [Function.comp_def, fGradientAff] using h
  have hResidualScaled : ConvexOn ℝ Set.univ
      (fun z : Graph n ℓ p => (1 / 2 : ℝ) * ‖value2 z - g‖ ^ (2 : ℕ)) := by
    simpa only [smul_eq_mul] using
      (ConvexOn.smul (c := (1 / 2 : ℝ)) (by norm_num) hResidualConv)
  have hcoef : 0 ≤ lam / p.val := div_nonneg hlam.le (le_of_lt p.pos)
  have hGradientScaled : ConvexOn ℝ Set.univ
      (fun z : Graph n ℓ p => lam / p.val * ‖gradient z‖ ^ p.val) := by
    simpa only [smul_eq_mul] using (ConvexOn.smul (c := lam / p.val) hcoef hGradientConv)
  have hEnergyConv : ConvexOn ℝ Set.univ (energy (p := p) lam g) := by
    rw [hEnergyEq]
    exact hResidualScaled.add hGradientScaled
  have hlsc := PParabolic.Analysis.Internal.BochnerFoundations.weak_lowerSemicontinuity
    (X := Graph n ℓ p)
  let Fweak : WeakSpace ℝ (Graph n ℓ p) → ℝ := fun y =>
    energy lam g ((toWeakSpace ℝ (Graph n ℓ p)).symm y)
  have hFweakLsc : LowerSemicontinuous Fweak := by
    simpa only [Fweak] using hlsc.2 _ hEnergyCont hEnergyConv
  have hpairingInj : Function.Injective ((topDualPairing ℝ (Graph n ℓ p)).flip) := by
    intro x y hxy
    by_contra hne
    obtain ⟨L, hL⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) hne
    exact hL (DFunLike.congr_fun hxy L)
  have hweakSpace : Tendsto (fun k => toWeakSpace ℝ (Graph n ℓ p) (uSeq k)) atTop
      (𝓝 (toWeakSpace ℝ (Graph n ℓ p) u)) := by
    apply (WeakBilin.tendsto_iff_forall_eval_tendsto
      (B := (topDualPairing ℝ (Graph n ℓ p)).flip) hpairingInj).2
    intro L
    change Tendsto (fun k => L (uSeq k)) atTop (𝓝 (L u))
    exact hweak L
  obtain ⟨R, hR⟩ := hbound
  have hRnonneg : 0 ≤ R := by
    have h0 := hR 0
    exact le_trans (norm_nonneg _) h0
  have henergyLower : ∀ k, 0 ≤ energy lam g (uSeq k) := by
    intro k
    rw [energy_eq_norms]
    exact add_nonneg (mul_nonneg (by norm_num)
        (sq_nonneg ‖value2 (uSeq k) - g‖))
      (mul_nonneg hcoef (Real.rpow_nonneg (norm_nonneg _) _))
  let C : ℝ := (1 / 2 : ℝ) * (R + ‖g‖) ^ (2 : ℕ) +
    (lam / p.val) * R ^ p.val
  have henergyUpper : ∀ k, energy lam g (uSeq k) ≤ C := by
    intro k
    have hnormEq := graph_norm_eq (uSeq k)
    have hgraph := hR k
    rw [hnormEq] at hgraph
    have hvalue2 : ‖value2 (uSeq k)‖ ≤ R := by
      linarith [norm_nonneg (value (uSeq k)), norm_nonneg (gradient (uSeq k))]
    have hgradient : ‖gradient (uSeq k)‖ ≤ R := by
      linarith [norm_nonneg (value (uSeq k)), norm_nonneg (value2 (uSeq k))]
    have hres : ‖value2 (uSeq k) - g‖ ≤ R + ‖g‖ := by
      calc
        ‖value2 (uSeq k) - g‖ ≤ ‖value2 (uSeq k)‖ + ‖g‖ := norm_sub_le _ _
        _ ≤ R + ‖g‖ := add_le_add_left hvalue2 _
    have hresSq : ‖value2 (uSeq k) - g‖ ^ (2 : ℕ) ≤ (R + ‖g‖) ^ (2 : ℕ) := by
      nlinarith [norm_nonneg (value2 (uSeq k) - g), hRnonneg, norm_nonneg g]
    have hgradPow : ‖gradient (uSeq k)‖ ^ p.val ≤ R ^ p.val :=
      Real.rpow_le_rpow (norm_nonneg _) hgradient (le_of_lt p.pos)
    rw [energy_eq_norms]
    dsimp [C]
    exact add_le_add
      (mul_le_mul_of_nonneg_left hresSq (by norm_num))
      (mul_le_mul_of_nonneg_left hgradPow hcoef)
  have hEnergyBoundedAbove : IsBoundedUnder (· ≤ ·) atTop
      (fun k => energy lam g (uSeq k)) := by
    refine ⟨C, ?_⟩
    simpa only [Filter.eventually_map] using Eventually.of_forall henergyUpper
  have hEnergyBoundedBelow : IsBoundedUnder (· ≥ ·) atTop
      (fun k => energy lam g (uSeq k)) := by
    refine ⟨0, ?_⟩
    simpa only [Filter.eventually_map] using Eventually.of_forall henergyLower
  apply (Filter.le_liminf_iff' hEnergyBoundedAbove.isCoboundedUnder_flip
    hEnergyBoundedBelow).2
  intro a ha
  have hEventually : ∀ᶠ y in 𝓝 (toWeakSpace ℝ (Graph n ℓ p) u), a < Fweak y :=
    hFweakLsc (toWeakSpace ℝ (Graph n ℓ p) u) a ha
  have hEventuallySeq := hweakSpace.eventually hEventually
  have hEventuallySeq' : ∀ᶠ k in atTop, a ≤ energy lam g (uSeq k) := by
    filter_upwards [hEventuallySeq] with k hk
    exact le_of_lt (by simpa only [Fweak, LinearEquiv.symm_apply_apply] using hk)
  exact hEventuallySeq'

end PParabolic.Equation.Internal.Resolutivity.Periodic

end
