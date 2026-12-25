/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Positive-part tests for two resolvents give the oriented estimates used in
the `L∞` contraction. -/
module

public import PParabolic.Equation.Resolutivity.Data.Euler
public import PParabolic.FunctionSpaces.ParabolicSobolev.Data.HomogeneousTruncation
import PParabolic.Equation.Operator.Euler.FluxCalculus
import PParabolic.FunctionSpaces.Sobolev.WeakGradient
import Mathlib.MeasureTheory.Function.LpSpace.Basic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Data
end Wiener.Resolutivity.Data


@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Wiener.Resolutivity.Data

private theorem real_enorm_eq_ofReal_abs (x : ℝ) :
    ‖x‖ₑ = ENNReal.ofReal |x| := by
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h, Real.enorm_eq_ofReal h]
  · have hx : x < 0 := lt_of_not_ge h
    have hn : 0 ≤ -x := by linarith
    calc
      ‖x‖ₑ = ‖-(-x)‖ₑ := by rw [neg_neg]
      _ = ‖-x‖ₑ := by rw [enorm_neg]
      _ = ENNReal.ofReal (-x) := Real.enorm_eq_ofReal hn
      _ = ENNReal.ofReal |x| := by rw [abs_of_neg hx]

private theorem positivePartDifference_test {n : ℕ} (p : PParabolic.Exponent)
    (hn : 1 ≤ n) (lam : ℝ) (hlam : 0 < lam)
    (g₁ g₂ : Lp ℝ 2 (volume : Measure (PParabolic.Space n)))
    (M : ℝ) (hM : 0 ≤ M)
    (hdata : ∀ᵐ x ∂volume, |(g₁ - g₂) x| ≤ M) :
    let U₁ := PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g₁
    let U₂ := PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g₂
    ∃ w : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p,
      (w.val.fst =ᵐ[volume] fun x => max (U₁.val.fst x - U₂.val.fst x - M) 0) ∧
      (w.val.snd =ᵐ[volume] fun x =>
        {x | M < U₁.val.fst x - U₂.val.fst x}.indicator
          (fun x => U₁.val.snd x - U₂.val.snd x) x) ∧
      (∀ᵐ x ∂volume, 0 ≤ w.val.fst x ∧
        w.val.fst x ≤ |U₁.val.fst x - U₂.val.fst x|) ∧
      (∀ᵐ x ∂volume,
        (w.val.fst x) ^ 2 ≤
          ((U₁.val.fst x - U₂.val.fst x) - (g₁ - g₂) x) * w.val.fst x) ∧
      0 ≤ ∫ x, inner ℝ (PParabolic.Equation.pFlux p (U₁.val.snd x) -
        PParabolic.Equation.pFlux p (U₂.val.snd x)) (w.val.snd x) ∂volume ∧
      (∫ x, (w.val.fst x) ^ 2 ∂volume = 0) ∧
      (∀ᵐ x ∂volume, U₁.val.fst x - U₂.val.fst x ≤ M) := by
  dsimp only
  let U₁ := PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g₁
  let U₂ := PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g₂
  let z₀ : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p := U₁ - U₂
  have hzweak0 := (PParabolic.FunctionSpaces.Resolutivity.mem_wholeSpaceHomogeneousGraphSubmodule_iff p z₀.val).mp z₀.property
  have hzweak : PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ (z₀.val.fst : PParabolic.Space n → ℝ)
      (fun x => (z₀.val.snd x).toVec) := by
    simpa only [PParabolic.HilbertVec.toVec] using hzweak0
  let z : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p := ⟨z₀.val, hzweak⟩
  let f : PParabolic.Space n → ℝ := fun x =>
    PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart M (z.val.fst x)
  let G : PParabolic.Space n → PParabolic.HilbertVec n := fun x =>
    PParabolic.FunctionSpaces.SobolevTruncation.levelGradient M (z.val.fst : PParabolic.Space n → ℝ)
      (fun y => z.val.snd y) x
  have htr := PParabolic.FunctionSpaces.Internal.homtrunc_A3 p z M
  let wv : Lp ℝ 2 (volume : Measure (PParabolic.Space n)) := htr.1.toLp f
  let wG : Lp (PParabolic.HilbertVec n) p.q (volume : Measure (PParabolic.Space n)) :=
    htr.2.1.toLp G
  have hwval : (wv : PParabolic.Space n → ℝ) =ᵐ[volume] f :=
    MeasureTheory.MemLp.coeFn_toLp htr.1
  have hwgrad : (wG : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume] G :=
    MeasureTheory.MemLp.coeFn_toLp htr.2.1
  have hwvalR : (wv : PParabolic.Space n → ℝ) =ᵐ[volume.restrict Set.univ] f := by
    simpa only [Measure.restrict_univ] using hwval
  have hwgradR : ∀ i : Fin n,
      (fun x => (wG x).toVec i) =ᵐ[volume.restrict Set.univ]
        fun x => (G x).toVec i := by
    intro i
    have hcoord : (fun x => (wG x).toVec i) =ᵐ[volume]
        fun x => (G x).toVec i := by
      filter_upwards [hwgrad] with x hx
      rw [hx]
    simpa only [Measure.restrict_univ] using hcoord
  have hwweak : PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ (wv : PParabolic.Space n → ℝ)
      (fun x => (wG x).toVec) :=
    PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae hwvalR.symm (fun i => (hwgradR i).symm) htr.2.2.1
  let pair : WithLp 1 (Lp ℝ 2 (volume : Measure (PParabolic.Space n)) ×
      Lp (PParabolic.HilbertVec n) p.q (volume : Measure (PParabolic.Space n))) :=
    WithLp.toLp 1 (wv, wG)
  have hpairmem : pair ∈ PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p := by
    apply (PParabolic.FunctionSpaces.Resolutivity.mem_wholeSpaceHomogeneousGraphSubmodule_iff p pair).2
    change PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ (wv : PParabolic.Space n → ℝ)
      (fun x i => (wG x).ofLp i)
    exact hwweak
  let wsub : PParabolic.FunctionSpaces.Resolutivity.wholeSpaceHomogeneousGraphSubmodule (n := n) p := ⟨pair, hpairmem⟩
  let w : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p := ⟨pair, hwweak⟩
  have hwvalSource : (w.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume]
      fun x => PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart M (z.val.fst x) := by
    simpa only [w, pair, WithLp.toLp_fst] using hwval
  have hwgradSource : (w.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume]
      fun x => PParabolic.FunctionSpaces.SobolevTruncation.levelGradient M
        (z.val.fst : PParabolic.Space n → ℝ) (fun y => z.val.snd y) x := by
    simpa only [w, pair, WithLp.toLp_snd] using hwgrad
  have hzval : (z.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume]
      fun x => U₁.val.fst x - U₂.val.fst x := by
    change (fun x => (U₁.val.fst - U₂.val.fst) x) =ᵐ[volume] _
    exact Lp.coeFn_sub _ _
  have hzgrad : (z.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume]
      fun x => U₁.val.snd x - U₂.val.snd x := by
    change (fun x => (U₁.val.snd - U₂.val.snd) x) =ᵐ[volume] _
    exact Lp.coeFn_sub _ _
  have htestval : (w.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume]
      fun x => max (U₁.val.fst x - U₂.val.fst x - M) 0 := by
    filter_upwards [hwvalSource, hzval] with x hx hz
    rw [hx, hz]
    simp [PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart,
      max_eq_right (neg_nonpos.mpr hM)]
  have htestgrad : (w.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume]
      fun x => {x | M < U₁.val.fst x - U₂.val.fst x}.indicator
        (fun x => U₁.val.snd x - U₂.val.snd x) x := by
    filter_upwards [hwgradSource, hzval, hzgrad] with x hx hzv hzg
    rw [hx]
    change {y | M < z.val.fst y}.indicator (fun y => z.val.snd y) x = _
    by_cases hc : M < z.val.fst x
    · have hc' : M < U₁.val.fst x - U₂.val.fst x := by rw [hzv] at hc; exact hc
      simp [hc, hc', hzg]
    · have hc' : ¬ M < U₁.val.fst x - U₂.val.fst x := by
        intro h
        apply hc
        rwa [hzv]
      simp [hc, hc']
  have htestRange : ∀ᵐ x ∂volume,
      0 ≤ w.val.fst x ∧ w.val.fst x ≤ |U₁.val.fst x - U₂.val.fst x| := by
    filter_upwards [htestval] with x hw
    rw [hw]
    constructor
    · exact le_max_right _ _
    · apply max_le
      · have habs := le_abs_self (U₁.val.fst x - U₂.val.fst x)
        linarith [hM]
      · exact abs_nonneg _
  have htestsub : (wsub.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume]
      (w.val.fst : PParabolic.Space n → ℝ) := by
    filter_upwards [] with x
    rfl
  have htestgradSub : (wsub.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume]
      (w.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) := by
    filter_upwards [] with x
    rfl
  have hEuler₁ := (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent_euler_characterization p hn lam hlam g₁).1 wsub
  have hEuler₂ := (PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent_euler_characterization p hn lam hlam g₂).1 wsub
  have hvalDiffInt : Integrable
      (fun x => ((U₁.val.fst - g₁) x - (U₂.val.fst - g₂) x) * wsub.val.fst x) volume := by
    have h₁ : Integrable
        (fun x => ((U₁.val.fst - g₁) x) * wsub.val.fst x) volume := hEuler₁.1
    have h₂ : Integrable
        (fun x => ((U₂.val.fst - g₂) x) * wsub.val.fst x) volume := hEuler₂.1
    have htemp := h₁.sub h₂
    apply htemp.congr
    filter_upwards [] with x
    change ((U₁.val.fst - g₁) x) * wsub.val.fst x -
      ((U₂.val.fst - g₂) x) * wsub.val.fst x = _
    ring
  have hfluxDiffInt : Integrable
      (fun x => inner ℝ (PParabolic.Equation.pFlux p (U₁.val.snd x) -
        PParabolic.Equation.pFlux p (U₂.val.snd x)) (wsub.val.snd x)) volume := by
    have h₁ : Integrable
        (fun x => inner ℝ (PParabolic.Equation.pFlux p (U₁.val.snd x)) (wsub.val.snd x)) volume :=
      hEuler₁.2.1
    have h₂ : Integrable
        (fun x => inner ℝ (PParabolic.Equation.pFlux p (U₂.val.snd x)) (wsub.val.snd x)) volume :=
      hEuler₂.2.1
    apply (h₁.sub h₂).congr
    filter_upwards [] with x
    change inner ℝ (PParabolic.Equation.pFlux p (U₁.val.snd x)) (wsub.val.snd x) -
      inner ℝ (PParabolic.Equation.pFlux p (U₂.val.snd x)) (wsub.val.snd x) = _
    rw [inner_sub_left]
  have hFae : (fun x =>
      ((U₁.val.fst - g₁) x - (U₂.val.fst - g₂) x) * wsub.val.fst x) =ᵐ[volume]
      fun x => ((U₁.val.fst x - U₂.val.fst x) - (g₁ - g₂) x) * wsub.val.fst x := by
    have h₁ : (fun x => (U₁.val.fst - g₁) x) =ᵐ[volume]
        fun x => U₁.val.fst x - g₁ x := Lp.coeFn_sub _ _
    have h₂ : (fun x => (U₂.val.fst - g₂) x) =ᵐ[volume]
        fun x => U₂.val.fst x - g₂ x := Lp.coeFn_sub _ _
    have h₄ : (fun x => (g₁ - g₂) x) =ᵐ[volume]
        fun x => g₁ x - g₂ x := Lp.coeFn_sub _ _
    filter_upwards [h₁, h₂, h₄] with x h₁ h₂ h₄
    rw [h₁, h₂, h₄]
    ring
  have hsplitVal : (fun x =>
      (((U₁.val.fst - g₁) x - (U₂.val.fst - g₂) x) * wsub.val.fst x)) =ᵐ[volume]
      fun x => ((U₁.val.fst - g₁) x) * wsub.val.fst x -
        ((U₂.val.fst - g₂) x) * wsub.val.fst x := by
    filter_upwards [] with x
    ring
  have hJeq : (fun x =>
      inner ℝ (PParabolic.Equation.pFlux p (U₁.val.snd x)) (wsub.val.snd x) -
        inner ℝ (PParabolic.Equation.pFlux p (U₂.val.snd x)) (wsub.val.snd x)) =ᵐ[volume]
      fun x => inner ℝ (PParabolic.Equation.pFlux p (U₁.val.snd x) -
        PParabolic.Equation.pFlux p (U₂.val.snd x)) (wsub.val.snd x) := by
    filter_upwards [] with x
    rw [inner_sub_left]
  have hEq :
      (∫ x, ((U₁.val.fst x - U₂.val.fst x) - (g₁ - g₂) x) * wsub.val.fst x ∂volume) +
        lam * (∫ x, inner ℝ (PParabolic.Equation.pFlux p (U₁.val.snd x) -
          PParabolic.Equation.pFlux p (U₂.val.snd x)) (wsub.val.snd x) ∂volume) = 0 := by
    calc
      _ = (∫ x, ((U₁.val.fst - g₁) x - (U₂.val.fst - g₂) x) * wsub.val.fst x ∂volume) +
          lam * (∫ x, inner ℝ (PParabolic.Equation.pFlux p (U₁.val.snd x) -
            PParabolic.Equation.pFlux p (U₂.val.snd x)) (wsub.val.snd x) ∂volume) := by
              rw [integral_congr_ae hFae.symm, integral_congr_ae hJeq.symm]
      _ = ((∫ x, ((U₁.val.fst - g₁) x) * wsub.val.fst x ∂volume) -
          (∫ x, ((U₂.val.fst - g₂) x) * wsub.val.fst x ∂volume)) +
          lam * ((∫ x, inner ℝ (PParabolic.Equation.pFlux p (U₁.val.snd x))
              (wsub.val.snd x) ∂volume) -
            (∫ x, inner ℝ (PParabolic.Equation.pFlux p (U₂.val.snd x))
              (wsub.val.snd x) ∂volume)) := by
              rw [integral_congr_ae hsplitVal,
                integral_sub hEuler₁.1 hEuler₂.1,
                integral_congr_ae hJeq.symm,
                integral_sub hEuler₁.2.1 hEuler₂.2.1]
      _ = 0 := by linarith [hEuler₁.2.2, hEuler₂.2.2]
  have hfluxPoint : ∀ᵐ x ∂volume,
      0 ≤ inner ℝ (PParabolic.Equation.pFlux p (U₁.val.snd x) -
        PParabolic.Equation.pFlux p (U₂.val.snd x)) (w.val.snd x) := by
    filter_upwards [htestgrad, hzgrad] with x hwg hzg
    by_cases hx : M < U₁.val.fst x - U₂.val.fst x
    · have hwg' : w.val.snd x = U₁.val.snd x - U₂.val.snd x := by
        rw [hwg]
        exact Set.indicator_of_mem
          (show x ∈ {y | M < U₁.val.fst y - U₂.val.fst y} from hx) _
      rw [hwg']
      exact PParabolic.Equation.Internal.pFlux_monotone p (U₁.val.snd x) (U₂.val.snd x)
    · have hxnot : x ∉ {y | M < U₁.val.fst y - U₂.val.fst y} := by
        change ¬ M < U₁.val.fst x - U₂.val.fst x
        exact hx
      have hwg' : w.val.snd x = 0 := by
        rw [hwg]
        exact Set.indicator_of_notMem hxnot _
      rw [hwg']
      simp
  have hfluxPointSub : ∀ᵐ x ∂volume,
      0 ≤ inner ℝ (PParabolic.Equation.pFlux p (U₁.val.snd x) -
        PParabolic.Equation.pFlux p (U₂.val.snd x)) (wsub.val.snd x) := by
    filter_upwards [hfluxPoint, htestgradSub] with x hx hgrad
    rw [← hgrad]
    exact hx
  have hfluxNonneg :
      0 ≤ ∫ x, inner ℝ (PParabolic.Equation.pFlux p (U₁.val.snd x) -
        PParabolic.Equation.pFlux p (U₂.val.snd x)) (wsub.val.snd x) ∂volume :=
    integral_nonneg_of_ae hfluxPointSub
  have hvaluePoint : ∀ᵐ x ∂volume,
      (w.val.fst x) ^ 2 ≤
        ((U₁.val.fst x - U₂.val.fst x) - (g₁ - g₂) x) * w.val.fst x := by
    filter_upwards [htestval, hdata] with x hw hd
    have hg : (g₁ - g₂) x ≤ M := (abs_le.mp hd).2
    by_cases hx : U₁.val.fst x - U₂.val.fst x - M ≤ 0
    · rw [hw, max_eq_right hx]
      simp
    · have hxpos : 0 < U₁.val.fst x - U₂.val.fst x - M := lt_of_not_ge hx
      rw [hw, max_eq_left hxpos.le]
      nlinarith
  have hsquareInt : Integrable (fun x => (w.val.fst x) ^ 2) volume :=
    (Lp.memLp (w.val.fst)).integrable_sq
  have hvalueIntegrable : Integrable
      (fun x => ((U₁.val.fst x - U₂.val.fst x) - (g₁ - g₂) x) * w.val.fst x) volume := by
    apply hvalDiffInt.congr
    filter_upwards [hFae, htestsub] with x hF htest
    rw [hF, ← htest]
  have hvalueBound :
      ∫ x, (w.val.fst x) ^ 2 ∂volume ≤
        ∫ x, ((U₁.val.fst x - U₂.val.fst x) - (g₁ - g₂) x) * w.val.fst x ∂volume :=
    integral_mono_ae hsquareInt hvalueIntegrable hvaluePoint
  have hEqSub :
      (∫ x, ((U₁.val.fst x - U₂.val.fst x) - (g₁ - g₂) x) * w.val.fst x ∂volume) +
        lam * (∫ x, inner ℝ (PParabolic.Equation.pFlux p (U₁.val.snd x) -
          PParabolic.Equation.pFlux p (U₂.val.snd x)) (w.val.snd x) ∂volume) = 0 := by
    have hfluxEq :
        (fun x => inner ℝ (PParabolic.Equation.pFlux p (U₁.val.snd x) -
          PParabolic.Equation.pFlux p (U₂.val.snd x)) (wsub.val.snd x)) =ᵐ[volume]
        fun x => inner ℝ (PParabolic.Equation.pFlux p (U₁.val.snd x) -
          PParabolic.Equation.pFlux p (U₂.val.snd x)) (w.val.snd x) := by
      filter_upwards [htestgradSub] with x hx
      rw [hx]
    rw [← integral_congr_ae hfluxEq]
    exact hEq
  have hvalLeZero :
      ∫ x, ((U₁.val.fst x - U₂.val.fst x) - (g₁ - g₂) x) * w.val.fst x ∂volume ≤ 0 := by
    have hLam : 0 ≤ lam * (∫ x, inner ℝ
        (PParabolic.Equation.pFlux p (U₁.val.snd x) - PParabolic.Equation.pFlux p (U₂.val.snd x))
        (w.val.snd x) ∂volume) := mul_nonneg hlam.le hfluxNonneg
    linarith [hEqSub]
  have hsqZero : ∫ x, (w.val.fst x) ^ 2 ∂volume = 0 := by
    have hnonneg : 0 ≤ ∫ x, (w.val.fst x) ^ 2 ∂volume :=
      integral_nonneg (fun x => sq_nonneg (w.val.fst x))
    linarith [hvalueBound]
  have hsqAE : (fun x => (w.val.fst x) ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all volume fun x => sq_nonneg (w.val.fst x)) hsquareInt).mp hsqZero
  have hwZero : (w.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume] 0 := by
    filter_upwards [hsqAE] with x hx
    have hx' : (w.val.fst x) ^ 2 = 0 := by simpa using hx
    exact (sq_eq_zero_iff).mp hx'
  have hupper : ∀ᵐ x ∂volume, U₁.val.fst x - U₂.val.fst x ≤ M := by
    filter_upwards [hwZero, htestval] with x hzero hw
    by_contra hnlt
    have hxpos : 0 < U₁.val.fst x - U₂.val.fst x - M := by linarith
    rw [hw, max_eq_left hxpos.le] at hzero
    have hdiff : U₁.val.fst x - U₂.val.fst x - M = 0 := by simpa using hzero
    linarith
  exact ⟨w, htestval, htestgrad, htestRange, hvaluePoint, hfluxNonneg, hsqZero, hupper⟩

/-- The resolvent's actual positive-part difference tests prove its
L-infinity contraction. The test fields, their flux and value inequalities,
and the zero integrals for both orientations hold together with the bound. -/
theorem _root_.PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent_positivePart_difference_test {n : ℕ}
    (p : PParabolic.Exponent) (hn : 1 ≤ n) (lam : ℝ) (hlam : 0 < lam)
    (g₁ g₂ : Lp ℝ 2 (volume : Measure (PParabolic.Space n)))
    (hdata : MemLp (fun x : PParabolic.Space n => (g₁ - g₂) x)
      (⊤ : ENNReal) volume) :
    let U₁ := PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g₁
    let U₂ := PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g₂
    let M := ‖hdata.toLp (fun x : PParabolic.Space n => (g₁ - g₂) x)‖
    (∃ w₁₂ : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p,
      (w₁₂.val.fst =ᵐ[volume] fun x => max (U₁.val.fst x - U₂.val.fst x - M) 0) ∧
      (w₁₂.val.snd =ᵐ[volume] fun x =>
        {x | M < U₁.val.fst x - U₂.val.fst x}.indicator
          (fun x => U₁.val.snd x - U₂.val.snd x) x) ∧
      (∀ᵐ x ∂volume, 0 ≤ w₁₂.val.fst x ∧
        w₁₂.val.fst x ≤ |U₁.val.fst x - U₂.val.fst x|) ∧
      (∀ᵐ x ∂volume,
        (w₁₂.val.fst x) ^ 2 ≤
          ((U₁.val.fst x - U₂.val.fst x) - (g₁ - g₂) x) * w₁₂.val.fst x) ∧
      0 ≤ ∫ x, inner ℝ (PParabolic.Equation.pFlux p (U₁.val.snd x) -
        PParabolic.Equation.pFlux p (U₂.val.snd x)) (w₁₂.val.snd x) ∂volume ∧
      (∫ x, (w₁₂.val.fst x) ^ 2 ∂volume = 0) ∧
      (∀ᵐ x ∂volume, U₁.val.fst x - U₂.val.fst x ≤ M)) ∧
    (∃ w₂₁ : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p,
      (w₂₁.val.fst =ᵐ[volume] fun x => max (U₂.val.fst x - U₁.val.fst x - M) 0) ∧
      (w₂₁.val.snd =ᵐ[volume] fun x =>
        {x | M < U₂.val.fst x - U₁.val.fst x}.indicator
          (fun x => U₂.val.snd x - U₁.val.snd x) x) ∧
      (∀ᵐ x ∂volume, 0 ≤ w₂₁.val.fst x ∧
        w₂₁.val.fst x ≤ |U₂.val.fst x - U₁.val.fst x|) ∧
      (∀ᵐ x ∂volume,
        (w₂₁.val.fst x) ^ 2 ≤
          ((U₂.val.fst x - U₁.val.fst x) - (g₂ - g₁) x) * w₂₁.val.fst x) ∧
      0 ≤ ∫ x, inner ℝ (PParabolic.Equation.pFlux p (U₂.val.snd x) -
        PParabolic.Equation.pFlux p (U₁.val.snd x)) (w₂₁.val.snd x) ∂volume ∧
      (∫ x, (w₂₁.val.fst x) ^ 2 ∂volume = 0) ∧
      (∀ᵐ x ∂volume, U₂.val.fst x - U₁.val.fst x ≤ M)) ∧
    ∃ hOut : MemLp (fun x => U₁.val.fst x - U₂.val.fst x)
        (⊤ : ENNReal) volume,
      ‖hOut.toLp (fun x => U₁.val.fst x - U₂.val.fst x)‖ ≤
        ‖hdata.toLp (fun x : PParabolic.Space n => (g₁ - g₂) x)‖ := by
  dsimp only
  let U₁ := PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g₁
  let U₂ := PParabolic.Equation.Internal.Resolutivity.Data.wholeSpaceResolvent p hn lam hlam g₂
  let d : PParabolic.Space n → ℝ := fun x => (g₁ - g₂) x
  let M : ℝ := ‖hdata.toLp d‖
  have hM : 0 ≤ M := norm_nonneg _
  have hdTop : eLpNorm d (⊤ : ENNReal) volume ≠ ⊤ :=
    ne_of_lt hdata.eLpNorm_lt_top
  have hnormData : ‖hdata.toLp d‖ = (eLpNorm d (⊤ : ENNReal) volume).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp hdata)]
  have hdataBound : ∀ᵐ x ∂volume, |d x| ≤ M := by
    have hess : ∀ᵐ x ∂volume, ‖d x‖ₑ ≤ eLpNorm d (⊤ : ENNReal) volume := by
      rw [eLpNorm_exponent_top hdata.aestronglyMeasurable, eLpNormEssSup_eq_essSup_enorm]
      exact ae_le_essSup
    have hMnorm : eLpNorm d (⊤ : ENNReal) volume = ENNReal.ofReal M := by
      calc
        _ = ENNReal.ofReal ((eLpNorm d (⊤ : ENNReal) volume).toReal) :=
          (ENNReal.ofReal_toReal hdTop).symm
        _ = _ := by
          rw [← hnormData]
    filter_upwards [hess] with x hx
    rw [Wiener.Resolutivity.Data.real_enorm_eq_ofReal_abs, hMnorm] at hx
    exact (ENNReal.ofReal_le_ofReal_iff hM).mp hx
  have hdataBoundRev : ∀ᵐ x ∂volume, |(g₂ - g₁) x| ≤ M := by
    filter_upwards [hdataBound, Lp.coeFn_sub g₁ g₂, Lp.coeFn_sub g₂ g₁]
      with x hx h₁₂ h₂₁
    calc
      |(g₂ - g₁) x| = |g₂ x - g₁ x| := by rw [h₂₁]; rfl
      _ = |g₁ x - g₂ x| := abs_sub_comm _ _
      _ = |(g₁ - g₂) x| := by rw [h₁₂]; rfl
      _ ≤ M := by simpa [d] using hx
  obtain ⟨w₁₂, hv₁₂, hg₁₂, hr₁₂, hi₁₂, hf₁₂, hz₁₂, hu₁₂⟩ :=
    Wiener.Resolutivity.Data.positivePartDifference_test p hn lam hlam g₁ g₂ M hM hdataBound
  obtain ⟨w₂₁, hv₂₁, hg₂₁, hr₂₁, hi₂₁, hf₂₁, hz₂₁, hu₂₁⟩ :=
    Wiener.Resolutivity.Data.positivePartDifference_test p hn lam hlam g₂ g₁ M hM hdataBoundRev
  have hAbs : ∀ᵐ x ∂volume, |U₁.val.fst x - U₂.val.fst x| ≤ M := by
    filter_upwards [hu₁₂, hu₂₁] with x h₁ h₂
    rw [abs_le]
    constructor <;> linarith
  have hnormBound : ∀ᵐ x ∂volume,
      ‖U₁.val.fst x - U₂.val.fst x‖ ≤ M := by
    filter_upwards [hAbs] with x hx
    simpa only [Real.norm_eq_abs] using hx
  have hOut : MemLp (fun x => U₁.val.fst x - U₂.val.fst x)
      (⊤ : ENNReal) volume :=
    memLp_top_of_bound
      ((Lp.aestronglyMeasurable U₁.val.fst).sub (Lp.aestronglyMeasurable U₂.val.fst))
      M hnormBound
  have hOutTop : eLpNorm (fun x => U₁.val.fst x - U₂.val.fst x)
      (⊤ : ENNReal) volume ≠ ⊤ := ne_of_lt hOut.eLpNorm_lt_top
  have hOutBound : eLpNorm (fun x => U₁.val.fst x - U₂.val.fst x)
      (⊤ : ENNReal) volume ≤ ENNReal.ofReal M := by
    rw [eLpNorm_exponent_top hOut.aestronglyMeasurable, eLpNormEssSup_eq_essSup_enorm]
    have hEnormBound : (fun x => ‖U₁.val.fst x - U₂.val.fst x‖ₑ) ≤ᵐ[volume]
        fun _ => ENNReal.ofReal M := by
      filter_upwards [hnormBound] with x hx
      rw [Wiener.Resolutivity.Data.real_enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal hx
    have hbounded : Filter.IsCoboundedUnder (fun a b : ENNReal => a ≤ b)
        (ae volume) (fun x => ‖U₁.val.fst x - U₂.val.fst x‖ₑ) :=
      ⟨0, fun _ _ => bot_le⟩
    exact essSup_le_of_ae_le (ENNReal.ofReal M) hEnormBound hbounded
  have hNormLe : ‖hOut.toLp (fun x => U₁.val.fst x - U₂.val.fst x)‖ ≤ M := by
    rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp hOut)]
    have hreal := (ENNReal.toReal_le_toReal hOutTop ENNReal.ofReal_ne_top).2 hOutBound
    rw [ENNReal.toReal_ofReal hM] at hreal
    exact hreal
  refine ⟨⟨w₁₂, hv₁₂, hg₁₂, hr₁₂, hi₁₂, hf₁₂, hz₁₂, hu₁₂⟩,
    ⟨w₂₁, hv₂₁, hg₂₁, hr₂₁, hi₂₁, hf₂₁, hz₂₁, hu₂₁⟩, ?_⟩
  exact ⟨hOut, by simpa only [M] using hNormLe⟩

end Wiener.Resolutivity.Data

end
