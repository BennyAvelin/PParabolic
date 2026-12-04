/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.FunctionSpaces.API.DirichletValueMaps
public import PParabolic.FunctionSpaces.Sobolev.Replacement.FullDifference
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.BochnerIdeal
public import PParabolic.FunctionSpaces.Sobolev.Replacement.Order.FullTruncation
import PParabolic.FunctionSpaces.TimeDependent.StepProductProfiles
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Reusable membership and gradient estimates for the negative-part test in
homogeneous replacement arguments. -/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace PParabolic.Existence.Internal.Replacement.Order

/-- The full Sobolev sum belongs to the
original Bochner class, has the supplied continuous H path, and retains its
literal value and gradient coordinates. -/
theorem memLp_full_add_dirichlet_and_components
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {b T : ℝ} (_hbt : b < T)
    (U Z : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (u : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (huU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (u t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior U t : PParabolic.Space n → ℝ))
    (hzZ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      PParabolic.FunctionSpaces.DirichletSpace.toValueLp
        (PParabolic.old_energy_exponent_bridge hn hp2) (z t) = Z.interior t) :
    MemLp
        (fun t => u t + PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t))
        p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (u t + PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)).val.fst =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D]
          (PParabolic.FunctionSpaces.Evolution.HPath.interior (U + Z) t : PParabolic.Space n → ℝ)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time b T,
        (u t + PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)).val.fst =
          (u t).val.fst + (z t).scalarLp) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time b T,
        (u t + PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)).val.snd =
          (u t).val.snd + (z t).gradientLp) := by
  let incl : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ]
      PParabolic.Sobolev p ho :=
    PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap
  have hzFull : MemLp (fun t => incl (z t)) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := incl.comp_memLp' hz
  have hsum : MemLp (fun t => u t + incl (z t)) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := hu.add hzFull
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [incl] using hsum
  · filter_upwards [huU, hzZ] with t hUt hZt
    have hZscalar : ((z t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior Z t : PParabolic.Space n → ℝ) := by
      have hZclass :
          ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
            (u := z t) (PParabolic.old_energy_exponent_bridge hn hp2)) :
            PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior Z t : PParabolic.Space n → ℝ) := by
        exact Filter.EventuallyEq.of_eq
          (congrArg (fun v : PParabolic.FunctionSpaces.ValueLp D =>
            (v : PParabolic.Space n → ℝ)) hZt)
      exact (PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae
        (PParabolic.old_energy_exponent_bridge hn hp2) (z t)).symm.trans hZclass
    have hcoord : (incl (z t)).val.fst = (z t).scalarLp := by
      simp only [incl, PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_fst]
    have hAddCoord : (u t + incl (z t)).val.fst =
        (u t).val.fst + (incl (z t)).val.fst := rfl
    have hcoordAE := Lp.ext_iff.mp hcoord
    change (u t + incl (z t)).val.fst =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D]
      (PParabolic.FunctionSpaces.Evolution.HPath.interior (U + Z) t : PParabolic.Space n → ℝ)
    rw [hAddCoord]
    filter_upwards [Lp.coeFn_add (u t).val.fst (incl (z t)).val.fst,
      hUt, hZscalar, hcoordAE,
      Lp.coeFn_add (PParabolic.FunctionSpaces.Evolution.HPath.interior U t)
        (PParabolic.FunctionSpaces.Evolution.HPath.interior Z t)]
        with x hAdd hUx hZx hcoordx hPathAdd
    rw [hAdd]
    change ((u t).val.fst x + (incl (z t)).val.fst x) = _
    rw [hUx, hcoordx, hZx]
    change (PParabolic.FunctionSpaces.Evolution.HPath.interior U t :
        PParabolic.FunctionSpaces.ValueLp D) x +
      (PParabolic.FunctionSpaces.Evolution.HPath.interior Z t :
        PParabolic.FunctionSpaces.ValueLp D) x =
      ((PParabolic.FunctionSpaces.Evolution.HPath.interior U t +
        PParabolic.FunctionSpaces.Evolution.HPath.interior Z t :
        PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) x
    exact hPathAdd.symm
  · intro t
    rfl
  · intro t
    rfl

/-- The negative part is a Bochner
zero-trace profile, and its actual full Sobolev class is the negative part
of the full sum. The construction uses the zero-trace order ideal. -/
theorem exists_negative_part_test_memLp
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {b T : ℝ} (hbt : b < T)
    (U Z : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (u : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (huU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (u t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior U t :
          PParabolic.Space n → ℝ))
    (hzZ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      PParabolic.FunctionSpaces.DirichletSpace.toValueLp
        (PParabolic.old_energy_exponent_bridge hn hp2) (z t) = Z.interior t)
    (hu_nonneg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ (u t).val.fst x) :
    MemLp
        (fun t => u t + PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap
          (z t)) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      MemLp
        (fun t => PParabolic.Existence.Internal.Replacement.Order.lowerTest (u t) (z t))
        p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap
          (PParabolic.Existence.Internal.Replacement.Order.lowerTest (u t) (z t)) =
          PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
            (-(u t + PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap
              (z t)))) := by
  let full : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho :=
    fun t => u t + PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap
      (z t)
  have hsum : MemLp full p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    simpa only [full] using
      (PParabolic.Existence.Internal.Replacement.Order.memLp_full_add_dirichlet_and_components hn p hp2 ho hb hbt U Z u z
        hu hz huU hzZ).1
  have hzeroTrace : MemLp
      (fun t => PParabolic.Existence.Internal.Replacement.Order.lowerTest (u t) (z t))
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.Existence.Internal.Replacement.Order.memLp_lowerTest hu hz
  have hclass : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap
        (PParabolic.Existence.Internal.Replacement.Order.lowerTest (u t) (z t)) =
        PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (-full t) := by
    filter_upwards [hu_nonneg] with t ht
    have hdiff : PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap
        (z t) = full t - u t := by
      simp only [full]
      abel
    exact PParabolic.Existence.Internal.Replacement.Order.lowerTest_toSobolev_of_nonneg
      (u t) (full t) (z t) ht hdiff
  refine ⟨hsum, hzeroTrace, ?_⟩
  filter_upwards [hclass] with t ht
  exact ht

/-- Identify the negative-sum gradient
with its strict negative mask and prove both coefficient-one power estimates. -/
theorem gradient_negative_part_test_ae_and_bound
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {b T : ℝ} (hbt : b < T)
    (U Z : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (u : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (huU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (u t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior U t :
          PParabolic.Space n → ℝ))
    (hzZ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      PParabolic.FunctionSpaces.DirichletSpace.toValueLp
        (PParabolic.old_energy_exponent_bridge hn hp2) (z t) = Z.interior t)
    (hU0 : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ U.interior t x) :
    let w : PParabolic.FunctionSpaces.Evolution.Time b T →
        PParabolic.FunctionSpaces.DirichletSpace hn p ho hb :=
      fun t => PParabolic.Existence.Internal.Replacement.Order.lowerTest (u t) (z t)
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((w t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => if (U + Z).interior t x < 0 then
          -((u t).val.snd x + (z t).gradientLp x) else 0)) ∧
    (∫ t, ‖w t‖ ^ p.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      ∫ t, ∫ x, ‖(u t).val.snd x + (z t).gradientLp x‖ ^ p.val
        ∂PParabolic.FunctionSpaces.spatialMeasure D
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T ∧
    (eLpNorm w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal ^
        p.val ≤
      ∫ t, ∫ x, ‖(u t).val.snd x + (z t).gradientLp x‖ ^ p.val
        ∂PParabolic.FunctionSpaces.spatialMeasure D
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  let full : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho :=
    fun t => u t + PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap
      (z t)
  let w : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.DirichletSpace hn p ho hb :=
    fun t => PParabolic.Existence.Internal.Replacement.Order.lowerTest (u t) (z t)
  have hu_nonneg :
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (u t).val.fst x := by
    filter_upwards [huU, hU0] with t hUt hU0t
    filter_upwards [hUt, hU0t] with x hUx hU0x
    rw [hUx]
    exact hU0x
  have hmember := PParabolic.Existence.Internal.Replacement.Order.exists_negative_part_test_memLp
    hn p hp2 ho hb hbt U Z u z hu hz huU hzZ hu_nonneg
  have hclass : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (w t) =
        PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
          (-(full t)) := by
    simpa only [full, w] using hmember.2.2
  have hclassGrad :
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (w t).gradientLp =
          (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
            (-(full t))).val.snd := by
    filter_upwards [hclass] with t ht
    have hsnd := congrArg (fun v : PParabolic.Sobolev p ho => v.val.snd) ht
    simpa only [PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd]
      using hsnd
  have hsumValue : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (full t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (U + Z).interior t := by
    filter_upwards [huU, hzZ] with t hUt hZt
    have hZscalar :
        (z t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (Z.interior t : PParabolic.Space n → ℝ) := by
      have hZclass :
          ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
            (u := z t) (PParabolic.old_energy_exponent_bridge hn hp2)) :
            PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
              (Z.interior t : PParabolic.Space n → ℝ) :=
        Filter.EventuallyEq.of_eq
          (congrArg (fun v : PParabolic.FunctionSpaces.ValueLp D =>
            (v : PParabolic.Space n → ℝ)) hZt)
      exact (PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae
        (PParabolic.old_energy_exponent_bridge hn hp2) (z t)).symm.trans hZclass
    have hcoord : (full t).val.fst = (u t).val.fst + (z t).scalarLp := by
      rfl
    rw [hcoord]
    filter_upwards [Lp.coeFn_add (u t).val.fst (z t).scalarLp, hUt, hZscalar,
      Lp.coeFn_add (U.interior t) (Z.interior t)] with x hadd hUx hZx hpath
    change ((u t).val.fst + (z t).scalarLp) x =
      (U.interior t + Z.interior t) x
    calc
      _ = (u t).val.fst x + (z t).scalarLp x := hadd
      _ = U.interior t x + Z.interior t x := by rw [hUx, hZx]
      _ = (U.interior t + Z.interior t) x := hpath.symm
  have hmasked :
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((w t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => if (U + Z).interior t x < 0 then
            -((u t).val.snd x + (z t).gradientLp x) else 0) := by
    filter_upwards [hclassGrad, hsumValue] with t htGrad htValue
    have hgradFn := Lp.ext_iff.mp htGrad
    have hpositive :=
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_gradient_ae
        (-(full t))
    have hnegativeValue :
        ((-(full t)).val.fst : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => -((full t).val.fst x)) :=
      Lp.coeFn_neg (full t).val.fst
    have hnegativeGradient :
        ((-(full t)).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => -((full t).val.snd x)) :=
      Lp.coeFn_neg (full t).val.snd
    have hfullGradient :
        (full t).val.snd = (u t).val.snd + (z t).gradientLp := by
      rfl
    have hfullGradientFn :
        ((full t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => (u t).val.snd x + (z t).gradientLp x) := by
      rw [hfullGradient]
      exact Lp.coeFn_add (u t).val.snd (z t).gradientLp
    filter_upwards [hgradFn, hpositive, hnegativeValue, hnegativeGradient,
      hfullGradientFn, htValue] with x hw hp hnegValue hnegGradient hsumGradient hsumValue
    calc
      (w t).gradientLp x =
          (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
            (-(full t))).val.snd x := hw
      _ = PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0
          ((-(full t)).val.fst : PParabolic.Space n → ℝ)
          ((-(full t)).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) x := hp
      _ = if 0 < ((-(full t)).val.fst : PParabolic.Space n → ℝ) x then
          ((-(full t)).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) x else 0 := by
        simp only [PParabolic.FunctionSpaces.SobolevTruncation.levelGradient,
          Set.indicator_apply, Set.mem_ofPred_eq]
      _ = if (U + Z).interior t x < 0 then
          -((u t).val.snd x + (z t).gradientLp x) else 0 := by
        rw [hnegValue, hsumValue, hnegGradient, hsumGradient]
        by_cases hx : (U + Z).interior t x < 0 <;> simp [hx]
  have hnorm : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ‖w t‖ ≤ ‖(full t).val.snd‖ := by
    filter_upwards [hclass] with t ht
    have hgrad := congrArg (fun v : PParabolic.Sobolev p ho => v.val.snd) ht
    have hgrad' : (w t).gradientLp =
        (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
          (-(full t))).val.snd := by
      simpa only [PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd]
        using hgrad
    calc
      ‖w t‖ = ‖(w t).gradientLp‖ := by
        rw [PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient]
      _ = ‖(PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
            (-(full t))).val.snd‖ := congrArg norm hgrad'
      _ ≤ ‖(-(full t)).val.snd‖ :=
        PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_gradient_norm_le
          (-(full t))
      _ = ‖(full t).val.snd‖ := by
        change ‖-((full t).val.snd)‖ = ‖(full t).val.snd‖
        exact norm_neg _
  have hfullGradientMem :
      MemLp (fun t => (full t).val.snd) p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    apply MemLp.of_le hmember.1
    · exact (((WithLp.continuous_snd p.q _ _).comp continuous_subtype_val)
        |>.comp_aestronglyMeasurable hmember.1.1)
    · filter_upwards with t
      exact WithLp.norm_snd_le _ (full t).val
  have hwRpow : Integrable (fun t => ‖w t‖ ^ p.val)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    simpa only [PParabolic.Exponent.q_toReal] using
      hmember.2.1.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hfullGradientRpow : Integrable (fun t => ‖(full t).val.snd‖ ^ p.val)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    simpa only [PParabolic.Exponent.q_toReal] using
      hfullGradientMem.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have htimeEstimate :
      (∫ t, ‖w t‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      ∫ t, ‖(full t).val.snd‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    apply integral_mono_ae hwRpow hfullGradientRpow
    filter_upwards [hnorm] with t ht
    exact Real.rpow_le_rpow (norm_nonneg _) ht (by linarith)
  have hspaceEnergy (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
      (∫ x, ‖(u t).val.snd x + (z t).gradientLp x‖ ^ p.val
        ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ‖(full t).val.snd‖ ^ p.val := by
    have hsum : (full t).val.snd = (u t).val.snd + (z t).gradientLp := by
      rfl
    calc
      _ = ∫ x, ‖((u t).val.snd + (z t).gradientLp :
          PParabolic.FunctionSpaces.GradientLp p D) x‖ ^ p.val
          ∂PParabolic.FunctionSpaces.spatialMeasure D := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add (u t).val.snd (z t).gradientLp] with x hx
        exact congrArg (fun y : PParabolic.HilbertVec n => ‖y‖ ^ p.val) hx.symm
      _ = ‖(u t).val.snd + (z t).gradientLp‖ ^ p.val := by
        simpa only [PParabolic.Exponent.q_toReal] using
          PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_lp
            p.q_lt_top.ne ((u t).val.snd + (z t).gradientLp)
      _ = ‖(full t).val.snd‖ ^ p.val := by rw [← hsum]
  have hspaceTimeEnergy :
      (∫ t, ‖(full t).val.snd‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ∫ t, ∫ x, ‖(u t).val.snd x + (z t).gradientLp x‖ ^ p.val
        ∂PParabolic.FunctionSpaces.spatialMeasure D
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t => (hspaceEnergy t).symm
  have htimeEstimate' := htimeEstimate.trans_eq hspaceTimeEnergy
  have hLpPower :
      (eLpNorm w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal ^
          p.val =
        ∫ t, ‖w t‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    have hnonneg : 0 ≤
        ∫ t, ‖w t‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T :=
      integral_nonneg fun t => Real.rpow_nonneg (norm_nonneg _) _
    rw [toReal_eLpNorm hmember.2.1.aestronglyMeasurable]
    rw [lpNorm_eq_integral_norm_rpow_toReal p.q_ne_zero p.q_lt_top.ne
      hmember.2.1.aestronglyMeasurable, PParabolic.Exponent.q_toReal]
    simpa only [PParabolic.Exponent.q_toReal, w] using
      (Real.rpow_inv_rpow hnonneg
        (ENNReal.toReal_pos p.q_ne_zero p.q_lt_top.ne).ne')
  refine ⟨hmasked, htimeEstimate', ?_⟩
  calc
    (eLpNorm w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).toReal ^
        p.val =
      ∫ t, ‖w t‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := hLpPower
    _ ≤ ∫ t, ‖(full t).val.snd‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := htimeEstimate
    _ = ∫ t, ∫ x, ‖(u t).val.snd x + (z t).gradientLp x‖ ^ p.val
        ∂PParabolic.FunctionSpaces.spatialMeasure D
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := hspaceTimeEnergy

end PParabolic.Existence.Internal.Replacement.Order

end
