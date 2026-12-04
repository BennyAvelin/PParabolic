/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.BochnerIdeal
public import PParabolic.FunctionSpaces.Sobolev.Replacement.Order.FullTruncation
import Mathlib.Tactic
public import PParabolic.Existence.LocalEnergy.Weak.AveragedResidual.AuxiliaryZeroTraceSlices
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Testing
end Wiener.LocalEnergy.Weak.Testing


/-! Original source and majorant slices supply the positive-difference path
consumed by the capped auxiliary test. -/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
open Wiener.Evolution
open Wiener.Evolution

namespace Wiener.LocalEnergy.Weak.Testing
open LocalEnergy.Weak LocalEnergy.Weak.AveragedResidual

theorem _root_.PParabolic.Existence.Internal.LocalEnergy.Weak.Testing.exists_original_difference_positive_path
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    {U V : PParabolic.Space n × ℝ → ℝ} {GU GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (_hU : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U GU) (_hV : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V GV)
    (zU : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (zV : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (hUrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (zU t).scalarLp ∧
      (fun x => GU (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (zU t).gradientLp)
    (hVrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((zV t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => V (x,t.val)) ∧
      ((zV t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => GV (x,t.val)))
    (hVnonneg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ (zV t).val.fst x) :
    let Q : PParabolic.Space n × ℝ → ℝ := fun y => U y-V y
    let GQ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => GU y-GV y
    ∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((z t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => max (Q (x,t.val)) 0) ∧
        ((z t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => if 0 < Q (x,t.val) then GQ (x,t.val) else 0) := by
  let Q : PParabolic.Space n × ℝ → ℝ := fun y => U y-V y
  let GQ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => GU y-GV y
  let C : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho := fun t =>
    PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zU t)
  let Dclass : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho := fun t => C t-zV t
  let z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun t =>
    PParabolic.Existence.Internal.Replacement.Order.lowerTest (zV t) (-zU t)
  have hclass : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t) =
        PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (Dclass t) := by
    filter_upwards [hVnonneg] with t htn
    have hdiff : PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (-zU t) =
        zV t - C t - zV t := by
      calc
        PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (-zU t) = -C t := by
          simp only [C, map_neg]
        _ = zV t-C t-zV t := by abel
    have hlow := PParabolic.Existence.Internal.Replacement.Order.lowerTest_toSobolev_of_nonneg
      (zV t) (zV t-C t) (-zU t) htn hdiff
    have hEq : -(zV t-C t) = Dclass t := by
      dsimp only [Dclass]
      abel
    change PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap
      (PParabolic.Existence.Internal.Replacement.Order.lowerTest (zV t) (-zU t)) = _
    exact hlow.trans (congrArg PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass hEq)
  have hCval (t : PParabolic.FunctionSpaces.Evolution.Time b T) : (C t).val.fst = (zU t).scalarLp := by
    rfl
  have hCgrad (t : PParabolic.FunctionSpaces.Evolution.Time b T) : (C t).val.snd = (zU t).gradientLp := by
    rfl
  have hDfst (t : PParabolic.FunctionSpaces.Evolution.Time b T) : (Dclass t).val.fst = (C t).val.fst-(zV t).val.fst := by
    simp [Dclass]
  have hDsnd (t : PParabolic.FunctionSpaces.Evolution.Time b T) : (Dclass t).val.snd = (C t).val.snd-(zV t).val.snd := by
    simp [Dclass]
  have hDval : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((Dclass t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => Q (x,t.val)) := by
    filter_upwards [hUrep,hVrep] with t htU htV
    filter_upwards [Lp.coeFn_sub (C t).val.fst (zV t).val.fst,htU.1,htV.1] with x hsub hU hV
    calc
      (Dclass t).val.fst x = (C t).val.fst x-(zV t).val.fst x := by
        rw [hDfst t]
        exact hsub
      _ = (zU t).scalarLp x-V (x,t.val) := by rw [hCval t,hV]
      _ = Q (x,t.val) := by rw [← hU]
  have hDgrad : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((Dclass t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => GQ (x,t.val)) := by
    filter_upwards [hUrep,hVrep] with t htU htV
    filter_upwards [Lp.coeFn_sub (C t).val.snd (zV t).val.snd,htU.2,htV.2]
      with x hsub hU hV
    calc
      (Dclass t).val.snd x = (C t).val.snd x-(zV t).val.snd x := by
        rw [hDsnd t]
        exact hsub
      _ = (zU t).gradientLp x-GV (x,t.val) := by rw [hCgrad t,hV]
      _ = GQ (x,t.val) := by rw [← hU]
  refine ⟨z,?_⟩
  filter_upwards [hclass,hDval,hDgrad] with t ht hdt hdtg
  have hvalueClass := congrArg (fun w : PParabolic.Sobolev p ho => w.val.fst) ht
  have hgradClass := congrArg (fun w : PParabolic.Sobolev p ho => w.val.snd) ht
  change (z t).scalarLp = _ at hvalueClass
  change (z t).gradientLp = _ at hgradClass
  have hvalue := Lp.ext_iff.mp hvalueClass
  have hgrad := Lp.ext_iff.mp hgradClass
  have hpos := PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae (Dclass t)
  have hposgrad := PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_gradient_ae (Dclass t)
  constructor
  · filter_upwards [hvalue,hpos,hdt] with x hz hp hd
    change (z t).scalarLp x = max (Q (x,t.val)) 0
    rw [hz,hp,hd]
  · filter_upwards [hgrad,hposgrad,hdt,hdtg] with x hg hpg hd hdg
    change (z t).gradientLp x =
      (if 0 < Q (x,t.val) then GQ (x,t.val) else 0)
    rw [hg,hpg]
    simp [PParabolic.FunctionSpaces.SobolevTruncation.levelGradient, Set.indicator, hd, hdg]

end Wiener.LocalEnergy.Weak.Testing
end
