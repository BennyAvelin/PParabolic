/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.LowerComparison
public import PParabolic.FunctionSpaces.API.DirichletValueMaps
public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.NegativePartTests
public import PParabolic.FunctionSpaces.TimeDependent.EvolutionSpaces

/-! Proof of theorem `PParabolic.exists_negative_part_test`. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PParabolic.Internal.TierA
open PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution

/-- In dimension at least two and for p > 2, on a slab over a bounded open base, the negative part
of the sum of the two L^p energy paths has a zero-lateral energy realization. It vanishes
initially by the initial order hypothesis. -/
theorem exists_negative_part_test
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {b T : ℝ} (hbt : b < T)
    (U Z : HPath D b T)
    (u : Time b T → PParabolic.Sobolev p ho)
    (z : Time b T → DirichletSpace hn p ho hb)
    (hu : MemLp u p.q (timeMeasure b T))
    (hz : MemLp z p.q (timeMeasure b T))
    (huU : ∀ᵐ t ∂timeMeasure b T,
      (u t).val.fst =ᵐ[spatialMeasure D] (U.interior t : PParabolic.Space n → ℝ))
    (hzZ : ∀ᵐ t ∂timeMeasure b T,
      DirichletSpace.toValueLp (PParabolic.old_energy_exponent_bridge hn hp2) (z t) = Z.interior t)
    (hU0 : ∀ᵐ t ∂timeMeasure b T, ∀ᵐ x ∂spatialMeasure D, 0 ≤ U.interior t x)
    (hZ0 : Z (initialTime hbt) = 0) :
    ∃ W : HPath D b T,
      (∀ t : ClosedTime b T, W t = Lp.posPart (-(U + Z) t)) ∧
      W (initialTime hbt) = 0 ∧
      ∃ w : Time b T → DirichletSpace hn p ho hb,
        MemLp w p.q (timeMeasure b T) ∧
        (∀ᵐ t ∂timeMeasure b T,
          DirichletSpace.toValueLp (PParabolic.old_energy_exponent_bridge hn hp2) (w t) = W.interior t) ∧
        (∀ᵐ t ∂timeMeasure b T,
          ((w t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[spatialMeasure D]
            (fun x => if (U + Z).interior t x < 0 then
              -((u t).val.snd x + (z t).gradientLp x) else 0)) ∧
        ((∫ t, ‖w t‖ ^ p.val ∂timeMeasure b T) ≤
          ∫ t, ∫ x, ‖(u t).val.snd x + (z t).gradientLp x‖ ^ p.val
            ∂spatialMeasure D ∂timeMeasure b T) ∧
        (eLpNorm w p.q (timeMeasure b T)).toReal ^ p.val ≤
          ∫ t, ∫ x, ‖(u t).val.snd x + (z t).gradientLp x‖ ^ p.val
            ∂spatialMeasure D ∂timeMeasure b T := by
  let full : Time b T → PParabolic.Sobolev p ho := fun t =>
    u t + DirichletSpace.toSobolevContinuousLinearMap (z t)
  let w : Time b T → DirichletSpace hn p ho hb := fun t =>
    PParabolic.Existence.Internal.Replacement.Order.lowerTest (u t) (z t)
  have hu_nonneg : ∀ᵐ t ∂timeMeasure b T,
      ∀ᵐ x ∂spatialMeasure D, 0 ≤ (u t).val.fst x := by
    filter_upwards [huU, hU0] with t hUt hU0t
    filter_upwards [hUt, hU0t] with x hUx hU0x
    rw [hUx]
    exact hU0x
  obtain ⟨_hfullMem, hwMem, hclass⟩ :=
    PParabolic.Existence.Internal.Replacement.Order.exists_negative_part_test_memLp
      hn p hp2 ho hb hbt U Z u z hu hz huU hzZ hu_nonneg
  obtain ⟨hgradient, henergy, hnorm⟩ :=
    PParabolic.Existence.Internal.Replacement.Order.gradient_negative_part_test_ae_and_bound
      hn p hp2 ho hb hbt U Z u z hu hz huU hzZ hU0
  obtain ⟨W, hW, hW0⟩ :=
    PParabolic.FunctionSpaces.Evolution.HPath.exists_negPart_initial_eq_zero hbt U Z hU0 hZ0
  have hsumValue : ∀ᵐ t ∂timeMeasure b T,
      (full t).val.fst =ᵐ[spatialMeasure D]
        (U + Z).interior t := by
    filter_upwards [huU, hzZ] with t hUt hZt
    have hZclass :
        ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
          (u := z t) (PParabolic.old_energy_exponent_bridge hn hp2)) :
          PParabolic.Space n → ℝ) =ᵐ[spatialMeasure D]
          (Z.interior t : PParabolic.Space n → ℝ) :=
      Filter.EventuallyEq.of_eq
        (congrArg (fun v : ValueLp D => (v : PParabolic.Space n → ℝ)) hZt)
    have hZscalar : (z t).scalarLp =ᵐ[spatialMeasure D]
        (Z.interior t : PParabolic.Space n → ℝ) :=
      ((z t).toValueLp_ae (PParabolic.old_energy_exponent_bridge hn hp2)).symm.trans hZclass
    have hcoord : (full t).val.fst = (u t).val.fst + (z t).scalarLp := by
      rfl
    rw [hcoord]
    filter_upwards [Lp.coeFn_add (u t).val.fst (z t).scalarLp,
      hUt, hZscalar,
      Lp.coeFn_add (U.interior t) (Z.interior t)] with x hadd hUx hZx hpath
    calc
      ((u t).val.fst + (z t).scalarLp) x =
          (u t).val.fst x + (z t).scalarLp x := hadd
      _ = U.interior t x + Z.interior t x := by rw [hUx, hZx]
      _ = (U.interior t + Z.interior t) x := hpath.symm
  have hclassValue : ∀ᵐ t ∂timeMeasure b T,
      (w t).scalarLp =ᵐ[spatialMeasure D]
        (fun x => max ((-(U + Z).interior t) x) 0) := by
    filter_upwards [hclass, hsumValue] with t ht hsum
    have hs : (w t).scalarLp =
        (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
          (-full t)).val.fst := by
      have hcoord := congrArg (fun q : PParabolic.Sobolev p ho => q.val.fst) ht
      simpa only [w, DirichletSpace.toSobolevContinuousLinearMap_fst] using hcoord
    filter_upwards [
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae
        (-full t),
      Lp.coeFn_neg (full t).val.fst,
      hsum,
      Lp.coeFn_neg ((U + Z).interior t)] with x hpositive hnegative hsumx hpathNeg
    have hfstNeg : (-full t).val.fst = -(full t).val.fst := by
      rfl
    have hnegPoint : (-full t).val.fst x = -((full t).val.fst x) :=
      (congrArg (fun f => f x) hfstNeg).trans hnegative
    calc
      (w t).scalarLp x =
          (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
            (-full t)).val.fst x := congrArg (fun f => f x) hs
      _ = max ((-full t).val.fst x) 0 := hpositive
      _ = max (-((full t).val.fst x)) 0 := by rw [hnegPoint]
      _ = max ((-(U + Z).interior t) x) 0 := by
        rw [hsumx]
        exact congrArg (fun r : ℝ => max r 0) hpathNeg.symm
  have hvaluePos : ∀ᵐ t ∂timeMeasure b T,
      DirichletSpace.toValueLp (PParabolic.old_energy_exponent_bridge hn hp2) (w t) =
        Lp.posPart (-(U + Z).interior t) := by
    filter_upwards [hclassValue] with t hscalar
    apply Lp.ext
    filter_upwards [
      (w t).toValueLp_ae (PParabolic.old_energy_exponent_bridge hn hp2),
      hscalar,
      Lp.coeFn_posPart (-(U + Z).interior t)] with x hJ hscalarx hpos
    change Lp.posPart (-(U + Z).interior t) x =
      max ((-(U + Z).interior t) x) 0 at hpos
    calc
      DirichletSpace.toValueLp
          (PParabolic.old_energy_exponent_bridge hn hp2) (w t) x =
          (w t).scalarLp x := hJ
      _ = max ((-(U + Z).interior t) x) 0 := hscalarx
      _ = Lp.posPart (-(U + Z).interior t) x := hpos.symm
  have hWInterior : ∀ t : Time b T,
      W.interior t = Lp.posPart (-(U + Z).interior t) := by
    intro t
    simpa only [HPath.interior] using hW (Time.toClosed t)
  have hvalue : ∀ᵐ t ∂timeMeasure b T,
      DirichletSpace.toValueLp (PParabolic.old_energy_exponent_bridge hn hp2) (w t) =
        W.interior t := by
    filter_upwards [hvaluePos] with t ht
    exact ht.trans (hWInterior t).symm
  refine ⟨W, hW, hW0, w, ?_, hvalue, ?_, ?_, ?_⟩
  · simpa only [w] using hwMem
  · simpa only [w] using hgradient
  · simpa only [w] using henergy
  · simpa only [w] using hnorm

end PParabolic.Internal.TierA

end
