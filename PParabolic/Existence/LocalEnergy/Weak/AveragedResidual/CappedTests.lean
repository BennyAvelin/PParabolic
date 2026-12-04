/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.AveragedResidual.BackwardAverage
public import PParabolic.Existence.LocalEnergy.Weak.AveragedResidual.MajorantSpatialTests
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceTruncation
public import PParabolic.Equation.Weak.TruncatedEnergy
import Mathlib.Tactic
namespace Wiener
end Wiener


/-! The literal bounded zero-trace test used in the weak temporal energy inequality.
The upper endpoint is included in the gradient mask; this is an exact
representative formula before discarding null level-set gradients. -/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener

theorem _root_.PParabolic.Existence.Internal.exists_w10p_cappedPositivePart {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (p : PParabolic.Exponent) (u : PParabolic.FunctionSpaces.W10pFunction D p.q)
    {k : ℝ} (hk : 0 ≤ k) :
    ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
      w.toFun = (fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (u.toFun x)) ∧
      w.grad = (fun x i => if 0 < u.toFun x ∧ u.toFun x ≤ k then u.grad x i else 0) := by
  obtain ⟨P,hPv,hPg⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_positivePart p u (c := 0) le_rfl
  obtain ⟨K,hKv,hKg⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_positivePart p u hk
  obtain ⟨w,hwv,hwg⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_sub hD p P K
  refine ⟨w,?_,?_⟩
  · rw [hwv,hPv,hKv]
    funext x
    change max (u.toFun x-0) 0-max (u.toFun x-k) 0 = min k (max (u.toFun x) 0)
    by_cases h0 : u.toFun x ≤ 0
    · rw [sub_zero,max_eq_right h0,max_eq_right (by linarith),sub_zero,min_eq_right hk]
    · have h0' : 0 < u.toFun x := lt_of_not_ge h0
      rw [sub_zero,max_eq_left h0'.le]
      by_cases hku : k ≤ u.toFun x
      · rw [max_eq_left (sub_nonneg.mpr hku),min_eq_left hku]
        ring
      · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hku)),sub_zero,
          min_eq_right (le_of_not_ge hku)]
  · rw [hwg,hPg,hKg]
    funext x i
    by_cases h0 : 0 < u.toFun x
    · by_cases hkx : k < u.toFun x
      · simp only [h0,hkx,not_le_of_gt hkx,if_true,if_false,and_false,sub_self]
      · simp only [h0,hkx,le_of_not_gt hkx,if_true,if_false,and_self,sub_zero]
    · have hkx : ¬ k < u.toFun x := by linarith only [hk,le_of_not_gt h0]
      simp only [h0,hkx,if_false,false_and,sub_self]

/-- Multiplying the capped source test by a nonnegative time coefficient
retains one literal zero-trace witness and the exact cap. -/
theorem _root_.PParabolic.Existence.Internal.exists_w10p_timeCoefficient_cap {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D}
    (w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (k η : ℝ) (hk : 0 ≤ k)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    ∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
      ((fun x => η*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (w.scalarLp x))
        =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] u.toFun) ∧
      ((fun x => η • (if 0 < w.scalarLp x ∧ w.scalarLp x ≤ k then
          w.gradientLp x else 0)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.HilbertVec.ofVec (u.grad x)) ∧
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ η*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (w.scalarLp x) ∧
          η*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (w.scalarLp x) ≤ k) := by
  obtain ⟨v,hvv,hvg⟩ := w.toClass.property
  obtain ⟨c,hcv,hcg⟩ := PParabolic.Existence.Internal.exists_w10p_cappedPositivePart ho p v hk
  obtain ⟨u,huv,hug⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_smul p η c
  refine ⟨u,?_,?_,?_⟩
  · rw [huv,hcv]
    filter_upwards [hvv] with x hx
    change η*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (w.scalarLp x) =
      η*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (v.toFun x)
    change w.scalarLp x = v.toFun x at hx
    rw [hx]
  · rw [hug,hcg]
    filter_upwards [hvv,hvg] with x hx hy
    change w.scalarLp x = v.toFun x at hx
    change w.gradientLp x = PParabolic.HilbertVec.ofVec (v.grad x) at hy
    rw [hx,hy]
    apply PiLp.ext
    intro i
    split_ifs <;> rfl
  · filter_upwards [] with x
    have hc0 : 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (w.scalarLp x) :=
      le_min hk (le_max_right _ _)
    have hck : PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (w.scalarLp x) ≤ k := min_le_left _ _
    exact ⟨mul_nonneg hη0 hc0,
      (mul_le_mul_of_nonneg_right hη1 hc0).trans (by simpa only [one_mul] using hck)⟩

end Wiener

namespace Wiener.Evolution.Penalty
open LocalEnergy.Weak.Testing Wiener.Replacement.Order

/-- The actual backward positive difference has zero trace, with the full
averaged Sobolev difference retained inside the literal positive-part map. -/
private theorem backward_positiveDifference_class
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D}
    (a : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (v : ℝ → PParabolic.Sobolev p ho)
    (ha : MemLp a p.q volume) (hv : MemLp v p.q volume)
    (hv0 : ∀ᵐ r ∂volume, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (v r).val.fst x)
    {h : ℝ} (hh : 0 < h) (t : ℝ) :
    PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap
      (PParabolic.Existence.Internal.Replacement.Order.lowerTest (hn := hn) (p := p) (ho := ho) (hb := hb)
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h v t) (-PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h a t)) =
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
        (fun r => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (a r)-v r) t) := by
  have hvbar := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.sobolev_backwardTimeAverage_nonneg hv hv0 hh t
  rw [PParabolic.Existence.Internal.Replacement.Order.lowerTest_toSobolev,neg_neg,PParabolic.Existence.Internal.Replacement.Order.positivePartClass_eq_of_nonneg _ hvbar,
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.map_backwardTimeAverage p ha PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap h t]
  congr 1
  exact (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_sub p
    (f := fun r => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (a r))
    (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap.comp_memLp' ha) hv h t).symm

/-- The averaged bottom test is controlled solely by the original H-value
profile. The majorant is only an original full-Sobolev Bochner profile. -/
private theorem backward_positiveDifference_bottom_bound
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D}
    (hp : 2*(n : ℝ)/((n : ℝ)+2) < p.val)
    (a : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (v : ℝ → PParabolic.Sobolev p ho)
    (ha : MemLp a p.q volume) (hv : MemLp v p.q volume)
    (hv0 : ∀ᵐ r ∂volume, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (v r).val.fst x)
    {c ε h t : ℝ} (hh : 0 < h) (ht : t < c)
    (hsmall : ∀ᵐ r ∂volume, r < c → ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (a r)) hp)‖ ≤ ε) :
    ‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (PParabolic.Existence.Internal.Replacement.Order.lowerTest (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h v t) (-PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h a t))) hp)‖ ≤ ε := by
  have hvbar := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.sobolev_backwardTimeAverage_nonneg hv hv0 hh t
  have hW := (PParabolic.Existence.Internal.Evolution.Penalty.weakMajorant_positivePart_test hp
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h a t) (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h v t) hvbar).2.2.2.2.1
  have hA := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.norm_backwardTimeAverage_le_on_bottom p
    (f := fun r => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (a r)) hp))
    ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp).comp_memLp' ha) hh ht hsmall
  have he := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.map_backwardTimeAverage p ha (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp) h t
  change (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h a t)) hp) =
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun r => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (a r)) hp)) t at he
  rw [← he] at hA
  exact hW.trans hA

end Wiener.Evolution.Penalty
