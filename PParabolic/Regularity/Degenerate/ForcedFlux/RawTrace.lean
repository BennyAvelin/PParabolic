/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.Replacement.FullDifference
public import PParabolic.Equation.Weak.Basic.MeasureAdapters
public import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
public import PParabolic.Equation.Evolution.MonotonicityPairings
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.Necessity
open Evolution

/-- Genuine common lateral data identify the raw difference and its ORIGINAL
physical gradient with a single actual W10p witness at almost every time. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.raw_difference_zero_trace {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {b T : ℝ}
    {u v : PParabolic.FunctionSpaces.Evolution.HPath D b T} {zu zv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {du dv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hu : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u zu du)
    (hv : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp v zv dv)
    (hl : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp v u)
    (A V : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hA : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => A (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((zu t).val.fst : PParabolic.Space n → ℝ) ∧
      (fun x => Gu (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((zu t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n))
    (hV : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((zv t).val.fst : PParabolic.Space n → ℝ) ∧
      (fun x => Gv (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((zv t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) :
    ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => A (x,t)-V (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] w.toW1pFunction.toFun ∧
      (fun x i => (Gu (x,t)-Gv (x,t)) i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] w.toW1pFunction.grad := by
  obtain ⟨w,_,hw⟩ := hl.symm hp
  have he := hu.ae_sobolev_difference hp hv hw
  apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
  filter_upwards [he,hA,hV] with t ht hAt hVt
  obtain ⟨q,hqv,hqg⟩ := (w t).toClass.property
  have hval : (w t).scalarLp = (zu t).val.fst-(zv t).val.fst := congrArg (fun z : PParabolic.Sobolev p ho => z.val.fst) ht
  have hgrad : (w t).gradientLp = (zu t).val.snd-(zv t).val.snd := congrArg (fun z : PParabolic.Sobolev p ho => z.val.snd) ht
  refine ⟨q,?_,?_⟩
  · change ((w t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] q.toW1pFunction.toFun at hqv
    rw [hval] at hqv
    filter_upwards [hAt.1,hVt.1,hqv,Lp.coeFn_sub (zu t).val.fst (zv t).val.fst] with x ha hvx hq hx
    exact (congrArg₂ (fun a b : ℝ => a-b) ha hvx).trans (hx.symm.trans hq)
  · change ((w t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => PParabolic.HilbertVec.ofVec (q.toW1pFunction.grad x)) at hqg
    rw [hgrad] at hqg
    filter_upwards [hAt.2,hVt.2,hqg,Lp.coeFn_sub (zu t).val.snd (zv t).val.snd] with x ha hvx hq hx
    have hh := (congrArg₂ (fun a b : PParabolic.HilbertVec n => a-b) ha hvx).trans (hx.symm.trans hq)
    funext i
    exact congrArg (fun z : PParabolic.HilbertVec n => z i) hh
end Wiener.Necessity
