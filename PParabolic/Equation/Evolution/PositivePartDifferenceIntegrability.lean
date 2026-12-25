/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.BochnerFoundations.SobolevApplications
public import PParabolic.FunctionSpaces.Sobolev.Replacement.Order.FullTruncation
public import PParabolic.Equation.Operator.Euler.FluxPairing
import PParabolic.FunctionSpaces.Sobolev.Replacement.FullDifference
public import PParabolic.Equation.Operator.Reaction.ReactionPrimitive
public import PParabolic.Equation.Evolution.CellReaction
import PParabolic.Equation.Evolution.MonotonicityPairings
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace Wiener.Evolution

theorem _root_.PParabolic.Equation.Internal.Evolution.positive_part_difference_pairings_integrable
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (b T : ℝ) (_hbt : b < T)
    (u v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (wp : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hwp : MemLp wp p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hvalue : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (wp t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max ((u t).val.fst x - (v t).val.fst x) 0))
    (ut vt F : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb))
    (hut : MemLp ut p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hvt : MemLp vt p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hF : MemLp F p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃ (U V : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
      (Gu Gv Gwp : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n),
      StronglyMeasurable U ∧ StronglyMeasurable V ∧
      StronglyMeasurable Gu ∧ StronglyMeasurable Gv ∧ StronglyMeasurable Gwp ∧
      MemLp U p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧ MemLp V p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
      MemLp Gu p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧ MemLp Gv p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
      MemLp Gwp p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((u t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t)) ∧
        ((v t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => V (x,t)) ∧
        ((u t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => Gu (x,t)) ∧
        ((v t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => Gv (x,t)) ∧
        ((wp t).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => Gwp (x,t)) ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => max (U (x,t)-V (x,t)) 0)
          (fun x i => Gwp (x,t) i)) ∧
      (Gwp =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T]
        fun y => if 0 < U y - V y then Gu y - Gv y else 0) ∧
      MemLp (fun y => PParabolic.Equation.pFlux p (Gu y)) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
      MemLp (fun y => PParabolic.Equation.pFlux p (Gv y)) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
      Integrable (fun y => inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y)) (Gwp y))
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
      Integrable (fun t => (ut t-vt t) (wp t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      Integrable (fun t => F t (wp t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  classical
  open BochnerFoundations Replacement.Order in
  obtain ⟨U, Gu, hU, hGu, husec, humom⟩ :=
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_fullSobolev_joint_representatives p ho b T u hu.aestronglyMeasurable
  obtain ⟨V, Gv, hV, hGv, hvsec, hvmom⟩ :=
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_fullSobolev_joint_representatives p ho b T v hv.aestronglyMeasurable
  let ws := fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (wp t)
  have hws : MemLp ws p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap.comp_memLp' hwp
  obtain ⟨W, Gw, _hW, hGw, hwsec, hwmom⟩ :=
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_fullSobolev_joint_representatives p ho b T ws hws.aestronglyMeasurable
  obtain ⟨hUm, hGum, _, _⟩ := (humom p.q p.q_lt_top.ne hu).2.2 rfl
  obtain ⟨hVm, hGvm, _, _⟩ := (hvmom p.q p.q_lt_top.ne hv).2.2 rfl
  obtain ⟨_, hGwm, _, _⟩ := (hwmom p.q p.q_lt_top.ne hws).2.2 rfl
  have hslices : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((u t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t)) ∧
      ((v t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => V (x,t)) ∧
      ((u t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => Gu (x,t)) ∧
      ((v t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => Gv (x,t)) ∧
      ((wp t).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => Gw (x,t)) ∧
      PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => max (U (x,t)-V (x,t)) 0)
        (fun x i => Gw (x,t) i) ∧
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        Gw (x,t) = if 0 < U (x,t)-V (x,t) then Gu (x,t)-Gv (x,t) else 0) := by
    filter_upwards [husec, hvsec, hwsec, hvalue] with t huS hvS hwS hval
    have heq : ws t = PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (u t-v t) := by
      apply PParabolic.Sobolev.value_injective p ho
      apply Lp.ext
      filter_upwards [hval, PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae (u t-v t),
        Lp.coeFn_sub (u t).val.fst (v t).val.fst] with x hx hpS hsub
      rw [hpS]
      change (wp t).scalarLp x = max (((u t).val.fst-(v t).val.fst) x) 0
      rw [hsub]
      exact hx
    have hweak : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => max (U (x,t)-V (x,t)) 0)
        (fun x i => Gw (x,t) i) := by
      apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hwS.2.2) _ (fun _ => EventuallyEq.rfl))
      filter_upwards [hwS.1, hval, huS.1, hvS.1] with x hwx hx hux hvx
      exact hwx.symm.trans (hx.trans (by rw [hux,hvx]))
    refine ⟨huS.1, hvS.1, huS.2.1, hvS.2.1, hwS.2.1, hweak, ?_⟩
    filter_upwards [hwS.2.1, PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_gradient_ae (u t-v t),
      Lp.coeFn_sub (u t).val.fst (v t).val.fst,
      Lp.coeFn_sub (u t).val.snd (v t).val.snd,
      huS.1,hvS.1,huS.2.1,hvS.2.1] with x hwx hpx hsx hgx hux hvx hgu hgv
    rw [heq] at hwx
    rw [← hwx,hpx]
    change (if 0 < ((u t).val.fst-(v t).val.fst) x then ((u t).val.snd-(v t).val.snd) x else 0) = _
    simp only [hsx,hgx,Pi.sub_apply,hux,hvx,hgu,hgv]
  have hmask : Gw =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T]
      fun y => if 0 < U y-V y then Gu y-Gv y else 0 := by
    have hm : StronglyMeasurable (fun y => if 0 < U y-V y then Gu y-Gv y else 0) :=
      (hGu.sub hGv).piecewise (measurableSet_lt measurable_const (hU.sub hV).measurable) stronglyMeasurable_const
    have hmeas := measurableSet_eq_fun hGw.measurable hm.measurable
    apply (Measure.ae_prod_iff_ae_ae hmeas).2
    apply (Measure.ae_ae_comm hmeas).2
    exact hslices.mono fun _ h => h.2.2.2.2.2.2
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have ht := memLp_one_iff_integrable.1
    ((ContinuousLinearMap.apply ℝ ℝ).flip.memLp_of_bilin 1 (hut.sub hvt) hwp)
  have hf := memLp_one_iff_integrable.1
    ((ContinuousLinearMap.apply ℝ ℝ).flip.memLp_of_bilin 1 hF hwp)
  refine ⟨U,V,Gu,Gv,Gw,hU,hV,hGu,hGv,hGw,hUm,hVm,hGum,hGvm,hGwm,
    hslices.mono (fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩),
    hmask,?_,?_,?_,ht,hf⟩
  · exact PParabolic.Equation.Internal.memLp_pFlux p hGum
  · exact PParabolic.Equation.Internal.memLp_pFlux p hGvm
  · have hi := (PParabolic.Equation.Internal.integrable_pFlux_inner p hGum hGwm).sub (PParabolic.Equation.Internal.integrable_pFlux_inner p hGvm hGwm)
    exact hi.congr (ae_of_all _ fun y => (inner_sub_left _ _ _).symm)

end Wiener.Evolution
end
