/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Existence.LocalEnergy.Weak.Trace.Range
public import PParabolic.Equation.Evolution.SpaceTimeDualOperators
public import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
public import PParabolic.Existence.Reaction.HorizonRestriction
public import PParabolic.FunctionSpaces.Sobolev.CompactSobolevZeroTrace
public import PParabolic.Analysis.SmoothCompactCutoff

public import PParabolic.Elliptic.LocalEnergy.Degenerate.BoundaryControl
public import PParabolic.Equation.Replacement.Order.BoundaryNorm
public import PParabolic.Equation.Evolution.PositivePartEnergyComparison
public import PParabolic.Capacity.Infrastructure.Necessity.SourceRestrictionAdapter
public import PParabolic.Regularity.Singular.Comparison.RestrictedEnergy
public import PParabolic.Existence.Reaction.ReactionEvolutionExistenceUniqueness

/-!
Source restriction, comparison, and continuation for the forced equation.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology

namespace Wiener.Necessity
open Wiener.Evolution Wiener.Replacement Wiener.BoundaryTrace

private theorem ordered_source_forcing_dual_sign
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {u v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {du dv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    {g f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (heV : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp g u du)
    (heU : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f v dv)
    (hgLp : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      MemLp (fun x => g (x,t)) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (hfLp : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      MemLp (fun x => f (x,t)) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (hgf : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      g (x,t) ≤ f (x,t)) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ w.scalarLp x) →
      (du t-dv t) w + PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual
        (PParabolic.Equation.Internal.pFluxLp p (u t).val.snd-PParabolic.Equation.Internal.pFluxLp p (v t).val.snd) w ≤ 0 := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let _ := p.holder_conjugate.symm
  filter_upwards [heV,heU,hgLp,hfLp,hgf] with t hV hU hgM hfM horder
  intro w hw
  have hwp : MemLp (fun x => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp x)) p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (Lp.memLp w.scalarLp).ae_eq (w.toValueLp_ae hp).symm
  have hwpos : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp x) := by
    filter_upwards [hw,w.toValueLp_ae hp] with x hx he
    exact he.symm ▸ hx
  have hload :
      (∫ x, g (x,t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤
      ∫ x, f (x,t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    apply integral_mono_ae (hgM.integrable_mul hwp) (hfM.integrable_mul hwp)
    filter_upwards [horder,hwpos] with x hx hwx
    exact mul_le_mul_of_nonneg_right hx hwx
  have hflux : PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual
      (PParabolic.Equation.Internal.pFluxLp p (u t).val.snd-PParabolic.Equation.Internal.pFluxLp p (v t).val.snd) w =
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((u t).val.snd x)) (w.gradientLp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) -
      ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((v t).val.snd x)) (w.gradientLp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    rw [PParabolic.Equation.Internal.Evolution.flux_difference_apply_gradient]
    simp_rw [inner_sub_left]
    exact integral_sub
      (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (u t).val.snd) (Lp.memLp w.gradientLp))
      (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (v t).val.snd) (Lp.memLp w.gradientLp))
  have hVeq := hV w
  have hUeq := hU w
  change du t w-dv t w+_ ≤ 0
  rw [hflux]
  linarith only [hVeq,hUeq,hload]

/-- Comparison of a zero-data source-restriction solution with the original
forced solution. The test profile, weak difference, forcing sign, and initial
order are constructed from these two solutions. -/
private theorem restricted_source_solution_le_original
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) {b T : ℝ} (hbt : b < T)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (f g : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hfLp : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      MemLp (fun x => f (x,t)) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (hgLp : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      MemLp (fun x => g (x,t)) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (hgnonneg : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ g y)
    (hgf : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      g (x,t) ≤ f (x,t))
    {U V : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    {zu : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hu : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp U zu du)
    (heU : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f zu du)
    (hUpos : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ U t x)
    (hv : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0
      (fun x t _ => g (x,t)) V) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ V t x ∧ V t x ≤ U t x := by
  rcases hv with ⟨hVinitial,zv',dv',hV⟩
  have hVfull : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp V
      (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zv' t)) dv' :=
    hV.toFullEnergyWitness hp
  have heV : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp g
      (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zv' t)) dv' := by
    filter_upwards [hV.2.2.2.2] with t ht
    intro w
    simpa only [PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using ht w
  have hzeroValueAE : ((0 : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun _ => 0 := Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)
  have hVinitialAE : (V (PParabolic.FunctionSpaces.Evolution.initialTime hbt) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun _ => 0 := by
    have hfun := congrArg (fun q : PParabolic.FunctionSpaces.ValueLp D => (q : PParabolic.Space n → ℝ)) hVinitial
    exact (EventuallyEq.of_eq hfun).trans hzeroValueAE
  have hzeroPathAE : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      ((0 : PParabolic.FunctionSpaces.Evolution.HPath D b T) t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => 0 := by
    intro t
    have hclass : (0 : PParabolic.FunctionSpaces.Evolution.HPath D b T) t = (0 : PParabolic.FunctionSpaces.ValueLp D) := by simp
    have hfun := congrArg (fun q : PParabolic.FunctionSpaces.ValueLp D => (q : PParabolic.Space n → ℝ)) hclass
    exact (EventuallyEq.of_eq hfun).trans hzeroValueAE
  have hzeroLower : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, (0 : PParabolic.FunctionSpaces.ValueLp D) x ≤ V t x := by
    have hzero : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp (0 : PParabolic.FunctionSpaces.Evolution.HPath D b T)
        (fun _ => (0 : PParabolic.Sobolev p ho)) (fun _ => 0) := by
      refine ⟨memLp_const 0,memLp_const 0,?_,?_⟩
      · exact Eventually.of_forall fun _ => by
          simp [WithLp.zero_fst, PParabolic.FunctionSpaces.Evolution.HPath.interior, ContinuousMap.zero_apply,
            ZeroMemClass.coe_zero]
      · intro z φ hφ hc hs
        simp only [PParabolic.FunctionSpaces.Evolution.HPath.interior, ContinuousMap.zero_apply, inner_zero_left,
          zero_mul, integral_zero, zero_apply, neg_zero]
    have hezero : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp
        (fun _ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => 0)
        (fun _ : PParabolic.FunctionSpaces.Evolution.Time b T => (0 : PParabolic.Sobolev p ho))
        (fun _ : PParabolic.FunctionSpaces.Evolution.Time b T => 0) := by
      have hzeroGrad (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
          (((0 : PParabolic.Sobolev p ho).val.snd : Lp (PParabolic.HilbertVec n) p.q
            (PParabolic.FunctionSpaces.spatialMeasure D)) : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            fun _ => 0 := by
        exact Lp.coeFn_zero (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)
      exact Eventually.of_forall fun t w => by
        have hflux : (∫ x, inner ℝ
            (PParabolic.Equation.pFlux p (((0 : PParabolic.Sobolev p ho).val.snd) x))
            (w.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) = 0 := by
          apply integral_eq_zero_of_ae
          filter_upwards [hzeroGrad t] with x hx
          rw [hx]
          simp only [Pi.zero_apply,PParabolic.Equation.Internal.pFlux_zero,inner_zero_left]
        rw [zero_apply,hflux]
        simp
    have hlateral : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp (0 : PParabolic.FunctionSpaces.Evolution.HPath D b T) V := by
      refine ⟨fun t => (0 : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)-zv' t,
        (memLp_const (0 : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)).sub hV.1,?_⟩
      filter_upwards [hV.2.2.1] with t ht
      rw [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_sub, PParabolic.FunctionSpaces.DirichletSpace.toValueLp_zero, ht]
      simp only [PParabolic.FunctionSpaces.Evolution.HPath.interior, ContinuousMap.zero_apply]
    have hsrcNonneg : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ g y := hgnonneg
    have hiV : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        (0 : PParabolic.FunctionSpaces.ValueLp D) x ≤ V (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x := by
      filter_upwards [hzeroValueAE,hVinitialAE] with x hz hvx
      rw [hz,hvx]
    have hord := PParabolic.Existence.Internal.Replacement.full_energy_homogeneous_le_forced_of_initial_le hp hbt
      hzero hVfull hezero heV hsrcNonneg hlateral hiV
    intro t
    filter_upwards [hord t,hzeroPathAE t,hzeroValueAE] with x hx hz hvalue
    have hx' : 0 ≤ V t x := by simpa only [hz] using hx
    rw [hvalue]
    exact hx'
  have hUprofile : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (zu t).val.fst x := by
    filter_upwards [hu.2.2.1] with t hrep
    filter_upwards [hUpos (PParabolic.FunctionSpaces.Evolution.Time.toClosed t),hrep] with x hx he
    exact he.symm ▸ hx
  have hVprofile : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zv' t)).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior V t : PParabolic.Space n → ℝ) := by
    filter_upwards [hV.2.2.1] with t ht
    have hclass := congrArg (fun q : PParabolic.FunctionSpaces.ValueLp D => (q : PParabolic.Space n → ℝ)) ht
    have hvalue := (PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (zv' t)).symm.trans
      (EventuallyEq.of_eq hclass)
    simpa only [PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_fst] using hvalue
  have htrace : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ ξ ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D,
        PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl
          (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zv' t)) ξ ≤
        PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (zu t) ξ := by
    filter_upwards [hUprofile] with t hprofile
    have htrU := PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_nonneg hn p ho hb hl (zu t) hprofile
    have htrV : PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl
        (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zv' t)) = 0 := by
      have hmem : PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zv' t) ∈
          PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p ho := by
        change (zv' t).toClass.val ∈ PParabolic.FunctionSpaces.zeroTraceGraph p ho
        exact (zv' t).toClass.property
      have hker : PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zv' t) ∈
          (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl).ker := by
        rw [PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_ker]
        exact hmem
      exact LinearMap.mem_ker.mp hker
    have htrVae : (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl
        (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zv' t)) : PParabolic.HilbertVec n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D] fun _ => 0 := by
      have hfun := congrArg (fun q : Lp ℝ p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D) =>
        (q : PParabolic.HilbertVec n → ℝ)) htrV
      exact (EventuallyEq.of_eq hfun).trans
        (Lp.coeFn_zero ℝ p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D))
    filter_upwards [htrU,htrVae] with ξ hξ hzero
    rw [hzero]
    exact hξ
  have htrace0 : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ ξ ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D,
        PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl
          (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zv' t)) ξ ≤
        PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (zu t) ξ + 0 := by
    simpa only [add_zero] using htrace
  obtain ⟨w,hw,hwchar,_⟩ := PParabolic.Equation.Internal.Replacement.exists_ordered_trace_positivePart_profile
    hn p D ho hb hl b T 0
    (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zv' t)) zu
    (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap.comp_memLp' hV.1) hu.1 htrace0
  have hvalue : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (w t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => max (((PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zv' t)).val.fst x) -
          (zu t).val.fst x) 0 := by
    filter_upwards [hwchar] with t ht
    filter_upwards [ht] with x hx
    simpa only [sub_zero] using hx.1
  have hsign := ordered_source_forcing_dual_sign hp heV heU hgLp hfLp hgf
  have hineq := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.compactSmoothDifferenceInequality_of_dual_sign
    (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zv' t)) zu dv' du
    (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap.comp_memLp' hV.1) hu.1
    hV.2.1 hu.2.1 hsign
  let J : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb := {
    toValue := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp
    value_ae := fun z => z.toValueLp_ae hp }
  have hweakU : PParabolic.FunctionSpaces.Internal.Evolution.HasSourceTimeDerivative J U du := by
    intro z φ hφ hc hs
    simpa only [J, PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap_apply] using
      hu.2.2.2 z φ hφ hc hs
  have hweakV : PParabolic.FunctionSpaces.Internal.Evolution.HasSourceTimeDerivative J V dv' := by
    intro z φ hφ hc hs
    simpa only [J, PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap_apply] using
      hVfull.2.2.2 z φ hφ hc hs
  have hF : MemLp (fun _ : PParabolic.FunctionSpaces.Evolution.Time b T => (0 : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb))
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := memLp_const 0
  have hFnonpos : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ z.scalarLp x) →
      (0 : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) z ≤ 0 :=
    Eventually.of_forall fun _ _ _ => le_rfl
  have hinit : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      V (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x ≤ U (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x := by
    filter_upwards [hUpos (PParabolic.FunctionSpaces.Evolution.initialTime hbt),hVinitialAE] with x hx hvx
    rw [hvx]
    exact hx
  have hpositive := PParabolic.Equation.Internal.Evolution.external_positive_part_energy hl hbt J V U
    (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zv' t)) zu dv' du
    (fun _ => 0) w
    (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap.comp_memLp' hV.1) hu.1
    hV.2.1 hu.2.1 hF hw
    hVprofile
    hu.2.2.1
    hweakV hweakU
    hvalue hineq
  have hzero : Lp.posPart ((V-U) (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) = 0 := by
    change Lp.posPart (V (PParabolic.FunctionSpaces.Evolution.initialTime hbt)-U (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) = 0
    apply Lp.ext
    filter_upwards [Lp.coeFn_posPart (V (PParabolic.FunctionSpaces.Evolution.initialTime hbt)-U (PParabolic.FunctionSpaces.Evolution.initialTime hbt)),
      Lp.coeFn_sub (V (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) (U (PParabolic.FunctionSpaces.Evolution.initialTime hbt)),
      Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D),hinit] with x hp hsub hz hi
    rw [hp,hsub,Pi.sub_apply,hz]
    exact max_eq_right (sub_nonpos.mpr hi)
  have horder := hpositive.2.2.2 hFnonpos (Or.inl hzero)
  intro t
  filter_upwards [hzeroLower t,hzeroValueAE,horder.1 t |>.2] with
    x hnonneg hvalue hle
  rw [hvalue] at hnonneg
  exact ⟨hnonneg,hle⟩

/-- The comparison for the literal compact-source solution. The load order
follows from the nonnegative original source and the indicator definition;
the original path may have nonzero lateral trace. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.restricted_indicator_solution_le_original
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) {b T : ℝ} (hbt : b < T)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (K : Set (PParabolic.Space n × ℝ)) (F : PParabolic.Space n × ℝ → ℝ)
    (hFpos : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ F (y.1,y.2.val))
    (hFLp : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      MemLp (fun x => F (x,t.val)) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (hgLp : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      MemLp (fun x => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K F (x,t.val))
        p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
    {U V : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    {zu : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hu : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp U zu du)
    (heU : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp
      (fun y => F (y.1,y.2.val)) zu du)
    (hUpos : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ U t x)
    (hv : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0
      (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K F (x,t.val)) V) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ V t x ∧ V t x ≤ U t x := by
  let g : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ :=
    fun y => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K F (y.1,y.2.val)
  have hgnonneg : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ g y := by
    filter_upwards [hFpos] with y hy
    by_cases hmem : (y.1,y.2.val) ∈ K
    · simpa [g,PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity,hmem] using hy
    · simp [g,PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity,hmem]
  have hFposIterated : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ F (x,t.val) := by
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap
        (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (ν := PParabolic.FunctionSpaces.spatialMeasure D)).quasiMeasurePreserving.ae hFpos)
  have hgf : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      g (x,t) ≤ F (x,t.val) := by
    filter_upwards [hFposIterated] with t ht
    filter_upwards [ht] with x hx
    by_cases hmem : (x,t.val) ∈ K
    · simp [g,PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity,hmem]
    · simp [g,PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity,hmem]
      exact hx
  exact Wiener.Necessity.restricted_source_solution_le_original hn p ho hb hl hbt hp
    (fun y => F (y.1,y.2.val)) g hFLp hgLp hgnonneg hgf hu heU hUpos hv

end Wiener.Necessity

namespace Wiener.LocalEnergy.Singular.Comparison
open MeasureTheory Set Filter Wiener.Evolution Wiener.Replacement
open scoped ENNReal Topology

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
  {D U : Set (PParabolic.Space n)} {hoD : IsOpen D} {hbD : Bornology.IsBounded D}
  {hoU : IsOpen U} {hbU : Bornology.IsBounded U} {b T : ℝ}

/-- Restrict an original forced full-energy solution through the actual
zero-extension of every inner Dirichlet test. -/
theorem _root_.PParabolic.Capacity.Internal.LocalEnergy.Singular.Comparison.restrict_forced_witness
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hUD : U ⊆ D)
    {u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p hoD}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hoD hbD}
    {f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (h : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hoD hbD hp u z d)
    (he : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p hoD hbD hp f z d) :
    PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hoU hbU hp (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hUD u)
      (fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hoD hoU hUD (z t))
      (fun t => PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual hUD (d t)) ∧
    PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p hoU hbU hp f
      (fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hoD hoU hUD (z t))
      (fun t => PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual hUD (d t)) := by
  have hfull : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hoU hbU hp
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hUD u)
      (fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hoD hoU hUD (z t))
      (fun t => PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual hUD (d t)) := by
    refine ⟨(PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hoD hoU hUD).comp_memLp' h.1,
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual hUD).comp_memLp' h.2.1, ?_, ?_⟩
    · filter_upwards [h.2.2.1] with t ht
      have hval := PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev_value_ae p hoD hoU hUD (z t)
      have houter := ht.filter_mono (ae_mono (Measure.restrict_mono hUD le_rfl))
      exact hval.trans (houter.trans
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hUD (u.interior t)).symm)
    · intro v φ hφ hc hs
      have heq := h.2.2.2 (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension hUD v) φ hφ hc hs
      calc
        _ = ∫ t, inner ℝ (u.interior t)
            ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension hUD v)) hp)) * deriv φ t.val
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
          apply integral_congr_ae
          exact Eventually.of_forall fun t =>
            congrArg (fun q : ℝ => q * deriv φ t.val)
              (PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictValue_inner_zeroExtension hp hUD (u.interior t) v)
        _ = _ := heq
  refine ⟨hfull, ?_⟩
  filter_upwards [he] with t ht
  intro v
  have hflux := PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.flux_pairing_zeroExtension
    (hoD := hoD) (hbD := hbD) (hoU := hoU) (hbU := hbU) hUD (z t) v
  have hsource :
      (∫ x, f (x,t) *
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension (hoD := hoD) (hbD := hbD) hUD v)) hp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, f (x,t) * ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) x ∂PParabolic.FunctionSpaces.spatialMeasure U := by
    apply PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.integral_eq_inner_of_indicator hoU hUD
    filter_upwards [PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_toValueLp_ae
      (hoD := hoD) (hbD := hbD) hUD hp v] with x hx
    rw [hx]
    by_cases hmem : x ∈ U
    · simp [hmem]
    · simp [hmem]
  have houter := ht (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension (hoD := hoD) (hbD := hbD) hUD v)
  rw [hflux, hsource] at houter
  simpa only [PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual_apply] using houter

end Wiener.LocalEnergy.Singular.Comparison

namespace Wiener.Necessity
open MeasureTheory Filter Wiener.Evolution Wiener.Replacement
open scoped ENNReal Topology

/-- The source-restriction comparison with original data on an outer domain.
The outer forced solution is restricted inside the proof; its lateral trace
need not vanish or agree with the zero-data source solution. -/
private theorem original_data_indicator_comparison_on_inner_domain
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D U : Set (PParabolic.Space n)} (hoD : IsOpen D) (hbD : Bornology.IsBounded D)
    (hoU : IsOpen U) (hbU : Bornology.IsBounded U)
    (hUD : U ⊆ D) (hlU : PParabolic.Analysis.HasLipschitzBoundary U)
    {b T : ℝ} (hbt : b < T)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (K : Set (PParabolic.Space n × ℝ)) (F : PParabolic.Space n × ℝ → ℝ)
    {u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p hoD}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hoD hbD}
    (hu : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hoD hbD hp u z d)
    (heU : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p hoD hbD hp
      (fun y => F (y.1,y.2.val)) z d)
    (hUpos : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u t x)
    (hFpos : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ F (y.1,y.2.val))
    (hFLp : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      MemLp (fun x => F (x,t.val)) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (hgLp : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      MemLp (fun x => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K F (x,t.val))
        p.dual.q (PParabolic.FunctionSpaces.spatialMeasure U))
    {v : PParabolic.FunctionSpaces.Evolution.HPath U b T}
    (hv : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hoU hbU hp hbt 0
      (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K
        F (x,t.val)) v) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U,
      0 ≤ v t x ∧ v t x ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hUD u t x := by
  have hrestricted := PParabolic.Capacity.Internal.LocalEnergy.Singular.Comparison.restrict_forced_witness
    (D := D) (U := U) (hoD := hoD) (hbD := hbD) (hoU := hoU) (hbU := hbU)
    (b := b) (T := T) hp hUD hu heU
  have hFposU : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure U b T, 0 ≤ F (y.1,y.2.val) := by
    have hmeas : PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure U b T ≤ PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
      rw [PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure,PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure]
      exact Measure.prod_mono (Measure.restrict_mono hUD le_rfl) le_rfl
    exact hFpos.filter_mono (ae_mono hmeas)
  have hFLpU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      MemLp (fun x => F (x,t.val)) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure U) := by
    filter_upwards [hFLp] with t ht
    exact ht.mono_measure (Measure.restrict_mono hUD le_rfl)
  have hUposU : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 0 ≤
        PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hUD u t x := by
    intro t
    filter_upwards [ae_mono (Measure.restrict_mono hUD le_rfl) (hUpos t),
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hUD (u t)] with x hx hval
    exact hx.trans_eq hval.symm
  have hrestrictedForce : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p hoU hbU hp
      (fun y => F (y.1,y.2.val))
      (fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hoD hoU hUD (z t))
      (fun t => PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual hUD (d t)) :=
    hrestricted.2
  have hrestrictedFull := hrestricted.1
  exact PParabolic.Capacity.Internal.Necessity.restricted_indicator_solution_le_original hn p hoU hbU hlU hbt hp K F
    hFposU hFLpU hgLp hrestrictedFull hrestrictedForce hUposU hv

end Wiener.Necessity

namespace Wiener.Necessity
open MeasureTheory Set Filter Wiener.Evolution
open scoped ENNReal Topology

/-- Choose a finite propagation ball containing the compact original source
and the compact spatial support of the original path through the last forcing
time. On this ball the compact-indicator forcing has a zero-data reaction-
evolution family, and each horizon member agrees with the corresponding
direct solution. -/
private theorem original_data_large_ball_source_family
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {b c : ℝ} (hbc : b < c) (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (K : Set (PParabolic.Space n × ℝ)) (hKcompact : IsCompact K)
    (hKtime : ∀ y ∈ K, b < y.2 ∧ y.2 < c)
    (S : Set (PParabolic.Space n)) (hScompact : IsCompact S)
    (u : PParabolic.Space n × ℝ → ℝ)
    (huSupport : ∀ t ∈ Icc b c,
      Function.support (fun x : PParabolic.Space n => u (x,t)) ⊆ S)
    (f : PParabolic.Space n × ℝ → ℝ) (hf : Measurable f)
    (M : ℝ) (hM : 0 ≤ M) (hfbound : ∀ y, 0 ≤ f y ∧ f y ≤ M) :
    ∃ R : ℝ, 0 < R ∧
      K ⊆ {y | y.1 ∈ PParabolic.euclideanBall R ∧ b < y.2 ∧ y.2 < c} ∧
      S ⊆ PParabolic.euclideanBall R ∧
      (∀ t ∈ Icc b c, Function.support (fun x : PParabolic.Space n => u (x,t)) ⊆ PParabolic.euclideanBall R) ∧
      ∃ bK : ℝ, b < bK ∧ bK < c ∧ (∀ y ∈ K, bK < y.2 ∧ y.2 < c) ∧
      ∃ vS : ∀ T : ℝ, c < T → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
        (∀ T hT, PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction (PParabolic.euclideanBall R) b T M
          (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) ∧
         PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hp (lt_trans hbc hT) 0
          (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) (vS T hT)) ∧
        (∀ T hT, ∃ z d U G,
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R) hp
            (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) (vS T hT) z d ∧
          PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R) (vS T hT) z U G ∧
          PParabolic.FunctionSpaces.Evolution.HasEnergyIdentity p
            (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) (vS T hT) U G) ∧
        (∀ T1 hT1 T2 hT2 (t : ℝ) (htb : b ≤ t) (ht1 : t ≤ T1) (ht2 : t ≤ T2),
          vS T1 hT1 ⟨t,htb,ht1⟩ = vS T2 hT2 ⟨t,htb,ht2⟩) ∧
        (∃ v : ∀ t : ℝ, b ≤ t → PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R),
          (∀ T hT, (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => v t.val t.property.1) = vS T hT) ∧
          (∀ t hbt, t < bK → v t hbt = 0)) ∧
        (∀ T hT, ∃ vE5 : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R) hp (lt_trans hbc hT) 0
            (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) vE5 ∧
          vS T hT = vE5) := by
  classical
  let Kx : Set (PParabolic.Space n) := Prod.fst '' K
  let C : Set (PParabolic.Space n) := S ∪ Kx
  have hKxcompact : IsCompact Kx := hKcompact.image continuous_fst
  have hCcompact : IsCompact C := hScompact.union hKxcompact
  have hCvec : IsCompact (PParabolic.HilbertVec.ofVecL n '' C) :=
    hCcompact.image (PParabolic.HilbertVec.ofVecL n).continuous
  obtain ⟨B,hB⟩ := hCvec.isBounded.subset_closedBall (0 : PParabolic.HilbertVec n)
  let R : ℝ := max B 0 + 1
  have hR : 0 < R := by dsimp [R]; linarith [le_max_right B 0]
  have hCball : C ⊆ PParabolic.euclideanBall R := by
    intro x hx
    have hxvec : PParabolic.HilbertVec.ofVecL n x ∈ Metric.closedBall 0 B := hB ⟨_,hx,rfl⟩
    have hxnorm : ‖PParabolic.HilbertVec.ofVecL n x‖ ≤ B := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hxvec
    have hxlength : PParabolic.spatialLength x ≤ B := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using hxnorm
    change PParabolic.spatialLength x < R
    dsimp [R]
    exact lt_of_le_of_lt hxlength (by linarith [le_max_left B 0])
  have hSball : S ⊆ PParabolic.euclideanBall R := fun x hx => hCball (Or.inl hx)
  have hwholeSupport : ∀ t ∈ Icc b c,
      Function.support (fun x : PParabolic.Space n => u (x,t)) ⊆ PParabolic.euclideanBall R := by
    intro t ht x hx
    exact hSball (huSupport t ht hx)
  have hKball : K ⊆ {y | y.1 ∈ PParabolic.euclideanBall R ∧ b < y.2 ∧ y.2 < c} := by
    intro y hy
    have hproj : y.1 ∈ Kx := ⟨y,hy,rfl⟩
    exact ⟨hCball (Or.inr hproj), (hKtime y hy).1, (hKtime y hy).2⟩
  have hlencont : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hclosed : IsClosed {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} :=
    isClosed_Iic.preimage hlencont
  have hlencont : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hclosed : IsClosed {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} :=
    isClosed_Iic.preimage hlencont
  have hclosure : closure (PParabolic.euclideanBall (n := n) R) ⊆
      {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} := by
    apply closure_minimal
    · intro x hx
      exact (show PParabolic.spatialLength x < R from hx).le
    · exact hclosed
  have hRclosure : closure (PParabolic.euclideanBall (n := n) R) ⊆
      PParabolic.euclideanBall (n := n) (R+1) := by
    intro x hx
    change PParabolic.spatialLength x < R+1
    have hx' := hclosure hx
    change PParabolic.spatialLength x ≤ R at hx'
    linarith
  have hb₀b : b - 1 < b := by linarith
  have hcT₀ : c < c + 1 := by linarith
  have hfouter : ∀ᵐ y ∂(volume.prod volume),
      y ∈ PParabolic.euclideanBall (R+1) ×ˢ Ioo (b-1) (c+1) → 0 ≤ f y ∧ f y ≤ M :=
    Eventually.of_forall fun y _ => hfbound y
  obtain ⟨bK,hbbK,hbKc,hmargin,vS,hfamily,henergy,hcompat,hcommon⟩ :=
    PParabolic.Capacity.Internal.Necessity.exists_common_source_path n hn p hp (R+1) R (b-1) b c (c+1) M
      hR hRclosure hb₀b hbc hcT₀ hM K hKcompact hKball f hf hfouter
  have hprovider : ∀ T hT, ∃ vE5 : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp (lt_trans hbc hT) 0
        (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) vE5 ∧
      vS T hT = vE5 := by
    intro T hT
    let reaction := (hfamily T hT).1
    obtain ⟨vE5,hE5,_hdata,huniq⟩ :=
      PParabolic.Existence.Internal.Evolution.FullE5Provider.exists_unique_reaction_evolution n hn p hp
        (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
        b T (lt_trans hbc hT) M
        (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) reaction 0
    exact ⟨vE5,hE5,huniq (vS T hT) (hfamily T hT).2⟩
  exact ⟨R,hR,hKball,hSball,hwholeSupport,bK,hbbK,hbKc,hmargin,vS,hfamily,henergy,hcompat,hcommon,hprovider⟩

end Wiener.Necessity


namespace Wiener.Necessity
open MeasureTheory Set Filter Wiener.Evolution Wiener.Replacement
open scoped ENNReal Topology

/-- Compose the literal indicator-source evolution family with the original-data
source-restriction comparison on a containing outer ball. The resulting path
has zero data, continues homogeneously after the source, and stays between
zero and the restriction of the original forced path. -/
private theorem original_data_large_ball_source_comparison
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {b c : ℝ} (hbc : b < c)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R : ℝ) (hR : 0 < R)
    (K : Set (PParabolic.Space n × ℝ)) (hKcompact : IsCompact K)
    (hKtime : ∀ y ∈ K, b < y.2 ∧ y.2 < c)
    (hKspace : K ⊆ {y | y.1 ∈ PParabolic.euclideanBall R})
    (f : PParabolic.Space n × ℝ → ℝ) (hf : Measurable f)
    (M : ℝ) (hM : 0 ≤ M)
    (hfbound : ∀ y, 0 ≤ f y ∧ f y ≤ M)
    (A : ℝ)
    (T : ℝ) (hT : c < T)
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (R+1)) b T)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall (R+1)))
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall (R+1))
      (PParabolic.Analysis.isBounded_euclideanBall (R+1)))
    (hu : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall (R+1))
      (PParabolic.Analysis.isBounded_euclideanBall (R+1)) hp u z d)
    (heU : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall (R+1))
      (PParabolic.Analysis.isBounded_euclideanBall (R+1)) hp
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f (y.1,y.2.val)) z d)
    (hUbound : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (R+1)),
        0 ≤ u t x ∧ u t x ≤ A)
    :
    ∃ bK : ℝ, b < bK ∧ bK < c ∧
      (∀ y ∈ K, bK < y.2 ∧ y.2 < c) ∧
      ∃ v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hp (lt_trans hbc hT) 0
          (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) v ∧
        (∀ x : PParabolic.Space n, ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T, c ≤ t.val →
          PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val) = 0) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
          0 ≤ v t x ∧
          v t x ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath
            (show PParabolic.euclideanBall (n := n) R ⊆ PParabolic.euclideanBall (n := n) (R+1) from
              fun x hx => by
                change PParabolic.spatialLength x < R at hx
                change PParabolic.spatialLength x < R+1
                linarith)
            u t x ∧
          PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath
            (show PParabolic.euclideanBall (n := n) R ⊆ PParabolic.euclideanBall (n := n) (R+1) from
              fun x hx => by
                change PParabolic.spatialLength x < R at hx
                change PParabolic.spatialLength x < R+1
                linarith)
            u t x ≤ A) := by
  classical
  have hUD : PParabolic.euclideanBall (n := n) R ⊆ PParabolic.euclideanBall (n := n) (R+1) := by
    intro x hx
    change PParabolic.spatialLength x < R at hx
    change PParabolic.spatialLength x < R+1
    linarith
  have hlencont : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hclosed : IsClosed {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} :=
    isClosed_Iic.preimage hlencont
  have hclosure : closure (PParabolic.euclideanBall (n := n) R) ⊆
      {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} := by
    apply closure_minimal
    · intro x hx
      exact (show PParabolic.spatialLength x < R from hx).le
    · exact hclosed
  have hRclosure : closure (PParabolic.euclideanBall (n := n) R) ⊆
      PParabolic.euclideanBall (n := n) (R+1) := by
    intro x hx
    change PParabolic.spatialLength x < R+1
    have hx' := hclosure hx
    change PParabolic.spatialLength x ≤ R at hx'
    linarith
  have hb₀b : b-1 < b := by linarith
  have hcT₀ : c < c+1 := by linarith
  have hfouter : ∀ᵐ y ∂(volume.prod volume),
      y ∈ PParabolic.euclideanBall (R+1) ×ˢ Ioo (b-1) (c+1) → 0 ≤ f y ∧ f y ≤ M :=
    Eventually.of_forall fun y _ => hfbound y
  obtain ⟨bK,hbbK,hbKc,hmargin,vS,hfamily,_henergy,_hcompat,_hcommon⟩ :=
    PParabolic.Capacity.Internal.Necessity.exists_common_source_path n hn p hp (R+1) R (b-1) b c (c+1) M
      hR hRclosure hb₀b hbc hcT₀ hM K hKcompact
      (fun y hy => ⟨hKspace hy,(hKtime y hy).1,(hKtime y hy).2⟩)
      f hf hfouter
  let v := vS T hT
  have hv := (hfamily T hT).2
  have hFpos : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (R+1)) b T,
      0 ≤ f (y.1,y.2.val) :=
    Eventually.of_forall fun y => (hfbound (y.1,y.2.val)).1
  have hFsliceMeas (t : PParabolic.FunctionSpaces.Evolution.Time b T) : Measurable (fun x : PParabolic.Space n => f (x,t.val)) :=
    hf.comp (measurable_id.prodMk measurable_const)
  have hFsliceBound (t : PParabolic.FunctionSpaces.Evolution.Time b T) : ∀ x, |f (x,t.val)| ≤ M := by
    intro x
    have hx := hfbound (x,t.val)
    exact abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  have hFLp : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      MemLp (fun x => f (x,t.val)) p.dual.q
        (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (R+1))) := by
    let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (R+1))) :=
      isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall (n := n) (R+1)).measure_lt_top.ne
    filter_upwards [] with t
    exact MemLp.of_bound (hFsliceMeas t).aestronglyMeasurable M
      (Eventually.of_forall (hFsliceBound t))
  have hsourceMeas : Measurable (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f) :=
    Measurable.indicator hf hKcompact.isClosed.measurableSet
  have hsourceBound : ∀ y, |PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y| ≤ M := by
    intro y
    by_cases hy : y ∈ K
    · have hyf := hfbound y
      simp [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity, hy]
      exact abs_le.mpr ⟨by linarith [hyf.1], hyf.2⟩
    · simp [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity, hy, hM]
  have hsourceSliceMeas (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
      Measurable (fun x : PParabolic.Space n => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) :=
    hsourceMeas.comp (measurable_id.prodMk measurable_const)
  have hgLp : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      MemLp (fun x => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) p.dual.q
        (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) := by
    let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)) :=
      isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall (n := n) R).measure_lt_top.ne
    filter_upwards [] with t
    exact MemLp.of_bound (hsourceSliceMeas t).aestronglyMeasurable M
      (Eventually.of_forall fun x => hsourceBound (x,t.val))
  have hUpos : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (R+1)), 0 ≤ u t x := by
    intro t
    filter_upwards [hUbound t] with x hx
    exact hx.1
  have hcompare :=
    original_data_indicator_comparison_on_inner_domain
      (n := n) (hn := hn) (p := p)
      (D := PParabolic.euclideanBall (R+1)) (U := PParabolic.euclideanBall R)
      (hoD := PParabolic.Analysis.isOpen_euclideanBall (R+1)) (hbD := PParabolic.Analysis.isBounded_euclideanBall (R+1))
      (hoU := PParabolic.Analysis.isOpen_euclideanBall R) (hbU := PParabolic.Analysis.isBounded_euclideanBall R)
      (hUD := hUD)
      (hlU := PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
      (hbt := lt_trans hbc hT) (hp := hp) (K := K) (F := f)
      (u := u) (z := z) (d := d) hu heU hUpos hFpos hFLp hgLp (v := v) hv
  have hUcap : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hUD u t x ≤ A := by
    intro t
    filter_upwards [
      ae_mono (Measure.restrict_mono hUD le_rfl) (hUbound t),
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hUD (u t)] with x hx hvalue
    change (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue hUD (u t) : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R)) x ≤ A
    rw [hvalue]
    exact hx.2
  have hcompareCap : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        0 ≤ v t x ∧
        v t x ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hUD u t x ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hUD u t x ≤ A := by
    intro t
    filter_upwards [hcompare t, hUcap t] with x hx hcap
    exact ⟨hx.1,hx.2,hcap⟩
  have hpost : ∀ x : PParabolic.Space n, ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T, c ≤ t.val →
      PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val) = 0 := by
    intro x t hct
    by_cases hmem : (x,t.val) ∈ K
    · have ht := (hKtime (x,t.val) hmem).2
      exact (not_lt_of_ge hct ht).elim
    · simp [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity,hmem]
  exact ⟨bK,hbbK,hbKc,hmargin,v,hv,hpost,hcompareCap⟩

end Wiener.Necessity

open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff

namespace Wiener.LocalEnergy.Weak
open Evolution Trace

/-- The literal distributional equation with a bounded density. -/
def _root_.PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (b T : ℝ) (U f : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) : Prop :=
  ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
    (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      ∫ y, f y * φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T

theorem _root_.PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation.restrict
    {n : ℕ} {p : PParabolic.Exponent} {D A : Set (PParabolic.Space n)} {b T a c : ℝ}
    {U f : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p D b T U f G)
    (hAD : A ⊆ D) (hba : b ≤ a) (hcT : c ≤ T) :
    PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p A a c U f G := by
  intro φ
  have hs : tsupport (φ : PParabolic.Space n × ℝ → ℝ) ⊆ PParabolic.spaceTimeCylinder D b T := fun y hy =>
    let hm := φ.property.2.2 hy
    ⟨hAD hm.1, hba.trans_lt hm.2.1, hm.2.2.trans_le hcT⟩
  let Φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T) :=
    ⟨φ.val, φ.property.1, φ.property.2.1, hs⟩
  have hsource (B : Set (PParabolic.Space n)) (d e : ℝ)
      (hsB : tsupport (φ : PParabolic.Space n × ℝ → ℝ) ⊆ PParabolic.spaceTimeCylinder B d e) :
      (∫ y, f y * φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B d e) =
        ∫ y, f y * φ.val y ∂(volume.prod volume) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [image_eq_zero_of_notMem_tsupport (fun hm => hy (hsB hm)), mul_zero]
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_eq_integral p U G φ.property.2.2,
    hsource A a c φ.property.2.2]
  have he := h Φ
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_eq_integral p U G hs, hsource D b T hs] at he
  exact he

/-- Compact product tests in the original forced equation. -/
theorem _root_.PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation.productTest_identity
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b T : ℝ}
    {U f : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hb : Bornology.IsBounded D) (h : PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p D b T U f G)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U G)
    (hf : MemLp f p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (ψ : PParabolic.Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ D)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ Ioo b T) :
    (∫ t in Ioo b T, (∫ x, U (x,t) * ψ x ∂PParabolic.FunctionSpaces.spatialMeasure D) * deriv φ t) =
      ∫ t in Ioo b T, ((∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t)))
        (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x) ∂PParabolic.FunctionSpaces.spatialMeasure D) -
        ∫ x, f (x,t) * ψ x ∂PParabolic.FunctionSpaces.spatialMeasure D) * φ t := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo b T))))
  let F : PParabolic.Space n × ℝ → ℝ := fun y => U y * (ψ y.1 * deriv φ y.2)
  let H : PParabolic.Space n × ℝ → ℝ := fun y => inner ℝ (PParabolic.Equation.pFlux p (G y))
    (φ y.2 • PParabolic.FunctionSpaces.smoothSpatialGradient ψ y.1)
  let J : PParabolic.Space n × ℝ → ℝ := fun y => f y * (ψ y.1 * φ y.2)
  have hψtop : MemLp ψ ∞ (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (hψ.continuous.memLp_of_hasCompactSupport hcψ).restrict D
  have hφtop : MemLp φ ∞ (volume.restrict (Ioo b T)) :=
    (hφ.continuous.memLp_of_hasCompactSupport hcφ).restrict _
  have hφ'top : MemLp (deriv φ) ∞ (volume.restrict (Ioo b T)) :=
    ((hφ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hcφ.deriv).restrict _
  have hF : Integrable F (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    have ht := (hE.value_memLp.integrable p.q_one_lt.le).smul_of_top_right
      ((hψtop.comp_fst _).mul (hφ'top.comp_snd _))
    apply ht.congr
    filter_upwards with y
    change (ψ y.1 * deriv φ y.2) * U y = U y * (ψ y.1 * deriv φ y.2)
    ring
  have hH : Integrable H (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    PParabolic.Analysis.Internal.integrable_dual_inner p (PParabolic.Equation.Internal.memLp_pFlux p hE.gradient_memLp)
      ((hφtop.comp_snd _).smul
        ((PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p hψ hcψ).comp_fst _))
  have hJ : Integrable J (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    have ht := (hf.integrable p.dual.q_one_lt.le).smul_of_top_right
      ((hψtop.comp_fst _).mul (hφtop.comp_snd _))
    apply ht.congr
    filter_upwards with y
    change (ψ y.1 * φ y.2) * f y = f y * (ψ y.1 * φ y.2)
    ring
  let Φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T) :=
    ⟨PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ψ φ, PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.contDiff_productTest hψ hφ,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.hasCompactSupport_productTest hcψ hcφ,
      fun y hy => ⟨hsψ (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.tsupport_productTest hy).1, hsφ (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.tsupport_productTest hy).2⟩⟩
  have heq : (∫ y, -F y + H y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      ∫ y, J y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
    convert h Φ using 1
    · apply integral_congr_ae
      filter_upwards with y
      change -F y + H y = PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ψ φ) y
      rw [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_timeDerivative hψ hφ,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_spatialGradient hψ hφ]
      dsimp [F, H]
      ring
    · rfl
  rw [show (∫ y, -F y + H y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      -(∫ y, F y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) + ∫ y, H y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T by
    simpa only [Pi.neg_apply, integral_neg] using integral_add hF.neg hH] at heq
  have hFJ : (∫ y, F y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      (∫ y, H y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) - ∫ y, J y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
    linarith only [heq]
  change (∫ y, F y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo b T))) =
    (∫ y, H y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo b T))) -
      ∫ y, J y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo b T)) at hFJ
  rw [integral_prod_symm F hF, integral_prod_symm H hH,
    integral_prod_symm J hJ, ← integral_sub hH.integral_prod_right hJ.integral_prod_right] at hFJ
  convert hFJ using 1
  · apply integral_congr_ae
    filter_upwards with t
    rw [← integral_mul_const]
    congr 1
    funext x
    dsimp [F]
    ring
  · apply integral_congr_ae
    filter_upwards with t
    rw [sub_mul, ← integral_mul_const, ← integral_mul_const]
    apply congrArg₂ (fun x y : ℝ => x-y)
    · apply integral_congr_ae
      filter_upwards with x
      dsimp [H]
      rw [inner_smul_right]
      ring
    · apply integral_congr_ae
      filter_upwards with x
      dsimp [J]
      ring

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak.Trace
open Evolution Wiener.Replacement

/-- Raw forced energy data construct the full dual derivative of their original
continuous energy path. No derivative or lateral datum is an input. -/
theorem _root_.PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.exists_forced_full_energy_witness_of_raw
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) {b T : ℝ}
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U G)
    (hf : MemLp f p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (he : PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p D b T U f G)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hP : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t.val)) :
    ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
      (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d ∧
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp
        (fun y => f (y.1,y.2.val)) z d ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => G (x,t.val) := by
  obtain ⟨z₀,hz₀,hzraw⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := hE) ho hb)
  let z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho := fun t => z₀ t.val
  have hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_time hz₀
  have hzr : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => U (x,t.val)) ∧
      ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => G (x,t.val)) :=
    (ae_restrict_iff_subtype measurableSet_Ioo).mp hzraw
  have hFm := PParabolic.Equation.Internal.memLp_pFlux p (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_spaceTime hE.gradient_memLp)
  have hRm := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_spaceTime hf
  let F := hFm.toLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.Equation.pFlux p (G (y.1,y.2.val)))
  let R := hRm.toLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f (y.1,y.2.val))
  obtain ⟨AF,AR,_hAF,_hAR,hphys⟩ :=
    PParabolic.Equation.Internal.Evolution.exists_spaceTimeDensityToDual (hn := hn) (p := p) (ho := ho) (hb := hb) (b := b) (T := T)
  let dL := PParabolic.Equation.Internal.Evolution.dualDensityDifference AF AR (F,R)
  let d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb := fun t => dL t
  have hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := Lp.memLp dL
  have hFs := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hFm.coeFn_toLp
  have hRs := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hRm.coeFn_toLp
  have heq : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      d t v + (∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (v.gradientLp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, f (x,t.val) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    filter_upwards [(hphys F R).2,hFs,hRs] with t ht hft hrt
    intro v
    have hflux : (∫ x, inner ℝ (F (x,t)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_congr_ae
      filter_upwards [hft] with x hx
      rw [hx]
    have hsource : (∫ x, R (x,t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, f (x,t.val) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_congr_ae
      filter_upwards [hrt] with x hx
      rw [hx]
    exact (ht v).2.2.2.2.2 hp |>.2.2 |>.trans (by rw [hsource]) |>
      (fun hh => by simpa only [hflux] using hh)
  have hH : MemLp P.interior ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    obtain ⟨C,hC⟩ := (isCompact_range P.continuous).isBounded.exists_norm_le
    exact MemLp.of_bound P.continuous_interior.aestronglyMeasurable C
      (Eventually.of_forall fun t => hC _ (mem_range_self (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
  have hweak : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp P d := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.weakIdentity_of_supportedSmooth hp hH hd
    intro ψ hψ hcψ hsψ φ hφ hcφ hsφ
    let v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth ψ hψ hcψ hsψ
    have hv : ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ψ :=
      (v.toValueLp_ae hp).trans (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.ofSupportedSmooth_scalar_ae ψ hψ hcψ hsψ)
    have hvg : (v.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        PParabolic.FunctionSpaces.smoothSpatialGradient ψ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.ofSupportedSmooth_gradient_ae ψ hψ hcψ hsψ
    have hprod := he.productTest_identity hb hE hf ψ hψ hcψ hsψ φ hφ hcφ hsφ
    calc
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, (∫ x, U (x,t.val) * ψ x ∂PParabolic.FunctionSpaces.spatialMeasure D) *
          deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
        apply integral_congr_ae
        filter_upwards [hP] with t ht
        congr 1
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [ht,hv] with x hx hψx
        rw [hx,hψx,Real.inner_apply]
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ((∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val)))
          (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x) ∂PParabolic.FunctionSpaces.spatialMeasure D) -
          ∫ x, f (x,t.val) * ψ x ∂PParabolic.FunctionSpaces.spatialMeasure D) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
        exact (PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (fun t =>
          (∫ x, U (x,t) * ψ x ∂PParabolic.FunctionSpaces.spatialMeasure D) * deriv φ t)).trans
          (hprod.trans (PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (fun t =>
            ((∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t))) (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x)
              ∂PParabolic.FunctionSpaces.spatialMeasure D) - ∫ x, f (x,t) * ψ x ∂PParabolic.FunctionSpaces.spatialMeasure D) * φ t)).symm)
      _ = _ := by
        rw [← integral_neg]
        apply integral_congr_ae
        filter_upwards [heq] with t ht
        have heV := ht v
        have hvgI : (∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (v.gradientLp x)
            ∂PParabolic.FunctionSpaces.spatialMeasure D) = ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val)))
              (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
          apply integral_congr_ae
          filter_upwards [hvg] with x hx
          rw [hx]
        have hvI : (∫ x, f (x,t.val) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
            ∫ x, f (x,t.val) * ψ x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
          apply integral_congr_ae
          filter_upwards [hv] with x hx
          rw [hx]
        rw [hvgI,hvI] at heV
        have hdv : (∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val)))
            (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x) ∂PParabolic.FunctionSpaces.spatialMeasure D) -
            (∫ x, f (x,t.val) * ψ x ∂PParabolic.FunctionSpaces.spatialMeasure D) = -d t v := by
          linarith only [heV]
        change _ = -(d t v * φ t.val)
        rw [hdv,neg_mul]
  refine ⟨z,d,⟨hz,hd,?_,hweak⟩,?_,hzr.mono fun _ ht => ht.2⟩
  · filter_upwards [hzr,hP] with t ht hPt
    exact ht.1.trans hPt.symm
  · filter_upwards [heq,hzr] with t ht hzt
    intro v
    have hgrad : (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).val.snd x)) (v.gradientLp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) = ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val)))
          (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_congr_ae
      filter_upwards [hzt.2] with x hx
      rw [hx]
    rw [hgrad]
    exact ht v

end Wiener.LocalEnergy.Weak.Trace



namespace Wiener.Evolution
open LocalEnergy.Weak.Trace

theorem _root_.PParabolic.Capacity.Internal.Evolution.memLp_timeWindowInclusion {X : Type*} [NormedAddCommGroup X]
    {b₀ T₀ b T : ℝ} (hbb : b₀ ≤ b) (hTT : T ≤ T₀)
    {f : PParabolic.FunctionSpaces.Evolution.Time b₀ T₀ → X} {r : ℝ≥0∞} (hf : MemLp f r (PParabolic.FunctionSpaces.Evolution.timeMeasure b₀ T₀)) :
    MemLp (fun t => f (PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hbb hTT t)) r (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  have hm : (PParabolic.FunctionSpaces.Evolution.timeMeasure b T).map (PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hbb hTT) ≤ PParabolic.FunctionSpaces.Evolution.timeMeasure b₀ T₀ := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.map_timeWindowInclusion]
    exact Measure.restrict_le_self
  exact (hf.mono_measure hm).comp_of_map
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.continuous_timeWindowInclusion hbb hTT).measurable.aemeasurable

private theorem integral_timeWindowInclusion
    {b₀ T₀ b T : ℝ} (hbb : b₀ ≤ b) (hTT : T ≤ T₀)
    {f : PParabolic.FunctionSpaces.Evolution.Time b₀ T₀ → ℝ} (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure b₀ T₀))
    (hz : ∀ t : PParabolic.FunctionSpaces.Evolution.Time b₀ T₀, t.val ∉ Ioo b T → f t = 0) :
    (∫ t, f (PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hbb hTT t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ∫ t, f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b₀ T₀ := by
  have hm : (PParabolic.FunctionSpaces.Evolution.timeMeasure b T).map (PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hbb hTT) ≤ PParabolic.FunctionSpaces.Evolution.timeMeasure b₀ T₀ := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.map_timeWindowInclusion]
    exact Measure.restrict_le_self
  rw [← integral_map (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.continuous_timeWindowInclusion hbb hTT).measurable.aemeasurable
    (hf.aestronglyMeasurable.mono_measure hm),PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.map_timeWindowInclusion]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero hz

/-- Restriction to a time window retains the original full energy path and
both profiles, including the original values at the new endpoints. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness.restrictWindow
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b₀ T₀ b T : ℝ}
    {hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val}
    {P : PParabolic.FunctionSpaces.Evolution.HPath D b₀ T₀} {z : PParabolic.FunctionSpaces.Evolution.Time b₀ T₀ → PParabolic.Sobolev p ho}
    {d : PParabolic.FunctionSpaces.Evolution.Time b₀ T₀ → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (h : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d) (hbb : b₀ ≤ b) (hTT : T ≤ T₀) :
    PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P hbb hTT)
      (fun t => z (PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hbb hTT t))
      (fun t => d (PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hbb hTT t)) := by
  refine ⟨PParabolic.Capacity.Internal.Evolution.memLp_timeWindowInclusion hbb hTT h.1,
    PParabolic.Capacity.Internal.Evolution.memLp_timeWindowInclusion hbb hTT h.2.1,
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.quasiMeasurePreserving_timeWindowInclusion hbb hTT).ae h.2.2.1,?_⟩
  intro v φ hφ hc hs
  have hs₀ : tsupport φ ⊆ Ioo b₀ T₀ := fun x hx =>
    ⟨hbb.trans_lt (hs hx).1,(hs hx).2.trans_le hTT⟩
  have hzero (x : ℝ) (hx : x ∉ Ioo b T) : φ x = 0 ∧ deriv φ x = 0 := by
    have hn : x ∉ tsupport φ := fun hh => hx (hs hh)
    exact ⟨image_eq_zero_of_notMem_tsupport hn,
      Function.notMem_support.mp (fun hh => hn (support_deriv_subset hh))⟩
  have hleft : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b₀ T₀ =>
      inner ℝ (P.interior t) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) * deriv φ t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure b₀ T₀) :=
    PParabolic.FunctionSpaces.Internal.Evolution.integrable_timeMeasure_of_continuous_closed _
      ((P.continuous.inner continuous_const).mul
        ((hφ.continuous_deriv (by simp)).comp continuous_subtype_val))
  have hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b₀ T₀) := h.2.1.integrable p.dual.q_one_lt.le
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuous.continuousOn
  have hright : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b₀ T₀ => d t v * φ t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure b₀ T₀) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hd).mul_bdd
      (hφ.continuous.comp continuous_subtype_val).aestronglyMeasurable
      (Eventually.of_forall fun t => hC t.val ⟨t.property.1.le,t.property.2.le⟩)
  have hl := Wiener.Evolution.integral_timeWindowInclusion hbb hTT hleft (fun t ht => by
    rw [(hzero t.val ht).2,mul_zero])
  have hr := Wiener.Evolution.integral_timeWindowInclusion hbb hTT hright (fun t ht => by
    rw [(hzero t.val ht).1,mul_zero])
  exact hl.trans ((h.2.2.2 v φ hφ hc hs₀).trans (congrArg Neg.neg hr.symm))

end Wiener.Evolution

namespace Wiener.LocalEnergy.Weak.Trace
open Evolution Wiener.Replacement

/-- The original forced energy path on an arbitrary open ambient domain
restricts to a full forced-energy witness on an interior ball or bounded open
set. In particular the ambient domain may be all of space. -/
private theorem localize_original_forced_energy_path
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    {b₀ T₀ : ℝ} (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hE : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D b₀ T₀ U G)
    (he : PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p D b₀ T₀ U f G)
    (hfm : AEStronglyMeasurable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b₀ T₀))
    (M : ℝ) (hfM : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b₀ T₀, ‖f y‖ ≤ M)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b₀ T₀)
    (hP : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b₀ T₀,
      (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t.val))
    (A : Set (PParabolic.Space n)) (hoA : IsOpen A) (hcA : IsCompact (closure A))
    (hAD : closure A ⊆ D) (b T : ℝ) (hb₀b : b₀ < b) (hbT : b < T) (hTT₀ : T < T₀) :
    ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p hoA)
      (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hoA (hcA.isBounded.subset subset_closure)),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hoA (hcA.isBounded.subset subset_closure) hp
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath (subset_closure.trans hAD)
          (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P hb₀b.le hTT₀.le)) z d ∧
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p hoA (hcA.isBounded.subset subset_closure) hp
        (fun y => f (y.1,y.2.val)) z d ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure A]
          fun x => G (x,t.val) := by
  have hsmall : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure A b T ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b₀ T₀ :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_closure.trans hAD)
      (fun _ ht => ⟨hb₀b.trans ht.1,ht.2.trans hTT₀⟩)
  let hbA : Bornology.IsBounded A := hcA.isBounded.subset subset_closure
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure A b T) := by
    let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure A) := isFiniteMeasure_restrict.mpr hbA.measure_lt_top.ne
    unfold PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
    infer_instance
  have hf : MemLp f p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure A b T) :=
    MemLp.of_bound (hfm.mono_measure hsmall) M (ae_mono hsmall hfM)
  have hEsmall := hE.localEnergy A hoA hcA hAD b T hb₀b hbT hTT₀
  have hesmall := he.restrict (subset_closure.trans hAD) hb₀b.le hTT₀.le
  have hPtime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P hb₀b.le hTT₀.le).interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => U (x,t.val) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.quasiMeasurePreserving_timeWindowInclusion hb₀b.le hTT₀.le).ae hP
  exact PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.exists_forced_full_energy_witness_of_raw hn p hoA hbA hp U f G
    hEsmall hf hesmall _ (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath_raw (subset_closure.trans hAD) _ hPtime)

/-- A fixed compact support supplies the literal zero-trace Bochner profile.
The cutoff is chosen from the support and domain, independently of the path. -/
private theorem IsFullEnergyWitness.toEvolutionWitness_of_compact_support
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {P : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb} {f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (h : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d)
    (he : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f z d)
    (S : Set (PParabolic.Space n)) (hS : IsCompact S) (hSD : S ⊆ D)
    (hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      x ∉ S → P.interior t x = 0) :
    ∃ w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp (fun x t _ => f (x,t)) P w d ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (w t) = z t := by
  obtain ⟨χ,hχ,hcχ,hsχ,_hχ01,hχone⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hS ho hSD
  have hχ₁ : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  let w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun t =>
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffMultiplier hn hb χ hχ₁ hcχ hsχ (z t)
  have hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_cutoffProfile χ hχ₁ hcχ hsχ h.1
  have hequal : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (w t) = z t := by
    filter_upwards [h.2.2.1,hs] with t ht hst
    apply PParabolic.Sobolev.value_injective p ho
    apply Lp.ext
    filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement_value_ae hn hb χ hχ₁ hcχ hsχ (z t),ht,hst]
      with x hcut hx hxS
    change (w t).scalarLp x = (z t).val.fst x
    change (w t).scalarLp x = χ x * (z t).val.fst x at hcut
    rw [hcut]
    by_cases hxs : x ∈ S
    · rw [hχone.self_of_nhdsSet x hxs,one_mul]
    · rw [hx,hxS hxs,mul_zero]
  refine ⟨w,⟨hw,h.2.1,?_,h.2.2.2,?_⟩,hequal⟩
  · filter_upwards [hequal,h.2.2.1] with t ht hzt
    apply Lp.ext
    filter_upwards [(w t).toValueLp_ae hp,hzt] with x hx hzx
    rw [hx]
    have hval := congrArg (fun q : PParabolic.Sobolev p ho => q.val.fst) ht
    change (w t).scalarLp = (z t).val.fst at hval
    rw [hval]
    exact hzx
  · filter_upwards [he,hequal] with t ht hwt
    intro v
    have hgrad := congrArg (fun q : PParabolic.Sobolev p ho => q.val.snd) hwt
    change (w t).gradientLp = (z t).val.snd at hgrad
    rw [hgrad]
    exact ht v

end Wiener.LocalEnergy.Weak.Trace


namespace Wiener.Necessity
open Wiener.Evolution Wiener.Replacement Wiener.LocalEnergy.Weak
open Wiener.LocalEnergy.Weak.Trace

/-- The source-restriction construction for the original outer-cylinder energy
data. Both time endpoints and the spatial restriction are specified here;
the original path has no zero-lateral condition. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.source_restriction_on_original_outer_cylinder
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (R₀ R b₀ b c T₀ M a : ℝ) (hR : 0 < R)
    (hRR : closure (PParabolic.euclideanBall (n := n) R) ⊆ PParabolic.euclideanBall (n := n) R₀)
    (hb₀b : b₀ < b) (hbc : b < c) (hcT₀ : c < T₀) (hM : 0 ≤ M)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKQ : K ⊆ {y | y.1 ∈ PParabolic.euclideanBall R ∧ b < y.2 ∧ y.2 < c})
    (f : PParabolic.Space n × ℝ → ℝ) (hfm : Measurable f)
    (hf : ∀ᵐ y ∂(volume.prod volume),
      y ∈ PParabolic.euclideanBall R₀ ×ˢ Ioo b₀ T₀ → 0 ≤ f y ∧ f y ≤ M)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R₀) b₀ T₀)
    (z : PParabolic.FunctionSpaces.Evolution.Time b₀ T₀ → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall R₀))
    (d : PParabolic.FunctionSpaces.Evolution.Time b₀ T₀ → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R₀)
      (PParabolic.Analysis.isBounded_euclideanBall R₀))
    (hP : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R₀)
      (PParabolic.Analysis.isBounded_euclideanBall R₀) hp P z d)
    (he : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall R₀)
      (PParabolic.Analysis.isBounded_euclideanBall R₀) hp (fun y => f (y.1,y.2.val)) z d)
    (hbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b₀ T₀, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R₀),
      0 ≤ P.interior t x ∧ P.interior t x ≤ a) :
    ∃ bK : ℝ, b < bK ∧ bK < c ∧ (∀ y ∈ K, bK < y.2 ∧ y.2 < c) ∧
    ∃ vS : ∀ S : ℝ, c < S → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b S,
      (∀ S hS, PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction (PParabolic.euclideanBall R) b S M
        (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) ∧
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
          hp (hbc.trans hS) 0 (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) (vS S hS)) ∧
      (∀ S₁ hS₁ S₂ hS₂ (t : ℝ) (htb : b ≤ t) (ht₁ : t ≤ S₁) (ht₂ : t ≤ S₂),
        vS S₁ hS₁ ⟨t,htb,ht₁⟩ = vS S₂ hS₂ ⟨t,htb,ht₂⟩) ∧
      (∃ v : ∀ t : ℝ, b ≤ t → PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R),
        (∀ S hS, (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S => v t.val t.property.1) = vS S hS) ∧
        (∀ t hbt, t < bK → v t hbt = 0)) ∧
      (∀ S hS, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        0 ≤ vS S hS (PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion hS.le t) x ∧
        vS S hS (PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion hS.le t) x ≤
          PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath (subset_closure.trans hRR) (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P hb₀b.le hcT₀.le) t x ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath (subset_closure.trans hRR) (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P hb₀b.le hcT₀.le) t x ≤ a) ∧
      (K = ∅ → (∫ y in K, f y ∂(volume.prod volume)) = 0 ∧ ∀ S hS, vS S hS = 0) := by
  classical
  have hUD := subset_closure.trans hRR
  obtain ⟨bK,hbbK,hbKc,hmargin,vS,hfamily,_henergy,hcompat,hcommon⟩ :=
    PParabolic.Capacity.Internal.Necessity.exists_common_source_path n hn p hp R₀ R b₀ b c T₀ M hR hRR hb₀b hbc hcT₀ hM
      K hK hKQ f hfm hf
  have huTime := hP.restrictWindow hb₀b.le hcT₀.le
  have heTime : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall R₀)
      (PParabolic.Analysis.isBounded_euclideanBall R₀) hp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b c => f (y.1,y.2.val))
      (fun t => z (PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hb₀b.le hcT₀.le t))
      (fun t => d (PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hb₀b.le hcT₀.le t)) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.quasiMeasurePreserving_timeWindowInclusion hb₀b.le hcT₀.le).ae he
  have hPall := P.interval_of_ae (hb₀b.trans (hbc.trans hcT₀))
    (PParabolic.Analysis.isBounded_euclideanBall R₀) a hbound
  have hPpos : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R₀),
      0 ≤ (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P hb₀b.le hcT₀.le) t x := fun t =>
    (hPall (PParabolic.Equation.LocalEnergy.Weak.Trace.closedWindowInclusion hb₀b.le hcT₀.le t)).mono fun _ hx => hx.1
  have hfraw : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R₀) b c,
      0 ≤ f y ∧ f y ≤ M := by
    have hf₀ : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R₀) b₀ T₀,
        0 ≤ f y ∧ f y ≤ M := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
      exact (ae_restrict_iff' ((PParabolic.Analysis.isOpen_euclideanBall R₀).measurableSet.prod measurableSet_Ioo)).mpr hf
    exact ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (Subset.rfl)
      (fun _ ht => ⟨hb₀b.trans ht.1,ht.2.trans hcT₀⟩)) hf₀
  have hfsub : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R₀) b c,
      0 ≤ f (y.1,y.2.val) ∧ f (y.1,y.2.val) ≤ M :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff).mpr hfraw
  have hFLp : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
      MemLp (fun x => f (x,t.val)) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R₀)) := by
    let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R₀)) :=
      isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall (n := n) R₀).measure_lt_top.ne
    filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hfsub] with t ht
    apply MemLp.of_bound ((hfm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable) M
    filter_upwards [ht] with x hx
    change |f (x,t.val)| ≤ M
    exact abs_le.mpr ⟨by linarith [hx.1],hx.2⟩
  have hgLp : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
      MemLp (fun x => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) p.dual.q
        (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) := by
    filter_upwards [hFLp] with t ht
    have hs : MeasurableSet {x : PParabolic.Space n | (x, t.val) ∈ K} :=
      hK.isClosed.measurableSet.preimage (measurable_id.prodMk measurable_const)
    exact (ht.mono_measure (Measure.restrict_mono hUD le_rfl)).indicator hs.nullMeasurableSet
  refine ⟨bK,hbbK,hbKc,hmargin,vS,hfamily,hcompat,hcommon,?_,?_⟩
  · intro S hS
    have hv : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hp hbc 0 (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val))
        ((vS S hS).restrictHorizon hS.le) := by
      simpa only [PParabolic.Existence.Evolution.horizonTimeInclusion] using (hfamily S hS).2.restrictHorizon hbc hS.le
    have hcmp := Wiener.Necessity.original_data_indicator_comparison_on_inner_domain hn p
      (PParabolic.Analysis.isOpen_euclideanBall R₀) (PParabolic.Analysis.isBounded_euclideanBall R₀)
      (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hUD
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
      hbc hp K f huTime heTime hPpos (hfsub.mono fun _ hh => hh.1) hFLp hgLp hv
    intro t
    filter_upwards [hcmp t,
      ae_mono (Measure.restrict_mono hUD le_rfl)
        (hPall (PParabolic.Equation.LocalEnergy.Weak.Trace.closedWindowInclusion hb₀b.le hcT₀.le t)),
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hUD ((PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P hb₀b.le hcT₀.le) t)] with x hx hPx hr
    exact ⟨hx.1,hx.2,hr.trans_le hPx.2⟩
  · intro hKe
    refine ⟨by simp only [hKe,Measure.restrict_empty,integral_zero_measure],?_⟩
    intro S hS
    have hsol : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hp (hbc.trans hS) 0 (fun _ _ _ => 0) (vS S hS) := by
      simpa [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity,hKe] using (hfamily S hS).2
    have hr : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction (PParabolic.euclideanBall (n := n) R) b S M
        (fun _ _ _ => 0) := by
      simpa [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity,hKe] using (hfamily S hS).1
    obtain ⟨w,hw,hwe⟩ := PParabolic.Obstacle.Internal.Evolution.zero_obstacle_penalty_solution n hn p (PParabolic.euclideanBall R)
      (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) b S (hbc.trans hS) hp 0
    have heq := hsol.eq hp (hbc.trans hS) hr (by simpa using hwe)
    exact heq.trans (ContinuousMap.ext hw)

end Wiener.Necessity


namespace Wiener.LocalEnergy.Weak.Trace
open Evolution Wiener.Replacement

/-- The actual whole-space path, restricted in space and time. -/
def _root_.PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.wholeSpaceRestrictPath {n : ℕ}
    (P : C(ℝ, PParabolic.FunctionSpaces.ValueLp (Set.univ : Set (PParabolic.Space n)))) (A : Set (PParabolic.Space n)) (b T : ℝ) :
    PParabolic.FunctionSpaces.Evolution.HPath A b T :=
  ⟨fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue (subset_univ A) (P t.val),
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue (subset_univ A)).continuous.comp
      (P.continuous.comp continuous_subtype_val)⟩

/-- Literal whole-space weak energy and the original path construct the ball
witness. Bounded forcing is used only for its conjugate product membership. -/
theorem _root_.PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.localize_whole_space_forced_energy_path
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hE : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Set.univ U G)
    (he : ∀ b T : ℝ, PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b T U f G)
    (hfm : Measurable f) (M : ℝ)
    (hfM : ∀ᵐ y ∂(volume.prod volume), ‖f y‖ ≤ M)
    (P : C(ℝ, PParabolic.FunctionSpaces.ValueLp (Set.univ : Set (PParabolic.Space n))))
    (hP : ∀ᵐ t ∂volume,
      (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure Set.univ] fun x => U (x,t))
    (A : Set (PParabolic.Space n)) (hoA : IsOpen A) (hcA : IsCompact (closure A))
    (b T : ℝ) (hbT : b < T) :
    ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p hoA)
      (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hoA (hcA.isBounded.subset subset_closure)),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hoA (hcA.isBounded.subset subset_closure) hp
        (PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.wholeSpaceRestrictPath P A b T) z d ∧
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p hoA (hcA.isBounded.subset subset_closure) hp
        (fun y => f (y.1,y.2.val)) z d ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure A]
          fun x => G (x,t.val) := by
  let hbA : Bornology.IsBounded A := hcA.isBounded.subset subset_closure
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure A b T) := by
    let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure A) := isFiniteMeasure_restrict.mpr hbA.measure_lt_top.ne
    unfold PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
    infer_instance
  have hm : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure A b T ≤ volume.prod volume := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
    exact Measure.restrict_le_self
  have hf : MemLp f p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure A b T) :=
    MemLp.of_bound hfm.aestronglyMeasurable M (ae_mono hm hfM)
  have hEA := hE.2.2 A hoA hcA b T hbT (subset_univ _)
  have hPA : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.wholeSpaceRestrictPath P A b T).interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure A]
        fun x => U (x,t.val) := by
    have hPt : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (P t.val : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure Set.univ] fun x => U (x,t.val) :=
      (ae_restrict_iff_subtype measurableSet_Ioo).mp
        (ae_mono Measure.restrict_le_self hP)
    filter_upwards [hPt] with t ht
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae (subset_univ A) (P t.val)).trans
      (ae_mono (Measure.restrict_mono (subset_univ A) le_rfl) ht)
  exact PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.exists_forced_full_energy_witness_of_raw hn p hoA hbA hp U f G hEA hf
    ((he b T).restrict (subset_univ A) le_rfl le_rfl) _ hPA

end Wiener.LocalEnergy.Weak.Trace

namespace Wiener.Replacement
open Wiener.Evolution Wiener.LocalEnergy.Weak

/-- Changing a density on a product-null set preserves the original equation. -/
theorem _root_.PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation.congr_density_ae
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    {hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val}
    {f g : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (h : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f z d)
    (hfg : f =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T] g) :
    PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp g z d := by
  filter_upwards [h,PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hfg] with t ht hft
  intro v
  exact (ht v).trans (integral_congr_ae (hft.mono fun x hx => congrArg (fun r : ℝ => r * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)) hx))

end Wiener.Replacement

namespace Wiener.Evolution
open Wiener.LocalEnergy.Weak

/-- The energy solution depends on the source density only through its AE class. -/
theorem _root_.PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.congr_density_ae
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    {hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val} {hbt : b < T}
    {f g : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} {u₀ : PParabolic.FunctionSpaces.ValueLp D} {P : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    (h : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt u₀ (fun x t _ => f (x,t)) P)
    (hfg : f =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T] g) :
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt u₀ (fun x t _ => g (x,t)) P := by
  obtain ⟨hinit,z,d,hw⟩ := h
  refine ⟨hinit,z,d,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2.1,?_⟩
  filter_upwards [hw.2.2.2.2,PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hfg] with t ht hft
  intro v
  exact (ht v).trans (integral_congr_ae (hft.mono fun x hx => congrArg (fun r : ℝ => r * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)) hx))

end Wiener.Evolution

namespace Wiener.LocalEnergy.Weak.Trace
open Evolution

theorem _root_.PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.wholeSpaceRestrictPath_raw {n : ℕ}
    (U : PParabolic.Space n × ℝ → ℝ) (P : C(ℝ, PParabolic.FunctionSpaces.ValueLp (Set.univ : Set (PParabolic.Space n))))
    (hP : ∀ᵐ t ∂volume,
      (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure Set.univ] fun x => U (x,t))
    (A : Set (PParabolic.Space n)) (b T : ℝ) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.wholeSpaceRestrictPath P A b T).interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure A]
        fun x => U (x,t.val) := by
  have hPt : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (P t.val : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure Set.univ] fun x => U (x,t.val) :=
    (ae_restrict_iff_subtype measurableSet_Ioo).mp (ae_mono Measure.restrict_le_self hP)
  filter_upwards [hPt] with t ht
  exact (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae (subset_univ A) (P t.val)).trans
    (ae_mono (Measure.restrict_mono (subset_univ A) le_rfl) ht)

end Wiener.LocalEnergy.Weak.Trace

namespace Wiener.Necessity
open Wiener.Evolution Wiener.Replacement Wiener.LocalEnergy.Weak
open Wiener.LocalEnergy.Weak.Trace

/-- Large-ball evolution and source-restriction comparisons for the original
whole-space energy solution. The L-infinity representative is bounded inside
the proof and then transported back to the original density. The comparison
holds at every closed energy time and for each horizon beyond the forcing. -/
private theorem original_whole_space_source_comparison_on_ball
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {b c : ℝ} (hbc : b < c) (R : ℝ) (hR : 0 < R)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKt : ∀ y ∈ K, b < y.2 ∧ y.2 < c)
    (hKx : K ⊆ {y | y.1 ∈ PParabolic.euclideanBall R})
    (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hE : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Set.univ U G)
    (he : ∀ b T : ℝ, PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b T U f G)
    (hfm : Measurable f) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ᵐ y ∂(volume.prod volume), 0 ≤ f y ∧ f y ≤ M)
    (P : C(ℝ, PParabolic.FunctionSpaces.ValueLp (Set.univ : Set (PParabolic.Space n))))
    (hP : ∀ᵐ t ∂volume,
      (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure Set.univ] fun x => U (x,t))
    (a : ℝ) (hU : ∀ᵐ y ∂(volume.prod volume), 0 ≤ U y ∧ U y ≤ a)
    (T : ℝ) (hT : c < T) :
    ∃ v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hp (hbc.trans hT) 0 (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) v ∧
      (∀ x : PParabolic.Space n, ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T, c ≤ t.val → PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val) = 0) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        0 ≤ v t x ∧ v t x ≤ P t.val x ∧ P t.val x ≤ a) := by
  classical
  let fB : PParabolic.Space n × ℝ → ℝ := fun y => min M (max (f y) 0)
  have hfBm : Measurable fB := measurable_const.min (hfm.max measurable_const)
  have hfBb (y : PParabolic.Space n × ℝ) : 0 ≤ fB y ∧ fB y ≤ M :=
    ⟨le_min hM (le_max_right _ _),min_le_left _ _⟩
  have hfB : fB =ᵐ[volume.prod volume] f := by
    filter_upwards [hf] with y hy
    simp only [fB,max_eq_left hy.1,min_eq_right hy.2]
  have hrawle (A : Set (PParabolic.Space n)) : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure A b T ≤ volume.prod volume := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
    exact Measure.restrict_le_self
  have hfBsub (A : Set (PParabolic.Space n)) :
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => fB (y.1,y.2.val)) =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure A b T]
        fun y => f (y.1,y.2.val) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr (ae_mono (hrawle A) hfB)
  have hfNorm : ∀ᵐ y ∂(volume.prod volume), ‖f y‖ ≤ M := by
    filter_upwards [hf] with y hy
    exact abs_le.mpr ⟨by linarith [hy.1],hy.2⟩
  obtain ⟨z,d,hfull,heq,_hgrad⟩ := PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.localize_whole_space_forced_energy_path hn p hp
    U f G hE he hfm M hfNorm P hP (PParabolic.euclideanBall (R+1)) (PParabolic.Analysis.isOpen_euclideanBall (R+1))
    (PParabolic.Analysis.isBounded_euclideanBall (R+1)).isCompact_closure b T (hbc.trans hT)
  have heqB := heq.congr_density_ae (hfBsub (PParabolic.euclideanBall (R+1))).symm
  let Pout := PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.wholeSpaceRestrictPath P (PParabolic.euclideanBall (R+1)) b T
  have hPoutBound : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (R+1)),
      0 ≤ Pout t x ∧ Pout t x ≤ a := by
    apply Pout.interval_of_ae (hbc.trans hT) (PParabolic.Analysis.isBounded_euclideanBall (R+1)) a
    have hUs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (R+1)),
        0 ≤ U (x,t.val) ∧ U (x,t.val) ≤ a :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr (ae_mono (hrawle _) hU))
    filter_upwards [PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.wholeSpaceRestrictPath_raw U P hP (PParabolic.euclideanBall (R+1)) b T,hUs] with t ht hUt
    filter_upwards [ht,hUt] with x hx hUx
    rw [hx]
    exact hUx
  obtain ⟨_bK,_hbbK,_hbKc,_hmargin,v,hvB,_hpost,hcmp⟩ :=
    original_data_large_ball_source_comparison hn p hbc hp R hR K hK hKt hKx fB hfBm
      M hM hfBb a T hT Pout z d hfull heqB hPoutBound
  have hreactionB : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction
      (PParabolic.euclideanBall (n := n) R) b T M
      (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K fB (x,t.val)) := by
    have hgmeas : Measurable (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K fB) :=
      hfBm.indicator hK.isClosed.measurableSet
    refine ⟨⟨fun _ => (hgmeas.comp
      (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))).nullMeasurable,
      Eventually.of_forall fun _ => continuous_const⟩,?_⟩
    exact Eventually.of_forall fun y => ⟨fun _ => by
      by_cases hm : (y.1,y.2.val) ∈ K
      · have hh := hfBb (y.1,y.2.val)
        simpa [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity,hm,abs_of_nonneg hh.1] using hh.2
      · simp [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity,hm,hM],fun _ _ _ => le_rfl⟩
  obtain ⟨vE5,hE5,_hdata,huniq⟩ :=
    PParabolic.Existence.Internal.Evolution.FullE5Provider.exists_unique_reaction_evolution n hn p hp
      (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
      b T (hbc.trans hT) M
      (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K fB (x,t.val)) hreactionB 0
  have hveq : v = vE5 := huniq v hvB
  subst v
  clear hvB
  have hsrc : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K fB (y.1,y.2.val))
      =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T]
        fun y => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (y.1,y.2.val) := by
    filter_upwards [hfBsub (PParabolic.euclideanBall R)] with y hy
    by_cases hmem : (y.1,y.2.val) ∈ K <;> simp [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity,hmem,hy]
  have hv := hE5.congr_density_ae hsrc
  have hUD : PParabolic.euclideanBall (n := n) R ⊆ PParabolic.euclideanBall (n := n) (R+1) := by
    intro x hx
    change PParabolic.spatialLength x < R at hx
    change PParabolic.spatialLength x < R+1
    linarith
  refine ⟨vE5,hv,?_,?_⟩
  · intro x t hct
    by_cases hm : (x,t.val) ∈ K
    · exact (not_lt_of_ge hct (hKt (x,t.val) hm).2).elim
    · simp [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity,hm]
  · intro t
    have hval : (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hUD Pout t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        (P t.val : PParabolic.Space n → ℝ) :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hUD (Pout t)).trans
        (ae_mono (Measure.restrict_mono hUD le_rfl)
          (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae (subset_univ (PParabolic.euclideanBall (R+1))) (P t.val)))
    filter_upwards [hcmp t,hval] with x hx hpx
    change _ = P t.val x at hpx
    rw [hpx] at hx
    exact hx

end Wiener.Necessity

namespace Wiener.LocalEnergy.Weak.Trace
open Evolution Wiener.Replacement

/-- A compact AE spatial support persists at every closed energy slice. -/
private theorem HPath.support_of_ae
    {n : ℕ} {A S : Set (PParabolic.Space n)} {b T : ℝ}
    (hbt : b < T) (hS : MeasurableSet S) (P : PParabolic.FunctionSpaces.Evolution.HPath A b T)
    (hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure A,
      x ∉ S → P.interior t x = 0) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure A, x ∉ S → P t x = 0 := by
  have hm : (PParabolic.FunctionSpaces.spatialMeasure A).restrict Sᶜ = PParabolic.FunctionSpaces.spatialMeasure (A \ S) := by
    rw [PParabolic.FunctionSpaces.spatialMeasure,Measure.restrict_restrict hS.compl]
    congr 1
    ext x
    simp only [mem_inter_iff,mem_compl_iff,Set.mem_sdiff]
    tauto
  let Q := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath (show A \ S ⊆ A from sdiff_subset) P
  have hQraw : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (Q.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (A \ S)] fun _ => 0 := by
    filter_upwards [hs] with t ht
    have htS : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (A \ S), P.interior t x = 0 := by
      rw [← hm]
      exact (ae_restrict_iff' hS.compl).mpr ht
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae sdiff_subset (P.interior t)).trans htS
  have hzero : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((0 : PParabolic.FunctionSpaces.Evolution.HPath (A \ S) b T).interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (A \ S)]
        fun _ => 0 := Eventually.of_forall fun _ => Lp.coeFn_zero ℝ 2 _
  have hQeq : Q = 0 := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.paths_eq_of_raw (R := fun _ : PParabolic.Space n × ℝ => 0) hbt Q 0 hQraw hzero
  intro t
  have hzt : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (A \ S), P t x = 0 := by
    have he : PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue (show A \ S ⊆ A from sdiff_subset) (P t) = 0 :=
      congrArg (fun q : PParabolic.FunctionSpaces.Evolution.HPath (A \ S) b T => q t) hQeq
    filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae (show A \ S ⊆ A from sdiff_subset) (P t),
      Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure (A \ S))] with x hx hz
    rw [he] at hx
    exact hx.symm.trans hz
  apply (ae_restrict_iff' hS.compl).mp
  rw [hm]
  exact hzt

/-- Localizing the original whole-space solution retains its finite-propagation
collar. Compact support gives the actual zero-lateral witness, and continuity
turns the original zero-before-b condition into the initial energy datum. -/
private theorem localize_whole_space_forced_solution_with_collar
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hE : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Set.univ U G)
    (he : ∀ b T : ℝ, PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b T U f G)
    (hfm : Measurable f) (M : ℝ) (hfM : ∀ᵐ y ∂(volume.prod volume), ‖f y‖ ≤ M)
    (P : C(ℝ, PParabolic.FunctionSpaces.ValueLp (Set.univ : Set (PParabolic.Space n))))
    (hP : ∀ᵐ t ∂volume,
      (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure Set.univ] fun x => U (x,t))
    {b c : ℝ} (hbc : b < c) (hzero : ∀ t < b, P t = 0)
    (S : Set (PParabolic.Space n)) (hS : IsCompact S)
    (hs : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b c, y.1 ∉ S → U y = 0)
    (R : ℝ) (hSR : S ⊆ PParabolic.euclideanBall R) :
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (R+1)) (PParabolic.Analysis.isBounded_euclideanBall (R+1))
      hp hbc 0 (fun x t _ => f (x,t.val))
      (PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.wholeSpaceRestrictPath P (PParabolic.euclideanBall (R+1)) b c) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (R+1)),
      R ≤ PParabolic.spatialLength x → PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.wholeSpaceRestrictPath P (PParabolic.euclideanBall (R+1)) b c t x = 0) := by
  let A : Set (PParabolic.Space n) := PParabolic.euclideanBall (R+1)
  let Q := PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.wholeSpaceRestrictPath P A b c
  obtain ⟨z,d,hfull,heq,_hgrad⟩ := PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.localize_whole_space_forced_energy_path hn p hp U f G
    hE he hfm M hfM P hP A (PParabolic.Analysis.isOpen_euclideanBall (R+1))
      (PParabolic.Analysis.isBounded_euclideanBall (R+1)).isCompact_closure b c hbc
  have hSsub : S ⊆ A := by
    intro x hx
    have hh := hSR hx
    change PParabolic.spatialLength x < R at hh
    change PParabolic.spatialLength x < R+1
    linarith
  have hsA : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure A,
      x ∉ S → Q.interior t x = 0 := by
    have hsRaw : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure A b c, y.1 ∉ S → U y = 0 :=
      ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_univ A) (Subset.rfl)) hs
    have hst := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr hsRaw)
    filter_upwards [PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.wholeSpaceRestrictPath_raw U P hP A b c,hst] with t ht hts
    filter_upwards [ht,hts] with x hx hxs
    exact fun hh => hx.trans (hxs hh)
  obtain ⟨w,hw,_hwz⟩ := IsFullEnergyWitness.toEvolutionWitness_of_compact_support hp hfull heq S hS hSsub hsA
  have hPb : P b = 0 := by
    have hclosed : IsClosed {t : ℝ | P t = 0} := isClosed_eq P.continuous continuous_const
    have hcl : closure (Iio b) ⊆ {t : ℝ | P t = 0} := closure_minimal hzero hclosed
    exact hcl (by simpa only [closure_Iio,mem_Iic] using (le_refl b))
  refine ⟨⟨?_,w,d,hw⟩,?_⟩
  · change PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue (subset_univ A) (P b) = 0
    rw [hPb,map_zero]
  · have hclosedSupport := HPath.support_of_ae hbc hS.isClosed.measurableSet Q hsA
    intro t
    filter_upwards [hclosedSupport t] with x hx hRx
    apply hx
    intro hxs
    have hsmall := hSR hxs
    exact (not_lt_of_ge hRx) hsmall

end Wiener.LocalEnergy.Weak.Trace

namespace Wiener.Necessity
open Wiener.Evolution Wiener.Replacement Wiener.LocalEnergy.Weak
open Wiener.LocalEnergy.Weak.Trace

/-- The literal source restriction ignores the part of K off the source support. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity_inter_tsupport {n : ℕ}
    (K : Set (PParabolic.Space n × ℝ)) (f : PParabolic.Space n × ℝ → ℝ) :
    PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity (K ∩ tsupport f) f = PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f := by
  funext y
  by_cases hK : y ∈ K
  · by_cases hf : y ∈ tsupport f
    · simp [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity,hK,hf]
    · simp [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity,hK,hf,image_eq_zero_of_notMem_tsupport hf]
  · simp [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity,hK]

/-- Choose one ball containing the compact source and any prescribed compact
finite-propagation support, construct the compatible literal-source zero-data
solution family, and compare it with the original whole-space energy solution
at every horizon. -/
private theorem whole_space_original_source_family
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {b c : ℝ} (hbc : b < c)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hE : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Set.univ U G)
    (he : ∀ b T : ℝ, PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b T U f G)
    (hfm : Measurable f) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ᵐ y ∂(volume.prod volume), 0 ≤ f y ∧ f y ≤ M)
    (hft : tsupport f ⊆ Set.univ ×ˢ Ioo b c)
    (P : C(ℝ, PParabolic.FunctionSpaces.ValueLp (Set.univ : Set (PParabolic.Space n))))
    (hP : ∀ᵐ t ∂volume,
      (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure Set.univ] fun x => U (x,t))
    (a : ℝ) (hU : ∀ᵐ y ∂(volume.prod volume), 0 ≤ U y ∧ U y ≤ a)
    (S : Set (PParabolic.Space n)) (hS : IsCompact S) :
    ∃ R : ℝ, 0 < R ∧ S ⊆ PParabolic.euclideanBall R ∧
      K ∩ tsupport f ⊆ PParabolic.euclideanBall R ×ˢ Ioo b c ∧
    ∃ bK : ℝ, b < bK ∧ bK < c ∧
    ∃ vS : ∀ T : ℝ, c < T → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
      (∀ T hT, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp (hbc.trans hT) 0
        (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) (vS T hT)) ∧
      (∀ T₁ hT₁ T₂ hT₂ (t : ℝ) (htb : b ≤ t) (ht₁ : t ≤ T₁) (ht₂ : t ≤ T₂),
        vS T₁ hT₁ ⟨t,htb,ht₁⟩ = vS T₂ hT₂ ⟨t,htb,ht₂⟩) ∧
      (∃ v : ∀ t : ℝ, b ≤ t → PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R),
        (∀ T hT, (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => v t.val t.property.1) = vS T hT) ∧
        (∀ t hbt, t < bK → v t hbt = 0)) ∧
      (∀ T hT, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        0 ≤ vS T hT t x ∧ vS T hT t x ≤ P t.val x ∧ P t.val x ≤ a) ∧
      (∀ x : PParabolic.Space n, ∀ t : ℝ, c ≤ t → PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t) = 0) ∧
      ((∀ t < b, P t = 0) →
        (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b c, y.1 ∉ S → U y = 0) →
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (R+1)) (PParabolic.Analysis.isBounded_euclideanBall (R+1))
          hp hbc 0 (fun x t _ => f (x,t.val))
          (PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.wholeSpaceRestrictPath P (PParabolic.euclideanBall (R+1)) b c) ∧
        ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (R+1)),
          R ≤ PParabolic.spatialLength x → PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.wholeSpaceRestrictPath P (PParabolic.euclideanBall (R+1)) b c t x = 0) := by
  classical
  let L := K ∩ tsupport f
  have hL : IsCompact L := hK.inter_right (isClosed_tsupport f)
  let C := S ∪ Prod.fst '' L
  have hC : IsCompact C := hS.union (hL.image continuous_fst)
  obtain ⟨B,hB⟩ := (hC.image (PParabolic.HilbertVec.ofVecL n).continuous).isBounded.subset_closedBall
    (0 : PParabolic.HilbertVec n)
  let R : ℝ := max B 0 + 1
  have hR : 0 < R := by dsimp [R]; linarith [le_max_right B 0]
  have hCR : C ⊆ PParabolic.euclideanBall R := by
    intro x hx
    have hv := hB ⟨x,hx,rfl⟩
    have hl : PParabolic.spatialLength x ≤ B := by
      simpa only [Metric.mem_closedBall,dist_zero_right,PParabolic.Analysis.spatialLength_eq_norm,
        PParabolic.HilbertVec.ofVecL_apply] using hv
    change PParabolic.spatialLength x < R
    dsimp [R]
    exact hl.trans_lt (by linarith [le_max_left B 0])
  have hSR : S ⊆ PParabolic.euclideanBall R := fun _ hx => hCR (Or.inl hx)
  have hLt : ∀ y ∈ L, b < y.2 ∧ y.2 < c := fun _ hy => (hft hy.2).2
  have hLx : L ⊆ {y | y.1 ∈ PParabolic.euclideanBall R} := fun y hy =>
    hCR (Or.inr ⟨y,hy,rfl⟩)
  have hRcl : closure (PParabolic.euclideanBall (n := n) R) ⊆ PParabolic.euclideanBall (n := n) (R+1) := by
    have hlenc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
    have hcl : closure (PParabolic.euclideanBall (n := n) R) ⊆ {x | PParabolic.spatialLength x ≤ R} :=
      closure_minimal (fun _ hx => (show PParabolic.spatialLength _ < R from hx).le)
        (isClosed_Iic.preimage hlenc)
    intro x hx
    change PParabolic.spatialLength x < R+1
    have hh := hcl hx
    change PParabolic.spatialLength x ≤ R at hh
    linarith
  have hfouter : ∀ᵐ y ∂(volume.prod volume),
      y ∈ PParabolic.euclideanBall (R+1) ×ˢ Ioo (b-1) (c+1) → 0 ≤ f y ∧ f y ≤ M :=
    hf.mono fun _ hy _ => hy
  obtain ⟨bK,hbbK,hbKc,_hmargin,vS,hfamily,_henergy,hcompat,hcommon⟩ :=
    PParabolic.Capacity.Internal.Necessity.exists_common_source_path n hn p hp (R+1) R (b-1) b c (c+1) M hR hRcl
      (by linarith) hbc (by linarith) hM L hL
      (fun y hy => ⟨hLx hy,(hLt y hy).1,(hLt y hy).2⟩) f hfm hfouter
  have hden : PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity L f = PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f :=
    PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity_inter_tsupport K f
  refine ⟨R,hR,hSR,(fun y hy => ⟨hLx hy,hLt y hy⟩),bK,hbbK,hbKc,vS,?_,hcompat,hcommon,?_,?_,?_⟩
  · intro T hT
    simpa only [hden] using (hfamily T hT).2
  · intro T hT
    obtain ⟨v,hv,_hpost,hcmp⟩ := original_whole_space_source_comparison_on_ball hn p hp hbc R hR
      L hL hLt hLx U f G hE he hfm M hM hf P hP a hU T hT
    have hvEq : vS T hT = v := (hfamily T hT).2.eq hp (hbc.trans hT) (hfamily T hT).1 hv
    simpa only [hvEq] using hcmp
  · intro x t hct
    rw [← hden]
    by_cases hm : (x,t) ∈ L
    · exact (not_lt_of_ge hct (hLt (x,t) hm).2).elim
    · simp [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity,hm]
  · intro hzero hs
    have hfNorm : ∀ᵐ y ∂(volume.prod volume), ‖f y‖ ≤ M := by
      filter_upwards [hf] with y hy
      exact abs_le.mpr ⟨by linarith [hy.1],hy.2⟩
    exact localize_whole_space_forced_solution_with_collar hn p hp U f G hE he hfm M hfNorm
      P hP hbc hzero S hS hs R hSR

end Wiener.Necessity

namespace Wiener.Necessity
open Wiener.Evolution Wiener.Replacement Wiener.LocalEnergy.Weak
open Wiener.LocalEnergy.Weak.Trace

/-- Compact forcing supplies a time window strictly before its support and
before any prescribed initial zero-data time. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compact_source_time_window {n : ℕ} (f : PParabolic.Space n × ℝ → ℝ)
    (hf : HasCompactSupport f) (b₀ : ℝ) :
    ∃ b c : ℝ, b < b₀ ∧ b < c ∧ tsupport f ⊆ Set.univ ×ˢ Ioo b c := by
  obtain ⟨B,hB⟩ := (hf.isCompact.image continuous_snd).isBounded.subset_closedBall (0 : ℝ)
  let q := |B| + |b₀| + 1
  have hq : 0 < q := by dsimp [q]; positivity
  refine ⟨-q,q,?_,by linarith,?_⟩
  · dsimp [q]
    linarith [neg_abs_le b₀,abs_nonneg B]
  · intro y hy
    have ht : |y.2| ≤ B := by
      simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using hB ⟨y,hy,rfl⟩
    refine ⟨mem_univ _,?_,?_⟩
    · dsimp [q]
      linarith [neg_abs_le y.2,le_abs_self B,abs_nonneg b₀]
    · dsimp [q]
      linarith [le_abs_self y.2,le_abs_self B,abs_nonneg b₀]

/-- For compact forcing, the source intersection, ball, solution paths, and
comparisons are constructed for all times. Any prescribed compact propagation
support is included in the selected ball. -/
private theorem whole_space_compact_source_original_data
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hE : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Set.univ U G)
    (he : ∀ b T : ℝ, PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b T U f G)
    (hfm : Measurable f) (hfc : HasCompactSupport f)
    (hf : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ y ∂(volume.prod volume), 0 ≤ f y ∧ f y ≤ M)
    (P : C(ℝ, PParabolic.FunctionSpaces.ValueLp (Set.univ : Set (PParabolic.Space n))))
    (hP : ∀ᵐ t ∂volume,
      (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure Set.univ] fun x => U (x,t))
    (b₀ : ℝ) (hzero : ∀ t < b₀, P t = 0)
    (a : ℝ) (hU : ∀ᵐ y ∂(volume.prod volume), 0 ≤ U y ∧ U y ≤ a)
    (S : Set (PParabolic.Space n)) (hS : IsCompact S) :
    ∃ (b c : ℝ) (hbc : b < c), b < b₀ ∧ P b = 0 ∧
      tsupport f ⊆ Set.univ ×ˢ Ioo b c ∧
    ∃ R : ℝ, 0 < R ∧ S ⊆ PParabolic.euclideanBall R ∧
      K ∩ tsupport f ⊆ PParabolic.euclideanBall R ×ˢ Ioo b c ∧
    ∃ bK : ℝ, b < bK ∧ bK < c ∧
    ∃ vS : ∀ T : ℝ, c < T → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
      (∀ T hT, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp (hbc.trans hT) 0
        (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) (vS T hT)) ∧
      (∀ T₁ hT₁ T₂ hT₂ (t : ℝ) (htb : b ≤ t) (ht₁ : t ≤ T₁) (ht₂ : t ≤ T₂),
        vS T₁ hT₁ ⟨t,htb,ht₁⟩ = vS T₂ hT₂ ⟨t,htb,ht₂⟩) ∧
      (∃ v : ∀ t : ℝ, b ≤ t → PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R),
        (∀ T hT, (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => v t.val t.property.1) = vS T hT) ∧
        (∀ t hbt, t < bK → v t hbt = 0)) ∧
      (∀ T hT, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        0 ≤ vS T hT t x ∧ vS T hT t x ≤ P t.val x ∧ P t.val x ≤ a) ∧
      (∀ x : PParabolic.Space n, ∀ t : ℝ, c ≤ t → PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t) = 0) ∧
      ((∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b c, y.1 ∉ S → U y = 0) →
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (R+1)) (PParabolic.Analysis.isBounded_euclideanBall (R+1))
          hp hbc 0 (fun x t _ => f (x,t.val))
          (PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.wholeSpaceRestrictPath P (PParabolic.euclideanBall (R+1)) b c) ∧
        ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (R+1)),
          R ≤ PParabolic.spatialLength x → PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.wholeSpaceRestrictPath P (PParabolic.euclideanBall (R+1)) b c t x = 0) := by
  obtain ⟨M,hM,hfM⟩ := hf
  obtain ⟨b,c,hbb₀,hbc,hft⟩ := PParabolic.Capacity.Internal.Necessity.compact_source_time_window f hfc b₀
  obtain ⟨R,hR,hSR,hLR,bK,hbbK,hbKc,vS,hsol,hcompat,hcommon,hcmp,hpost,hcollar⟩ :=
    whole_space_original_source_family hn p hp hbc K hK U f G hE he hfm M hM hfM
      hft P hP a hU S hS
  refine ⟨b,c,hbc,hbb₀,hzero b hbb₀,hft,R,hR,hSR,hLR,bK,hbbK,hbKc,
    vS,hsol,hcompat,hcommon,hcmp,hpost,?_⟩
  exact hcollar (fun t ht => hzero t (ht.trans hbb₀))

end Wiener.Necessity

namespace Wiener.Evolution
open Wiener.LocalEnergy.Weak.Trace

/-- Restrict the original evolution witness to an arbitrary contained window. -/
theorem _root_.PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness.restrictWindow
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b₀ T₀ b T : ℝ}
    {hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val}
    {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b₀ T₀ → ℝ → ℝ} {P : PParabolic.FunctionSpaces.Evolution.HPath D b₀ T₀}
    {z : PParabolic.FunctionSpaces.Evolution.Time b₀ T₀ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d : PParabolic.FunctionSpaces.Evolution.Time b₀ T₀ → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (h : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g P z d) (hbb : b₀ ≤ b) (hTT : T ≤ T₀) :
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp
      (fun x t s => g x (PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hbb hTT t) s) (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P hbb hTT)
      (fun t => z (PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hbb hTT t))
      (fun t => d (PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hbb hTT t)) := by
  refine ⟨PParabolic.Capacity.Internal.Evolution.memLp_timeWindowInclusion hbb hTT h.1,PParabolic.Capacity.Internal.Evolution.memLp_timeWindowInclusion hbb hTT h.2.1,
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.quasiMeasurePreserving_timeWindowInclusion hbb hTT).ae h.2.2.1,?_,
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.quasiMeasurePreserving_timeWindowInclusion hbb hTT).ae h.2.2.2.2⟩
  exact ((h.toFullEnergyWitness hp).restrictWindow hbb hTT).2.2.2

/-- Once the literal density vanishes, the same solution continues homogeneously
from its energy value at the last source time. -/
theorem _root_.PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.homogeneous_continuation
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b c T : ℝ}
    {hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val} {hbt : b < T}
    (hbc : b ≤ c) (hcT : c < T) {F : PParabolic.Space n × ℝ → ℝ}
    {u₀ : PParabolic.FunctionSpaces.ValueLp D} {P : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    (h : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt u₀ (fun x t _ => F (x,t.val)) P)
    (hz : ∀ x t, c ≤ t → F (x,t) = 0) :
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hcT
      (P ⟨c,hbc,hcT.le⟩) (fun _ _ _ => 0) (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P hbc le_rfl) := by
  obtain ⟨_hi,z,d,hw⟩ := h
  have hwin := hw.restrictWindow hbc (le_refl T)
  have hg : (fun (x : PParabolic.Space n) (t : PParabolic.FunctionSpaces.Evolution.Time c T) (_s : ℝ) =>
      F (x,(PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hbc (le_refl T) t).val)) = (fun _ _ _ => 0) := by
    funext x t s
    exact hz x t.val t.property.1.le
  refine ⟨rfl,(fun t => z (PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hbc (le_refl T) t)),
    (fun t => d (PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hbc (le_refl T) t)),?_⟩
  simpa only [hg] using hwin

end Wiener.Evolution



namespace Wiener.LocalEnergy.Weak.Trace
open Evolution

/-- The original whole-space path restricts to a solution on the selected ball,
with zero lateral data outside its compact propagation set. -/
private theorem localize_whole_space_solution_on_support_ball
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hE : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Set.univ U G)
    (he : ∀ b T : ℝ, PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b T U f G)
    (hfm : Measurable f) (M : ℝ) (hfM : ∀ᵐ y ∂(volume.prod volume), ‖f y‖ ≤ M)
    (P : C(ℝ, PParabolic.FunctionSpaces.ValueLp (Set.univ : Set (PParabolic.Space n))))
    (hP : ∀ᵐ t ∂volume, (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure Set.univ] fun x => U (x,t))
    {b c : ℝ} (hbc : b < c) (hzero : ∀ t < b, P t = 0)
    (S : Set (PParabolic.Space n)) (hS : IsCompact S)
    (hs : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b c, y.1 ∉ S → U y = 0)
    (R : ℝ) (hSR : S ⊆ PParabolic.euclideanBall R) :
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      hp hbc 0 (fun x t _ => f (x,t.val))
      (PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.wholeSpaceRestrictPath P (PParabolic.euclideanBall R) b c) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      x ∉ S → PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.wholeSpaceRestrictPath P (PParabolic.euclideanBall R) b c t x = 0) := by
  let A : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let Q := PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.wholeSpaceRestrictPath P A b c
  obtain ⟨z,d,hfull,heq,_hgrad⟩ := PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.localize_whole_space_forced_energy_path hn p hp U f G
    hE he hfm M hfM P hP A (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R).isCompact_closure b c hbc
  have hsA : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure A,
      x ∉ S → Q.interior t x = 0 := by
    have hsRaw : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure A b c, y.1 ∉ S → U y = 0 :=
      ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_univ A) (Subset.rfl)) hs
    have hst := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr hsRaw)
    filter_upwards [PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.wholeSpaceRestrictPath_raw U P hP A b c,hst] with t ht hts
    filter_upwards [ht,hts] with x hx hxs
    exact fun hh => hx.trans (hxs hh)
  obtain ⟨w,hw,_hwz⟩ := IsFullEnergyWitness.toEvolutionWitness_of_compact_support
    hp hfull heq S hS hSR hsA
  have hPb : P b = 0 := by
    have hclosed : IsClosed {t : ℝ | P t = 0} := isClosed_eq P.continuous continuous_const
    have hcl : closure (Iio b) ⊆ {t : ℝ | P t = 0} := closure_minimal hzero hclosed
    exact hcl (by simpa only [closure_Iio,mem_Iic] using (le_refl b))
  refine ⟨⟨?_,w,d,hw⟩,HPath.support_of_ae hbc hS.isClosed.measurableSet Q hsA⟩
  change PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue (subset_univ A) (P b) = 0
  rw [hPb,map_zero]

end Wiener.LocalEnergy.Weak.Trace

namespace Wiener.Necessity
open Wiener.Evolution Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Weak.Trace

/-- Whole-space evolution and source-restriction comparisons with the original
finite-propagation support. The ball energy data and zero collar are outputs;
the restricted-source solution retains its forcing and full continuation. -/
private theorem whole_space_source_restriction_use_sites
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {b c : ℝ} (hbc : b < c)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hE : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Set.univ U G)
    (he : ∀ b T : ℝ, PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b T U f G)
    (hfm : Measurable f) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ᵐ y ∂(volume.prod volume), 0 ≤ f y ∧ f y ≤ M)
    (hft : tsupport f ⊆ Set.univ ×ˢ Ioo b c)
    (P : C(ℝ, PParabolic.FunctionSpaces.ValueLp (Set.univ : Set (PParabolic.Space n))))
    (hP : ∀ᵐ t ∂volume, (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure Set.univ] fun x => U (x,t))
    (hzero : ∀ t < b, P t = 0)
    (a : ℝ) (hU : ∀ᵐ y ∂(volume.prod volume), 0 ≤ U y ∧ U y ≤ a)
    (S : Set (PParabolic.Space n)) (hS : IsCompact S)
    (hs : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b c, y.1 ∉ S → U y = 0) :
    ∃ R : ℝ, 0 < R ∧ S ⊆ PParabolic.euclideanBall R ∧
      K ∩ tsupport f ⊆ PParabolic.euclideanBall R ×ˢ Ioo b c ∧
    ∃ bK : ℝ, b < bK ∧ bK < c ∧
    ∃ vS : ∀ T : ℝ, c < T → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
      (∀ T hT, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp (hbc.trans hT) 0
        (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) (vS T hT)) ∧
      (∀ T₁ hT₁ T₂ hT₂ (t : ℝ) (htb : b ≤ t) (ht₁ : t ≤ T₁) (ht₂ : t ≤ T₂),
        vS T₁ hT₁ ⟨t,htb,ht₁⟩ = vS T₂ hT₂ ⟨t,htb,ht₂⟩) ∧
      (∃ v : ∀ t : ℝ, b ≤ t → PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R),
        (∀ T hT, (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => v t.val t.property.1) = vS T hT) ∧
        (∀ t hbt, t < bK → v t hbt = 0)) ∧
      (∀ T hT, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        0 ≤ vS T hT t x ∧ vS T hT t x ≤ P t.val x ∧ P t.val x ≤ a) ∧
      (∀ T hT, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hp hT (vS T hT ⟨c,hbc.le,hT.le⟩) (fun _ _ _ => 0)
        (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath (vS T hT) hbc.le le_rfl)) ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hp hbc 0 (fun x t _ => f (x,t.val))
        (PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.wholeSpaceRestrictPath P (PParabolic.euclideanBall R) b c) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        x ∉ S → PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.wholeSpaceRestrictPath P (PParabolic.euclideanBall R) b c t x = 0) := by
  obtain ⟨R,hR,hSR,hLR,bK,hbbK,hbKc,vS,hsol,hcompat,hcommon,hcmp,hpost,_hcollar⟩ :=
    whole_space_original_source_family hn p hp hbc K hK U f G hE he hfm M hM hf hft
      P hP a hU S hS
  have hfNorm : ∀ᵐ y ∂(volume.prod volume), ‖f y‖ ≤ M := by
    filter_upwards [hf] with y hy
    exact abs_le.mpr ⟨by linarith [hy.1],hy.2⟩
  have hcoll := localize_whole_space_solution_on_support_ball hn p hp U f G hE he hfm M hfNorm
    P hP hbc hzero S hS hs R hSR
  refine ⟨R,hR,hSR,hLR,bK,hbbK,hbKc,vS,hsol,hcompat,hcommon,hcmp,?_,hcoll.1,hcoll.2⟩
  intro T hT
  exact (hsol T hT).homogeneous_continuation hbc.le hT hpost

end Wiener.Necessity

open PParabolic

/-- (manuscript, `def:weak-solutions`, `lem:forced-waiting`):
transfer the literal forced equation and local energy across cylinder-a.e.
changes of value and source while retaining the same gradient. -/
theorem _root_.PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation.congr_ae_value_source_and_energy
    {n : ℕ} {p : Exponent} {D : Set (Space n)} {b T : ℝ}
    (_hD : IsOpen D) (_hbt : b < T)
    {U V f g : Space n × ℝ → ℝ}
    {G : Space n × ℝ → HilbertVec n}
    (hEnergy : Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D b T U G)
    (hRaw : Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p D b T U f G)
    (hUV : U =ᵐ[Equation.LocalEnergy.Weak.cylinderMeasure D b T] V)
    (hfg : f =ᵐ[Equation.LocalEnergy.Weak.cylinderMeasure D b T] g) :
    Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p D b T V g G ∧
      Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D b T V G := by
  refine ⟨?_, hEnergy.congr_ae hUV Filter.EventuallyEq.rfl⟩
  intro φ
  have hweak :
      (fun y => Equation.LocalEnergy.Weak.weakIntegrand p V G φ y) =ᵐ[
        Equation.LocalEnergy.Weak.cylinderMeasure D b T]
      (fun y => Equation.LocalEnergy.Weak.weakIntegrand p U G φ y) := by
    filter_upwards [hUV] with y hy
    simp only [Equation.LocalEnergy.Weak.weakIntegrand, hy]
  have hforcing :
      (fun y => f y * φ.val y) =ᵐ[
        Equation.LocalEnergy.Weak.cylinderMeasure D b T]
      (fun y => g y * φ.val y) := by
    filter_upwards [hfg] with y hy
    simp only [hy]
  calc
    (∫ y, Equation.LocalEnergy.Weak.weakIntegrand p V G φ y
        ∂Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      ∫ y, Equation.LocalEnergy.Weak.weakIntegrand p U G φ y
        ∂Equation.LocalEnergy.Weak.cylinderMeasure D b T :=
          integral_congr_ae hweak
    _ = ∫ y, f y * φ.val y ∂Equation.LocalEnergy.Weak.cylinderMeasure D b T :=
          hRaw φ
    _ = ∫ y, g y * φ.val y ∂Equation.LocalEnergy.Weak.cylinderMeasure D b T :=
          integral_congr_ae hforcing

