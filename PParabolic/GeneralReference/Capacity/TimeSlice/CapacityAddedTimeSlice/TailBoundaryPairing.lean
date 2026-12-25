/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Existence.Evolution.HomogeneousSemigroup

import PParabolic.Supersolutions.Continuation.ZeroPastPasting
import PParabolic.FunctionSpaces.Sobolev.Dirichlet.SobolevZeroViews

/-! # Tail boundary pairing

Proof-specific canonical old-potential and homogeneous-future pasting for the
capacity added-time-slice argument.
-/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.CapacityAddedTimeSlice

/-- (arXiv:2610.26466v1, `lem:capacity-time-slice`): zero-pad the given homogeneous tail through
its initial time and record the resulting signed boundary identity. -/
theorem canonical_glue_tail_boundary {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b T c a : ℝ} (hbT : b < T) (hc : T < c)
    (d : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hd0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier, 0 ≤ d x)
    (Vd : PParabolic.Space n × ℝ → ℝ)
    (Kd : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (Qd : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1)
    (hQd : ∀ᵐ t ∂volume.restrict (Set.Ioi T),
      ((Qd t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => Kd (x,t))
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier T c Vd Kd)
    (hsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure T c,
      (fun x => Vd (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        (PParabolic.Equation.Evolution.homogeneousPath hn p hp D T d c hc).interior t)
    (heq : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
        (D.carrier ×ˢ Set.Ioo T c),
      (∫ z in D.carrier ×ˢ Set.Ioo T c,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Vd Kd φ.val z) = 0)
    (hbound : ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Set.Ioo T c),
      0 ≤ Vd z ∧ Vd z ≤ a) :
    let Jd : PParabolic.Space n × ℝ → ℝ :=
      {z | T < z.2}.indicator Vd
    let Ld : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
      {z | T < z.2}.indicator Kd
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b c Jd Ld ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule
          (D.carrier ×ˢ Set.Ioo b c),
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Jd Ld φ.val)
          (volume.restrict (D.carrier ×ˢ Set.Ioo b c)) ∧
        (∫ z in D.carrier ×ˢ Set.Ioo b c,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p Jd Ld φ.val z) =
          ∫ x, d x * φ.val (x,T) ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier := by
  classical
  let P := PParabolic.Equation.Evolution.homogeneousPath hn p hp D T d c hc
  let Z : PParabolic.FunctionSpaces.Evolution.Time T c →
      PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1 :=
    fun t => PParabolic.SobolevZero.Internal.dirichletSpaceEquiv hn p
      D.geometry.1 D.geometry.2.2.1 (Qd t.val)
  have hpath := (PParabolic.Equation.Evolution.homogeneousPath_spec
    hn p hp D T d c hc).1
  have hPg : P (PParabolic.FunctionSpaces.Evolution.initialTime hc) = d := by
    dsimp [P]
    exact hpath.1
  have hQreal : ∀ᵐ t ∂volume.restrict (Set.Ioo T c),
      ((Qd t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => Kd (x,t) := by
    apply ae_mono (Measure.restrict_mono_set volume Set.Ioo_subset_Ioi_self)
    exact hQd
  have hQtime :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff).2 hQreal
  have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure T c,
      (fun x => Vd (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          (P.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => Kd (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          (Z t).gradientLp := by
    filter_upwards [hsec, hQtime] with t hvalue hgradient
    refine ⟨hvalue, ?_⟩
    simpa [Z, PParabolic.FunctionSpaces.DirichletSpace.gradientLp] using
      hgradient.symm
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      D.carrier T c = volume.restrict (D.carrier ×ˢ Set.Ioo T c) := by
    change (volume.restrict D.carrier).prod (volume.restrict (Set.Ioo T c)) = _
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hbound' : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      D.carrier T c, 0 ≤ Vd z ∧ Vd z ≤ a := by
    rw [hμ]
    exact hbound
  have hlocal : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution
      p D.carrier T c Vd Kd := by
    refine ⟨PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toLocalEnergy hE,
      ?_⟩
    intro φ
    rw [hμ]
    exact heq φ
  have hfuture : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn
        p D.carrier T c Vd Kd ∧
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution
        p D.carrier T c Vd Kd ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure T c,
        (fun x => Vd (x,t.val)) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure D.carrier]
            (P.interior t : PParabolic.Space n → ℝ) ∧
          (fun x => Kd (x,t.val)) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure D.carrier]
            (Z t).gradientLp) ∧
      (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
          D.carrier T c, 0 ≤ Vd z ∧ Vd z ≤ a) :=
    ⟨hE, hlocal, hsections, hbound'⟩
  have hjump := PParabolic.Supersolutions.isWeakSupersolution_zero_before_trace
    hn p D hbT hc d P hPg hd0 Z a Vd Kd hfuture
  dsimp
  refine ⟨hjump.1, ?_⟩
  intro φ
  exact hjump.2.2 φ


end PParabolic.Internal.TierC.CapacityAddedTimeSlice
