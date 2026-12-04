/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.FunctionSpaces.API.DirichletValueEmbedding
public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.FunctionSpaces.TimeDependent.EvolutionSpaces
import PParabolic.FunctionSpaces.TimeDependent.TimeReflection
public import PParabolic.Equation.Weak.Testing.GradientProductDuality
public import PParabolic.Equation.Weak.Testing.CappedComparison
import PParabolic.Comparison.Energy.CappedResidual
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
import PParabolic.Regularity.Moser.Cutoff.Measures
import PParabolic.Regularity.Upper.Energy.RawProfiles
import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.OriginalSourceResidual
import PParabolic.Equation.Weak.AveragedResidual.BackwardResidual
import PParabolic.Equation.Weak.Basic.Integrability
import PParabolic.Equation.Weak.Basic.Restriction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Signed-cap comparison for reflected homogeneous replacement data. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.haveILetI false
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace PParabolic.Existence.Internal.Replacement

/-- The affine reflection reverses the time derivative and preserves spatial tests. -/
private theorem backward_energy_order_test_derivatives
    {n : ℕ} {b τ : ℝ} {φ : PParabolic.Space n × ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (q : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (fun y => φ (y.1, b + τ - y.2)) q =
      -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ
        (q.1, b + τ - q.2) ∧
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        (fun y => φ (y.1, b + τ - y.2)) q =
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ
        (q.1, b + τ - q.2) := by
  let J : (PParabolic.Space n × ℝ) ≃L[ℝ] (PParabolic.Space n × ℝ) :=
    (ContinuousLinearEquiv.refl ℝ (PParabolic.Space n)).prodCongr
      (ContinuousLinearEquiv.neg ℝ)
  let e : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
    fun y => J y + (0, b + τ)
  have he : HasFDerivAt e J.toContinuousLinearMap q := by
    simpa only [e] using (J.hasFDerivAt).add_const (0, b + τ)
  have heq (y : PParabolic.Space n × ℝ) : e y = (y.1, b + τ - y.2) := by
    change (y.1, -y.2) + (0, b + τ) = (y.1, b + τ - y.2)
    apply Prod.ext
    · simp
    · simp
      ring
  have hd := ((hφ.differentiable (by simp) (e q)).hasFDerivAt.comp q he).fderiv
  have hfun : (fun y : PParabolic.Space n × ℝ => φ (y.1, b + τ - y.2)) = φ ∘ e := by
    funext y
    change φ (y.1, b + τ - y.2) = φ (e y)
    rw [← heq y]
  constructor
  · change fderiv ℝ (fun y => φ (y.1, b + τ - y.2)) q (0, 1) = _
    rw [hfun, hd, heq]
    change (fderiv ℝ φ (q.1, b + τ - q.2)) (0, -1) = _
    have hv : ((0 : PParabolic.Space n), (-1 : ℝ)) =
        -((0 : PParabolic.Space n), (1 : ℝ)) := by
      ext <;> simp
    rw [hv, map_neg]
    simp only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative]
  · apply PiLp.ext
    intro i
    change fderiv ℝ (fun y => φ (y.1, b + τ - y.2)) q
        (PParabolic.FunctionSpaces.Internal.basisVec i, 0) =
      fderiv ℝ φ (q.1, b + τ - q.2)
        (PParabolic.FunctionSpaces.Internal.basisVec i, 0)
    rw [hfun, hd, heq]
    simp [J]

/-- Compact tests remain compactly supported inside the window after reflection. -/
private theorem backward_energy_order_test_mem
    {n : ℕ} {D : Set (PParabolic.Space n)} {b τ : ℝ}
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo b τ)) :
    (fun y : PParabolic.Space n × ℝ => φ.val (y.1, b + τ - y.2)) ∈
      PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo b τ) := by
  let R : ℝ ≃ₜ ℝ := {
    toEquiv := {
      toFun := fun t => b + τ - t
      invFun := fun t => b + τ - t
      left_inv := by intro t; ring
      right_inv := by intro t; ring }
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  let E := Homeomorph.prodCongr (Homeomorph.refl (PParabolic.Space n)) R
  have hcomp : (fun y : PParabolic.Space n × ℝ => φ.val (y.1, b + τ - y.2)) = φ.val ∘ E := by
    funext y
    rfl
  refine ⟨?_, ?_, ?_⟩
  · exact φ.property.1.comp (by fun_prop)
  · rw [hcomp]
    exact φ.property.2.1.comp_homeomorph E
  · rw [hcomp, tsupport_comp_eq_preimage]
    intro y hy
    have hy' := φ.property.2.2 hy
    change y.1 ∈ D ∧ b < b + τ - y.2 ∧ b + τ - y.2 < τ at hy'
    refine ⟨hy'.1, ?_, ?_⟩ <;> linarith only [hy'.2.1, hy'.2.2]

/-- The ray supersolution sign restricts to any compactly supported test in the selected finite
window. -/
private theorem backward_energy_order_restrict_source_test
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {b τ : ℝ} (U : PParabolic.Space n × ℝ → ℝ)
    (HU : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hU : PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioi b) U HU)
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo b τ))
    (hφ : ∀ y, 0 ≤ φ.val y) :
    0 ≤ ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U HU φ.val y
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b τ := by
  let ψ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioi b) :=
    ⟨φ.val, φ.property.1, φ.property.2.1, fun y hy => by
      have hy' := φ.property.2.2 hy
      exact ⟨hy'.1, hy'.2.1⟩⟩
  have hbig : 0 ≤ ∫ y in D ×ˢ Ioi b,
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U HU φ.val y ∂volume := by
    have h := hU.2 ψ hφ
    change 0 ≤ ∫ y in D ×ˢ Ioi b,
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U HU φ.val y ∂volume at h
    exact h
  have hsmall : (∫ y in D ×ˢ Ioo b τ,
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U HU φ.val y ∂volume) =
      ∫ y in D ×ˢ Ioi b,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U HU φ.val y ∂volume := by
    calc
      _ = ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U HU φ.val y ∂volume :=
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy =>
          PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
            p U HU φ.val (fun hm => hy (φ.property.2.2 hm)))
      _ = ∫ y in D ×ˢ Ioi b,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U HU φ.val y ∂volume :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy =>
          PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
            p U HU φ.val (fun hm => hy (ψ.property.2.2 hm)))).symm
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b τ =
      volume.restrict (D ×ˢ Ioo b τ) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
  rw [hmeasure]
  change 0 ≤ ∫ y in D ×ˢ Ioo b τ,
    PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U HU φ.val y ∂volume
  rw [hsmall]
  exact hbig

/-- The source value minus the backward producer value, reflected onto the literal open time
window. -/
def reflectedValueDifference {n : ℕ} (b τ : ℝ) (hbt : b < τ)
    (U : PParabolic.Space n × ℝ → ℝ)
    (v : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ → ℝ) :
    PParabolic.Space n × ℝ → ℝ :=
  fun y => U (y.1, b + τ - y.2) -
    v (y.1, PParabolic.Equation.Internal.timeSubtypeRepresentative hbt (b + τ - y.2))

/-- The source gradient minus the backward producer gradient, reflected onto the literal open time
window. -/
def reflectedGradientDifference {n : ℕ} (b τ : ℝ) (hbt : b < τ)
    (HU : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (Gv : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.HilbertVec n) :
    PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
  fun y => HU (y.1, b + τ - y.2) -
    Gv (y.1, PParabolic.Equation.Internal.timeSubtypeRepresentative hbt (b + τ - y.2))

/-- The difference of the source and backward physical fluxes, reflected onto the literal open
time window. -/
def reflectedFluxDifference {n : ℕ} (p : PParabolic.Exponent)
    (b τ : ℝ) (hbt : b < τ)
    (HU : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (Gv : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.HilbertVec n) :
    PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
  fun y => PParabolic.Equation.pFlux p (HU (y.1, b + τ - y.2)) -
    PParabolic.Equation.pFlux p
      (Gv (y.1, PParabolic.Equation.Internal.timeSubtypeRepresentative hbt (b + τ - y.2)))

private theorem backward_energy_order_reflection_time_inv
    {b τ : ℝ} (hbt : b < τ) (t : PParabolic.FunctionSpaces.Evolution.Time b τ) :
    PParabolic.Equation.Internal.timeSubtypeRepresentative hbt (b + τ - t.val) =
      PParabolic.FunctionSpaces.Evolution.timeReflectionOpen b τ hbt t := by
  apply Subtype.ext
  have hrt : b + τ - t.val ∈ Ioo b τ := by
    constructor <;> linarith [t.property.1, t.property.2]
  simp [PParabolic.Equation.Internal.timeSubtypeRepresentative, hrt]

/-- For one continued source profile and one actual backward producer tuple, reflect their
difference, establish its signed cap distribution, and retain the nonnegative monotone-flux
pairing for the strict cap mask. -/
theorem backward_energy_order_reflected_cap {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b τ : ℝ} (hbt : b < τ)
    (U : PParabolic.Space n × ℝ → ℝ)
    (HU : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hU : PParabolic.IsWeakSupersolutionWith p
      (D.carrier ×ˢ Ioi b) U HU)
    (hUenergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
      D.carrier b τ U HU)
    (w : ℝ → PParabolic.SobolevZero p D.geometry.1)
    (hw : MemLp w p.q (volume.restrict (Ioi b)))
    (hwvalue : ∀ᵐ t ∂volume.restrict (Ioo b τ),
      ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          fun x => U (x,t))
    (hwgradient : ∀ᵐ t ∂volume.restrict (Ioo b τ),
      ((w t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          fun x => HU (x,t))
    (V : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ)
    (z : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1) p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (v : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ → ℝ)
    (Gv : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.HilbertVec n)
    (hjoint : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives
      hn p D.geometry.1 D.geometry.2.2.1 V (fun t => z t) v Gv)
    (hvMem : MemLp v 2
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ))
    (hGvMem : MemLp Gv p.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ))
    (hshared : (fun t => PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap
        (PParabolic.old_energy_exponent_bridge hn hp2) (z t)) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure b τ] V.interior)
    (heq : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
        (D.carrier ×ˢ Ioo b τ),
      (∫ q, v q * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val
        (q.1,q.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) +
      (∫ q, inner ℝ (PParabolic.Equation.pFlux p (Gv q))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
          (q.1,q.2.val))
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) =
      2 * (∫ q, inner ℝ (PParabolic.Equation.pFlux p
        (HU (q.1,q.2.val)))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
          (q.1,q.2.val))
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ)) :
    let Q := reflectedValueDifference b τ hbt U v
    let GQ := reflectedGradientDifference b τ hbt HU Gv
    let F := reflectedFluxDifference p b τ hbt HU Gv
    PParabolic.Equation.LocalEnergy.Weak.SignedCapDistribution D.carrier b τ 1 Q GQ F
        (fun _ => 0) ∧
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
          D.carrier b τ,
        0 ≤ inner ℝ (F y)
          (if 0 < Q y ∧ Q y < 1 then GQ y else 0)) := by
  classical
  let Q : PParabolic.Space n × ℝ → ℝ :=
    reflectedValueDifference b τ hbt U v
  let GQ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
    reflectedGradientDifference b τ hbt HU Gv
  let F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
    reflectedFluxDifference p b τ hbt HU Gv
  dsimp only
  let μI := PParabolic.FunctionSpaces.Evolution.timeMeasure b τ
  let μD := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let μQ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ
  let r := PParabolic.FunctionSpaces.Evolution.timeReflectionOpen b τ hbt
  let hmI := PParabolic.FunctionSpaces.Evolution.measurePreserving_timeReflectionOpen b τ hbt
  let zDiff : PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1 :=
    fun t => PParabolic.FunctionSpaces.DirichletSpace.fromClass
        (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
        (w (r t).val) - z (r t)
  have hwSubtype : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b τ => w t.val)
      p.q μI := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr
    exact hw.mono_measure (Measure.restrict_mono_set volume (by
      intro t ht
      exact ht.1))
  have hwDirichlet : MemLp
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b τ =>
        PParabolic.FunctionSpaces.DirichletSpace.fromClass
          (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
          (w t.val)) p.q μI := by
    let J := (PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv
      (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)).symm.toContinuousLinearMap
    exact J.comp_memLp' hwSubtype
  have hwDirichletReflected : MemLp
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b τ =>
        PParabolic.FunctionSpaces.DirichletSpace.fromClass
          (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
          (w (r t).val)) p.q μI := by
    exact hwDirichlet.comp_measurePreserving hmI
  have hzReflected : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b τ => z (r t))
      p.q μI := (Lp.memLp z).comp_measurePreserving hmI
  have hzDiff : MemLp zDiff p.q μI := by
    change MemLp
      ((fun t : PParabolic.FunctionSpaces.Evolution.Time b τ =>
        PParabolic.FunctionSpaces.DirichletSpace.fromClass
          (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
          (w (r t).val)) - (fun t => z (r t))) p.q μI
    exact hwDirichletReflected.sub hzReflected
  let zDiffSob : PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.Sobolev p D.geometry.1 := fun t =>
        PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap
          (zDiff t)
  have hzDiffSob : MemLp zDiffSob p.q μI := by
    exact (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap
      (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)).comp_memLp' hzDiff
  obtain ⟨Qcan, GQcan, hQcanEnergy, hQcanSections⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.exists_raw_energy_of_profile
      D.geometry.1 D.geometry.2.2.1 zDiffSob hzDiffSob
  have hUvalueReflected : ∀ᵐ t ∂μI,
      (fun x => U (x, (r t).val)) =ᵐ[μD]
        (PParabolic.FunctionSpaces.DirichletSpace.fromClass
          (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
          (w (r t).val)).scalarLp := by
    have hu := hmI.quasiMeasurePreserving.ae
      (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hwvalue)
    filter_upwards [hu] with t ht
    filter_upwards [ht] with x hx
    exact hx.symm
  have hUgradientReflected : ∀ᵐ t ∂μI,
      (fun x => HU (x, (r t).val)) =ᵐ[μD]
        (PParabolic.FunctionSpaces.DirichletSpace.fromClass
          (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
          (w (r t).val)).gradientLp := by
    have hu := hmI.quasiMeasurePreserving.ae
      (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hwgradient)
    filter_upwards [hu] with t ht
    filter_upwards [ht] with x hx
    exact hx.symm
  let hpE := PParabolic.old_energy_exponent_bridge hn hp2
  have hvvalueReflected : ∀ᵐ t ∂μI,
      (fun x => v (x, r t)) =ᵐ[μD]
        ((z (r t)).scalarLp : PParabolic.Space n → ℝ) := by
    have hj := hmI.quasiMeasurePreserving.ae hjoint.2.2
    have hs := hmI.quasiMeasurePreserving.ae hshared
    filter_upwards [hj, hs] with t hjt hst
    have htoValue :
        ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
          hpE (z (r t))) : PParabolic.Space n → ℝ) =ᵐ[μD]
          ((z (r t)).scalarLp : PParabolic.Space n → ℝ) := by
      exact PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hpE (z (r t))
    have hpath :
        (PParabolic.FunctionSpaces.Evolution.HPath.interior V (r t) :
          PParabolic.Space n → ℝ) =ᵐ[μD]
          ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
            hpE (z (r t))) : PParabolic.Space n → ℝ) := by
      have hfun := congrArg
        (fun a : PParabolic.FunctionSpaces.ValueLp D.carrier =>
          (a : PParabolic.Space n → ℝ)) hst
      exact Eventually.of_forall (fun x => congrFun hfun.symm x)
    filter_upwards [hjt.1, hpath, htoValue] with x hvx hvPath hz
    exact hvx.trans (hvPath.trans hz)
  have hGvgradientReflected : ∀ᵐ t ∂μI,
      (fun x => Gv (x, r t)) =ᵐ[μD] ((z (r t)).gradientLp) := by
    have hj := hmI.quasiMeasurePreserving.ae hjoint.2.2
    filter_upwards [hj] with t ht
    exact ht.2
  have hQcanSection : ∀ᵐ t ∂μI,
      (fun x => Qcan (x, t.val)) =ᵐ[μD] (fun x => Q (x, t.val)) := by
    filter_upwards [hQcanSections, hUvalueReflected, hvvalueReflected] with t hc hu hv
    let u0 := PParabolic.FunctionSpaces.DirichletSpace.fromClass
      (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1) (w (r t).val)
    let z0 := z (r t)
    have hdiffLp : (zDiffSob t).val.fst = u0.scalarLp - z0.scalarLp := by
      simp [zDiffSob, zDiff, u0, z0,
        PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_fst]
    have hdiff := Lp.coeFn_sub u0.scalarLp z0.scalarLp
    have hsource : (fun x => u0.scalarLp x) =ᵐ[μD] fun x => U (x, (r t).val) := by
      simpa only [u0] using hu.symm
    have hbackward : (fun x => z0.scalarLp x) =ᵐ[μD] fun x => v (x, r t) := by
      simpa only [z0] using hv.symm
    have htarget : (fun x => u0.scalarLp x - z0.scalarLp x) =ᵐ[μD]
        (fun x => Q (x,t.val)) := by
      have htime := backward_energy_order_reflection_time_inv hbt t
      filter_upwards [hsource, hbackward] with x hs hvx
      change _ = U (x, b + τ - t.val) - v (x, PParabolic.Equation.Internal.timeSubtypeRepresentative hbt (b + τ - t.val))
      rw [hs, hvx]
      have hr : (r t).val = b + τ - t.val := rfl
      rw [hr]
      rw [htime]
    exact hc.1.trans (hdiff.trans htarget)
  have hGQcanSection : ∀ᵐ t ∂μI,
      (fun x => GQcan (x, t.val)) =ᵐ[μD] (fun x => GQ (x, t.val)) := by
    filter_upwards [hQcanSections, hUgradientReflected, hGvgradientReflected] with t hc hu hv
    let u0 := PParabolic.FunctionSpaces.DirichletSpace.fromClass
      (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1) (w (r t).val)
    let z0 := z (r t)
    have hdiffLp : (zDiffSob t).val.snd = u0.gradientLp - z0.gradientLp := by
      simp [zDiffSob, zDiff, u0, z0,
        PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd]
    have hdiff := Lp.coeFn_sub u0.gradientLp z0.gradientLp
    have hsource : (fun x => u0.gradientLp x) =ᵐ[μD] fun x => HU (x, (r t).val) := by
      simpa only [u0] using hu.symm
    have hbackward : (fun x => z0.gradientLp x) =ᵐ[μD] fun x => Gv (x, r t) := by
      simpa only [z0] using hv.symm
    have htarget : (fun x => u0.gradientLp x - z0.gradientLp x) =ᵐ[μD]
        (fun x => GQ (x,t.val)) := by
      have htime := backward_energy_order_reflection_time_inv hbt t
      filter_upwards [hsource, hbackward] with x hs hvx
      change _ = HU (x, b + τ - t.val) - Gv (x, PParabolic.Equation.Internal.timeSubtypeRepresentative hbt (b + τ - t.val))
      rw [hs, hvx]
      have hr : (r t).val = b + τ - t.val := rfl
      rw [hr]
      rw [htime]
    exact hc.2.trans (hdiff.trans htarget)
  let μraw := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b τ
  let μprod := (volume.restrict D.carrier).prod (volume.restrict (Ioo b τ))
  let ρ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ :=
    fun q => (q.1, r q.2)
  have hρ : MeasurePreserving ρ μQ μQ := by
    change MeasurePreserving ρ (μD.prod μI) (μD.prod μI)
    exact MeasurePreserving.prod (MeasurePreserving.id μD) hmI
  have hRawEq : μraw = volume.restrict (D.carrier ×ˢ Ioo b τ) := by
    simpa only [μraw, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      PParabolic.spaceTimeCylinder] using
      PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict
        D.carrier b τ
  have hRawProduct : μraw =
      (volume.restrict D.carrier).prod (volume.restrict (Ioo b τ)) := by
    calc
      μraw = volume.restrict (D.carrier ×ˢ Ioo b τ) := hRawEq
      _ = _ := by rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hSourceToSub : MeasurePreserving (PParabolic.Equation.Internal.cylinderToTimeSubtypeProduct hbt) μraw μQ := by
    rw [hRawEq]
    exact PParabolic.Equation.Internal.measurePreserving_cylinderToTimeSubtypeProduct hbt
  let mapV := ρ ∘ PParabolic.Equation.Internal.cylinderToTimeSubtypeProduct hbt
  let mapU := PParabolic.Equation.Internal.cylinderProductToSpaceTime ∘ mapV
  have hMapV : MeasurePreserving mapV μraw μQ := by
    exact hρ.comp hSourceToSub
  have hMapU : MeasurePreserving mapU μraw μraw := by
    have hMapU' : MeasurePreserving mapU μraw
        (volume.restrict (D.carrier ×ˢ Ioo b τ)) := by
      dsimp [mapU, mapV]
      exact (PParabolic.Equation.Internal.measurePreserving_cylinderProductToSpaceTime D.carrier b τ).comp hMapV
    simpa only [hRawEq] using hMapU'
  have hUMap : MemLp (fun y => U (mapU y)) p.q μraw :=
    hUenergy.value_memLp.comp_measurePreserving hMapU
  have hvMap : MemLp (fun y => v (mapV y)) 2 μraw :=
    hvMem.comp_measurePreserving hMapV
  have hHUMap : MemLp (fun y => HU (mapU y)) p.q μraw :=
    hUenergy.gradient_memLp.comp_measurePreserving hMapU
  have hGvMap : MemLp (fun y => Gv (mapV y)) p.q μraw :=
    hGvMem.comp_measurePreserving hMapV
  have hQaeStrong : AEStronglyMeasurable Q μraw := by
    have htemp := hUMap.aestronglyMeasurable.sub hvMap.aestronglyMeasurable
    have hEq : Q =ᵐ[μraw] (fun y => U (mapU y) - v (mapV y)) := by
      have hycyl : ∀ᵐ y ∂μraw, y ∈ D.carrier ×ˢ Ioo b τ := by
        rw [hRawEq]
        exact ae_restrict_mem (measurableSet_prod.mpr
          (Or.inl ⟨D.geometry.1.measurableSet, measurableSet_Ioo⟩))
      filter_upwards [hycyl] with y hy
      have ht : y.2 ∈ Ioo b τ := hy.2
      have hti : PParabolic.Equation.Internal.timeSubtypeRepresentative hbt y.2 = ⟨y.2, ht⟩ := by
        simp [PParabolic.Equation.Internal.timeSubtypeRepresentative, ht]
      have htime : PParabolic.Equation.Internal.timeSubtypeRepresentative hbt (b + τ - y.2) =
          PParabolic.FunctionSpaces.Evolution.timeReflectionOpen b τ hbt ⟨y.2, ht⟩ :=
        backward_energy_order_reflection_time_inv hbt ⟨y.2, ht⟩
      have hmapV : mapV y = (y.1, r ⟨y.2, ht⟩) := by
        dsimp [mapV, ρ, PParabolic.Equation.Internal.cylinderToTimeSubtypeProduct]
        rw [hti]
      have hmapU : mapU y = (y.1, b + τ - y.2) := by
        dsimp [mapU, mapV, ρ, PParabolic.Equation.Internal.cylinderProductToSpaceTime, PParabolic.Equation.Internal.cylinderToTimeSubtypeProduct]
        rw [hti]
        rfl
      change U (y.1, b + τ - y.2) -
          v (y.1, PParabolic.Equation.Internal.timeSubtypeRepresentative hbt (b + τ - y.2)) = _
      rw [hmapU, hmapV, htime]
    exact htemp.congr hEq.symm
  have hGQaeStrong : AEStronglyMeasurable GQ μraw := by
    have htemp := hHUMap.aestronglyMeasurable.sub hGvMap.aestronglyMeasurable
    have hEq : GQ =ᵐ[μraw] (fun y => HU (mapU y) - Gv (mapV y)) := by
      have hycyl : ∀ᵐ y ∂μraw, y ∈ D.carrier ×ˢ Ioo b τ := by
        rw [hRawEq]
        exact ae_restrict_mem (measurableSet_prod.mpr
          (Or.inl ⟨D.geometry.1.measurableSet, measurableSet_Ioo⟩))
      filter_upwards [hycyl] with y hy
      have ht : y.2 ∈ Ioo b τ := hy.2
      have hti : PParabolic.Equation.Internal.timeSubtypeRepresentative hbt y.2 = ⟨y.2, ht⟩ := by
        simp [PParabolic.Equation.Internal.timeSubtypeRepresentative, ht]
      have htime : PParabolic.Equation.Internal.timeSubtypeRepresentative hbt (b + τ - y.2) =
          PParabolic.FunctionSpaces.Evolution.timeReflectionOpen b τ hbt ⟨y.2, ht⟩ :=
        backward_energy_order_reflection_time_inv hbt ⟨y.2, ht⟩
      have hmapV : mapV y = (y.1, r ⟨y.2, ht⟩) := by
        dsimp [mapV, ρ, PParabolic.Equation.Internal.cylinderToTimeSubtypeProduct]
        rw [hti]
      have hmapU : mapU y = (y.1, b + τ - y.2) := by
        dsimp [mapU, mapV, ρ, PParabolic.Equation.Internal.cylinderProductToSpaceTime, PParabolic.Equation.Internal.cylinderToTimeSubtypeProduct]
        rw [hti]
        rfl
      change HU (y.1, b + τ - y.2) -
          Gv (y.1, PParabolic.Equation.Internal.timeSubtypeRepresentative hbt (b + τ - y.2)) = _
      rw [hmapU, hmapV, htime]
    exact htemp.congr hEq.symm
  have hQcanAe : Qcan =ᵐ[
      (volume.restrict D.carrier).prod (volume.restrict (Ioo b τ))] Q := by
    apply PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections
    · have hmeasure :
          (volume.restrict D.carrier).prod (volume.restrict (Ioo b τ)) =
            PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b τ := by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
          Measure.prod_restrict, ← Measure.volume_eq_prod]
      rw [hmeasure]
      exact hQcanEnergy.value_memLp.aestronglyMeasurable
    · simpa only [μraw, μprod, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
        Measure.prod_restrict, ← Measure.volume_eq_prod] using hQaeStrong
    · exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp hQcanSection
  have hGQcanAe : GQcan =ᵐ[
      (volume.restrict D.carrier).prod (volume.restrict (Ioo b τ))] GQ := by
    apply PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections
    · have hmeasure :
          (volume.restrict D.carrier).prod (volume.restrict (Ioo b τ)) =
            PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b τ := by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
          Measure.prod_restrict, ← Measure.volume_eq_prod]
      rw [hmeasure]
      exact hQcanEnergy.gradient_memLp.aestronglyMeasurable
    · simpa only [μraw, μprod, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
        Measure.prod_restrict, ← Measure.volume_eq_prod] using hGQaeStrong
    · exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp hGQcanSection
  have hQaeCyl : Qcan =ᵐ[
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b τ] Q := by
    simpa only [μprod, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod] using hQcanAe
  have hGQaeCyl : GQcan =ᵐ[
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b τ] GQ := by
    simpa only [μprod, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod] using hGQcanAe
  have hQenergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
      D.carrier b τ Q GQ :=
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae
      (h := hQcanEnergy) hQaeCyl hGQaeCyl
  let zpos : PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1 :=
    fun t => Classical.choose
      (PParabolic.FunctionSpaces.DirichletSpace.exists_positivePartAt (zDiff t) le_rfl)
  have hzposSpec (t : PParabolic.FunctionSpaces.Evolution.Time b τ) :
      (zpos t).scalarLp =ᵐ[μD]
        (fun x => max ((zDiff t).scalarLp x) 0) ∧
      ((zpos t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μD]
        (fun x => PParabolic.FunctionSpaces.SobolevTruncation.levelGradient 0
          ((zDiff t).scalarLp : PParabolic.Space n → ℝ)
          ((zDiff t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) x) := by
    have hs := Classical.choose_spec
      (PParabolic.FunctionSpaces.DirichletSpace.exists_positivePartAt (zDiff t) le_rfl)
    exact ⟨by simpa only [zpos, sub_zero] using hs.1, by simpa only [zpos] using hs.2.1⟩
  have hQdiffSection : ∀ᵐ t ∂μI,
      (fun x => Q (x,t.val)) =ᵐ[μD] (zDiff t).scalarLp := by
    filter_upwards [hQcanSections, hQcanSection] with t hc hq
    exact hq.symm.trans hc.1
  have hGQdiffSection : ∀ᵐ t ∂μI,
      (fun x => GQ (x,t.val)) =ᵐ[μD] (zDiff t).gradientLp := by
    filter_upwards [hQcanSections, hGQcanSection] with t hc hg
    exact hg.symm.trans hc.2
  have hzposSections : ∀ᵐ t ∂μI,
      ((zpos t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[μD]
          (fun x => max (Q (x,t.val)) 0) ∧
      ((zpos t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μD]
          (fun x => if 0 < Q (x,t.val) then GQ (x,t.val) else 0) := by
    filter_upwards [hQdiffSection, hGQdiffSection] with t hq hg
    have hspec := hzposSpec t
    constructor
    · filter_upwards [hspec.1, hq] with x hz hq
      rw [hz, hq]
    · filter_upwards [hspec.2, hq, hg] with x hz hq hg
      dsimp [PParabolic.FunctionSpaces.SobolevTruncation.levelGradient] at hz
      by_cases h : 0 < (zDiff t).scalarLp x
      · have hz' : (zpos t).gradientLp x = (zDiff t).gradientLp x := by
          simpa [h] using hz
        rw [hz', ← hg, hq]
        simp [h]
      · have hz' : (zpos t).gradientLp x = 0 := by simpa [h] using hz
        have hq' : ¬ 0 < Q (x,t.val) := by simpa only [hq] using h
        rw [hz']
        simp [hq']

  have hres : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
      (D.carrier ×ˢ Ioo b τ), (∀ y, 0 ≤ φ.val y) →
      (∫ y, -Q y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y +
        (∑ i, F y i * PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i)
          ∂μraw) ≤ 0 := by
    intro φ hφ
    let μambient := volume.restrict (D.carrier ×ˢ Ioo b τ)
    let Rhomeo : PParabolic.FunctionSpaces.Evolution.Time b τ ≃ₜ
        PParabolic.FunctionSpaces.Evolution.Time b τ := {
      toEquiv := r
      continuous_toFun := by
        exact (continuous_const.sub continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        exact (continuous_const.sub continuous_subtype_val).subtype_mk _ }
    have hρEmbedding : MeasurableEmbedding ρ :=
      (Homeomorph.prodCongr (Homeomorph.refl (PParabolic.Space n)) Rhomeo).measurableEmbedding
    have hρInvolutive (q : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time b τ) : ρ (ρ q) = q := by
      apply Prod.ext
      · rfl
      · exact r.right_inv q.2

    let ψval : PParabolic.Space n × ℝ → ℝ :=
      fun y => φ.val (y.1, b + τ - y.2)
    have hψmem : ψval ∈
        PParabolic.Analysis.smoothTestSubmodule (D.carrier ×ˢ Ioo b τ) := by
      exact backward_energy_order_test_mem φ
    let ψ : PParabolic.Analysis.smoothTestSubmodule (D.carrier ×ˢ Ioo b τ) :=
      ⟨ψval, hψmem⟩
    have hderivReflection (q : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time b τ) :
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψval
            (q.1, (ρ q).2.val) =
          -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val
            (q.1, q.2.val) ∧
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψval
            (q.1, (ρ q).2.val) =
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
            (q.1, q.2.val) := by
      have hd := backward_energy_order_test_derivatives
        (b := b) (τ := τ) (φ := φ.val) φ.property.1
        (q.1, (ρ q).2.val)
      have htime : b + τ - (ρ q).2.val = q.2.val := by
        change b + τ - (PParabolic.FunctionSpaces.Evolution.timeReflectionOpen b τ hbt q.2).val = q.2.val
        simp only [PParabolic.FunctionSpaces.Evolution.timeReflectionOpen_apply]
        ring
      constructor
      · change PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
            (fun y => φ.val (y.1, b + τ - y.2)) (q.1, (ρ q).2.val) = _
        rw [hd.1, htime]
      · change PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
            (fun y => φ.val (y.1, b + τ - y.2)) (q.1, (ρ q).2.val) = _
        rw [hd.2, htime]

    let Uρ := fun q : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time b τ => U (PParabolic.Equation.Internal.cylinderProductToSpaceTime (ρ q))
    let HUρ := fun q : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time b τ => HU (PParabolic.Equation.Internal.cylinderProductToSpaceTime (ρ q))
    let vρ := fun q : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time b τ => v (ρ q)
    let Gvρ := fun q : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time b τ => Gv (ρ q)
    let S1 := fun q : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time b τ =>
          Uρ q * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val
            (q.1, q.2.val)
    let S2 := fun q : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time b τ =>
          inner ℝ (PParabolic.Equation.pFlux p (HUρ q))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
              (q.1, q.2.val))
    let P1 := fun q : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time b τ =>
          vρ q * (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val
            (q.1, q.2.val))
    let P2 := fun q : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time b τ =>
          inner ℝ (PParabolic.Equation.pFlux p (Gvρ q))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
              (q.1, q.2.val))
    let H2 := S2
    let Ptime := fun q : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time b τ =>
          v q * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψval
            (q.1, q.2.val)
    let Pgrad := fun q : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time b τ =>
          inner ℝ (PParabolic.Equation.pFlux p (Gv q))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψval
              (q.1, q.2.val))
    let Hgrad := fun q : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time b τ =>
          inner ℝ (PParabolic.Equation.pFlux p (HU (q.1, q.2.val)))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψval
              (q.1, q.2.val))
    let targetIntegrand := fun q : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time b τ =>
          -Q (PParabolic.Equation.Internal.cylinderProductToSpaceTime q) *
              PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val
                (q.1, q.2.val) +
            ∑ i, F (PParabolic.Equation.Internal.cylinderProductToSpaceTime q) i *
              PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
                (q.1, q.2.val) i

    have huineq := backward_energy_order_restrict_source_test U HU hU ψ
      (fun y => hφ (y.1, b + τ - y.2))
    have huineqQ : 0 ≤ ∫ q,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U HU ψval
          (q.1, q.2.val) ∂μQ := by
      rw [PParabolic.Equation.Internal.integral_comp_cylinderProductToSpaceTime]
      simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
        Measure.prod_restrict, ← Measure.volume_eq_prod] using huineq
    have hSourcePoint (q : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time b τ) :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U HU ψval
            (PParabolic.Equation.Internal.cylinderProductToSpaceTime (ρ q)) = S1 q + S2 q := by
      have hd := hderivReflection q
      dsimp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,
        S1, S2, Uρ, HUρ, PParabolic.Equation.Internal.cylinderProductToSpaceTime]
      rw [hd.1, hd.2]
      ring
    have hSourceRef : 0 ≤ ∫ q, S1 q + S2 q ∂μQ := by
      calc
        _ = ∫ q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U HU ψval
            (PParabolic.Equation.Internal.cylinderProductToSpaceTime (ρ q)) ∂μQ := by
          apply integral_congr_ae
          exact Eventually.of_forall fun q => (hSourcePoint q).symm
        _ = ∫ q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U HU ψval
            (q.1, q.2.val) ∂μQ := hρ.integral_comp hρEmbedding
              (fun q => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U HU
                ψval (q.1, q.2.val))
        _ ≥ 0 := huineqQ

    have hProducerRef :
        (∫ q, P1 q ∂μQ) + (∫ q, P2 q ∂μQ) = 2 * (∫ q, H2 q ∂μQ) := by
      have hProducerAtReflection :
          (∫ q, Ptime (ρ q) ∂μQ) + (∫ q, Pgrad (ρ q) ∂μQ) =
            2 * (∫ q, Hgrad (ρ q) ∂μQ) := by
        rw [hρ.integral_comp hρEmbedding Ptime,
          hρ.integral_comp hρEmbedding Pgrad,
          hρ.integral_comp hρEmbedding Hgrad]
        exact heq ψ
      have htime (q : PParabolic.Space n ×
          PParabolic.FunctionSpaces.Evolution.Time b τ) :
          Ptime (ρ q) = P1 q := by
        dsimp [Ptime, P1, vρ]
        rw [hderivReflection q |>.1]
      have hgrad (q : PParabolic.Space n ×
          PParabolic.FunctionSpaces.Evolution.Time b τ) :
          Pgrad (ρ q) = P2 q := by
        dsimp [Pgrad, P2, Gvρ]
        rw [hderivReflection q |>.2]
      have hHUgrad (q : PParabolic.Space n ×
          PParabolic.FunctionSpaces.Evolution.Time b τ) :
          Hgrad (ρ q) = H2 q := by
        dsimp [Hgrad, H2, S2, HUρ, PParabolic.Equation.Internal.cylinderProductToSpaceTime]
        rw [hderivReflection q |>.2]
      calc
        _ = (∫ q, Ptime (ρ q) ∂μQ) + (∫ q, Pgrad (ρ q) ∂μQ) := by
          congr 1
          · exact integral_congr_ae (Eventually.of_forall fun q => (htime q).symm)
          · exact integral_congr_ae (Eventually.of_forall fun q => (hgrad q).symm)
        _ = 2 * (∫ q, Hgrad (ρ q) ∂μQ) := hProducerAtReflection
        _ = _ := by
          rw [integral_congr_ae (Eventually.of_forall fun q => (hHUgrad q).symm)]

    haveI instC10gBackwardEnergyOrderSpaceFinite : IsFiniteMeasure μD :=
      isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
    haveI instC10gBackwardEnergyOrderTimeFinite : IsFiniteMeasure μI := by
      dsimp [μI]
      infer_instance
    haveI instC10gBackwardEnergyOrderProductFinite : IsFiniteMeasure μQ := by
      dsimp [μQ, PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure]
      infer_instance
    haveI instC10gBackwardEnergyOrderHolder :
        ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
    haveI instC10gBackwardEnergyOrderHolderSymm :
        ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
    haveI instC10gBackwardEnergyOrderHolder22 : ENNReal.HolderConjugate 2 2 := inferInstance
    have hUrawValue : MemLp U p.q μambient := by
      simpa only [μambient, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
        Measure.prod_restrict, ← Measure.volume_eq_prod] using hUenergy.value_memLp
    have hHUraw : MemLp HU p.q μambient := by
      simpa only [μambient, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
        Measure.prod_restrict, ← Measure.volume_eq_prod] using hUenergy.gradient_memLp
    have hUsub : MemLp (fun q => U (PParabolic.Equation.Internal.cylinderProductToSpaceTime q)) p.q μQ :=
      hUrawValue.comp_measurePreserving
        (PParabolic.Equation.Internal.measurePreserving_cylinderProductToSpaceTime D.carrier b τ)
    have hHUsub : MemLp (fun q => HU (PParabolic.Equation.Internal.cylinderProductToSpaceTime q)) p.q μQ :=
      hHUraw.comp_measurePreserving
        (PParabolic.Equation.Internal.measurePreserving_cylinderProductToSpaceTime D.carrier b τ)
    have hUρMem : MemLp Uρ p.q μQ := by
      change MemLp (fun q => U (PParabolic.Equation.Internal.cylinderProductToSpaceTime (ρ q))) p.q μQ
      exact hUsub.comp_measurePreserving hρ
    have hHUρMem : MemLp HUρ p.q μQ := by
      change MemLp (fun q => HU (PParabolic.Equation.Internal.cylinderProductToSpaceTime (ρ q))) p.q μQ
      exact hHUsub.comp_measurePreserving hρ
    have hvρMem : MemLp vρ 2 μQ := by
      change MemLp (fun q => v (ρ q)) 2 μQ
      exact hvMem.comp_measurePreserving hρ
    have hGvρMem : MemLp Gvρ p.q μQ := by
      change MemLp (fun q => Gv (ρ q)) p.q μQ
      exact hGvMem.comp_measurePreserving hρ
    haveI instC10gBackwardEnergyOrderAmbientFinite : IsFiniteMeasure μambient := by
      change IsFiniteMeasure (volume.restrict (D.carrier ×ˢ Ioo b τ))
      rw [← hRawEq, hRawProduct]
      infer_instance
    have hφdtAmbient : MemLp
        (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val)
        p.dual.q μambient :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative
        (φ := φ.val) φ.property.1 φ.property.2.1 p.dual.q μambient
    have hφdt2Ambient : MemLp
        (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val)
        2 μambient :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative
        (φ := φ.val) φ.property.1 φ.property.2.1 2 μambient
    have hφgradAmbient : MemLp
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val)
        p.q μambient :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient
        (φ := φ.val) φ.property.1 φ.property.2.1 p.q μambient
    have hψdt2Ambient : MemLp
        (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψval)
        2 μambient :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative
        (φ := ψval) ψ.property.1 ψ.property.2.1 2 μambient
    have hψgradAmbient : MemLp
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψval)
        p.q μambient :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient
        (φ := ψval) ψ.property.1 ψ.property.2.1 p.q μambient
    have hφdt : MemLp
        (fun q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ =>
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val
            (q.1, q.2.val)) p.dual.q μQ := by
      exact hφdtAmbient.comp_measurePreserving
        (PParabolic.Equation.Internal.measurePreserving_cylinderProductToSpaceTime D.carrier b τ)
    have hφdt2 : MemLp
        (fun q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ =>
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val
            (q.1, q.2.val)) 2 μQ := by
      exact hφdt2Ambient.comp_measurePreserving
        (PParabolic.Equation.Internal.measurePreserving_cylinderProductToSpaceTime D.carrier b τ)
    have hφgrad : MemLp
        (fun q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ =>
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
            (q.1, q.2.val)) p.q μQ := by
      exact hφgradAmbient.comp_measurePreserving
        (PParabolic.Equation.Internal.measurePreserving_cylinderProductToSpaceTime D.carrier b τ)
    have hψdt2 : MemLp
        (fun q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ =>
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψval
            (q.1, q.2.val)) 2 μQ := by
      exact hψdt2Ambient.comp_measurePreserving
        (PParabolic.Equation.Internal.measurePreserving_cylinderProductToSpaceTime D.carrier b τ)
    have hψgrad : MemLp
        (fun q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ =>
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψval
            (q.1, q.2.val)) p.q μQ := by
      exact hψgradAmbient.comp_measurePreserving
        (PParabolic.Equation.Internal.measurePreserving_cylinderProductToSpaceTime D.carrier b τ)
    have hS1Integrable : Integrable S1 μQ := by
      exact hUρMem.integrable_mul hφdt
    have hS2Integrable : Integrable S2 μQ := by
      exact PParabolic.Analysis.Internal.integrable_dual_inner p
        (PParabolic.Equation.Internal.memLp_pFlux p hHUρMem) hφgrad
    have hP1Integrable : Integrable P1 μQ := by
      exact hvρMem.integrable_mul hφdt2.neg
    have hP2Integrable : Integrable P2 μQ := by
      exact PParabolic.Analysis.Internal.integrable_dual_inner p
        (PParabolic.Equation.Internal.memLp_pFlux p hGvρMem) hφgrad

    have hQambient (q : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time b τ) :
        Q (PParabolic.Equation.Internal.cylinderProductToSpaceTime q) = Uρ q - vρ q := by
      have ht := backward_energy_order_reflection_time_inv hbt q.2
      dsimp [Q, reflectedValueDifference, Uρ, vρ,
        PParabolic.Equation.Internal.cylinderProductToSpaceTime, ρ]
      rw [ht]
      rfl
    have hFambient (q : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time b τ) :
        F (PParabolic.Equation.Internal.cylinderProductToSpaceTime q) =
          PParabolic.Equation.pFlux p (HUρ q) -
            PParabolic.Equation.pFlux p (Gvρ q) := by
      have ht := backward_energy_order_reflection_time_inv hbt q.2
      dsimp [F, reflectedFluxDifference, HUρ, Gvρ,
        PParabolic.Equation.Internal.cylinderProductToSpaceTime, ρ]
      rw [ht]
      rfl
    have hinnerSum (q : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time b τ) :
        (∑ i, F (PParabolic.Equation.Internal.cylinderProductToSpaceTime q) i *
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
            (q.1, q.2.val) i) =
          inner ℝ (PParabolic.Equation.pFlux p (HUρ q) -
            PParabolic.Equation.pFlux p (Gvρ q))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
              (q.1, q.2.val)) := by
      rw [hFambient, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hTargetPoint (q : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time b τ) :
        targetIntegrand q = -S1 q - P1 q + H2 q - P2 q := by
      dsimp [targetIntegrand]
      rw [hQambient q, hinnerSum q]
      rw [inner_sub_left]
      dsimp [targetIntegrand, S1, S2, H2, P1, P2, Uρ, HUρ, vρ, Gvρ]
      ring

    let a : ℝ := ∫ q, S1 q ∂μQ
    let b₀ : ℝ := ∫ q, H2 q ∂μQ
    let c : ℝ := ∫ q, P1 q ∂μQ
    let d₀ : ℝ := ∫ q, P2 q ∂μQ
    have hSourceScalars : 0 ≤ a + b₀ := by
      have hsum : (∫ q, S1 q + S2 q ∂μQ) = a + b₀ := by
        rw [integral_add hS1Integrable hS2Integrable]
      rw [← hsum]
      exact hSourceRef
    have hProducerScalars : c + d₀ = 2 * b₀ := by
      simpa only [a, b₀, c, d₀, H2] using hProducerRef
    have hTargetExpansion :
        (∫ q, targetIntegrand q ∂μQ) = -a - c + b₀ - d₀ := by
      calc
        _ = ∫ q, -S1 q - P1 q + H2 q - P2 q ∂μQ := by
          apply integral_congr_ae
          exact Eventually.of_forall hTargetPoint
        _ = _ := by
          have hleft : Integrable (fun q => -S1 q - P1 q + H2 q) μQ :=
            (hS1Integrable.neg.sub hP1Integrable).add hS2Integrable
          rw [integral_sub hleft hP2Integrable]
          change (∫ q, (-S1 q - P1 q) + S2 q ∂μQ) -
            ∫ q, P2 q ∂μQ = _
          have hsum : (∫ q, (-S1 q - P1 q) + S2 q ∂μQ) =
              (∫ q, -S1 q - P1 q ∂μQ) + (∫ q, S2 q ∂μQ) := by
            exact integral_add (hS1Integrable.neg.sub hP1Integrable) hS2Integrable
          rw [hsum]
          have hsub : (∫ q, -S1 q - P1 q ∂μQ) =
              (∫ q, -S1 q ∂μQ) - (∫ q, P1 q ∂μQ) := by
            exact integral_sub hS1Integrable.neg hP1Integrable
          rw [hsub, integral_neg]
    have hTargetNonpos : (∫ q, targetIntegrand q ∂μQ) ≤ 0 := by
      rw [hTargetExpansion]
      nlinarith only [hSourceScalars, hProducerScalars]


    let target : PParabolic.Space n × ℝ → ℝ := fun y =>
      -Q y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y +
        ∑ i, F y i * PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i
    have hrawEqAmbient : μraw = μambient := by
      simpa only [μambient] using hRawEq
    have htransport : (∫ q, target (PParabolic.Equation.Internal.cylinderProductToSpaceTime q) ∂μQ) =
        ∫ y, target y ∂μraw := by
      rw [hrawEqAmbient]
      change (∫ q, target (q.1, q.2.val)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) =
        ∫ y in D.carrier ×ˢ Ioo b τ, target y ∂volume
      exact PParabolic.Equation.Internal.integral_comp_cylinderProductToSpaceTime
        D.carrier b τ target
    calc
      _ = ∫ q, target (PParabolic.Equation.Internal.cylinderProductToSpaceTime q) ∂μQ := htransport.symm
      _ = ∫ q, targetIntegrand q ∂μQ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun _ => rfl
      _ ≤ 0 := hTargetNonpos

  have hfluxMap : MemLp
      (fun y : PParabolic.Space n × ℝ =>
        PParabolic.Equation.pFlux p (HU (mapU y)) -
          PParabolic.Equation.pFlux p (Gv (mapV y))) p.dual.q μraw := by
    exact (PParabolic.Equation.Internal.memLp_pFlux p hHUMap).sub
      (PParabolic.Equation.Internal.memLp_pFlux p hGvMap)
  have hycyl : ∀ᵐ y ∂μraw, y ∈ D.carrier ×ˢ Ioo b τ := by
    rw [hRawEq]
    exact ae_restrict_mem (measurableSet_prod.mpr
      (Or.inl ⟨D.geometry.1.measurableSet, measurableSet_Ioo⟩))
  have hFae : F =ᵐ[μraw] (fun y =>
      PParabolic.Equation.pFlux p (HU (mapU y)) -
        PParabolic.Equation.pFlux p (Gv (mapV y))) := by
    filter_upwards [hycyl] with y hy
    have ht : y.2 ∈ Ioo b τ := hy.2
    have hti : PParabolic.Equation.Internal.timeSubtypeRepresentative hbt y.2 = ⟨y.2, ht⟩ := by
      simp [PParabolic.Equation.Internal.timeSubtypeRepresentative, ht]
    have htime : PParabolic.Equation.Internal.timeSubtypeRepresentative hbt (b + τ - y.2) =
        PParabolic.FunctionSpaces.Evolution.timeReflectionOpen b τ hbt ⟨y.2, ht⟩ :=
      backward_energy_order_reflection_time_inv hbt ⟨y.2, ht⟩
    have hmapV : mapV y = (y.1, r ⟨y.2, ht⟩) := by
      dsimp [mapV, ρ, PParabolic.Equation.Internal.cylinderToTimeSubtypeProduct]
      rw [hti]
    have hmapU : mapU y = (y.1, b + τ - y.2) := by
      dsimp [mapU, mapV, ρ, PParabolic.Equation.Internal.cylinderProductToSpaceTime, PParabolic.Equation.Internal.cylinderToTimeSubtypeProduct]
      rw [hti]
      rfl
    change PParabolic.Equation.pFlux p
          (HU (y.1, b + τ - y.2)) -
        PParabolic.Equation.pFlux p
          (Gv (y.1, PParabolic.Equation.Internal.timeSubtypeRepresentative hbt (b + τ - y.2))) = _
    rw [hmapU, hmapV, htime]
  have hFraw : MemLp F p.dual.q μraw := (memLp_congr_ae hFae).2 hfluxMap

  haveI instC10gReflectedCapRawSpaceFinite :
      IsFiniteMeasure (volume.restrict D.carrier) :=
    isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
  haveI instC10gReflectedCapRawTimeFinite :
      IsFiniteMeasure (volume.restrict (Ioo b τ)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  haveI instC10gReflectedCapRawFinite : IsFiniteMeasure μraw := by
    rw [hRawProduct]
    infer_instance
  have hQrawInt : Integrable Q μraw :=
    hQenergy.value_memLp.integrable p.q_one_lt.le

  let μfull := (volume.restrict D.carrier).prod (volume : Measure ℝ)
  let Q0 := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension
    b τ Q
  let F0 := fun i : Fin n =>
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension
      b τ (fun y => F y i)
  have hres0 : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder D.carrier b τ), (∀ y, 0 ≤ φ.val y) →
      (∫ y, -Q y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y +
        (∑ i, F y i * PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i) -
          (0 : ℝ) * φ.val y ∂μraw) ≤ 0 := by
    intro φ hφ
    simpa only [zero_mul, sub_zero] using hres φ hφ
  have hresFull : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder D.carrier b τ), (∀ y, 0 ≤ φ.val y) →
      (∫ y, -Q0 y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y +
        (∑ i, F0 i y * PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i) -
          (0 : ℝ) * φ.val y ∂μfull) ≤ 0 := by
    intro φ hφ
    have hext := PParabolic.Regularity.Internal.LocalEnergy.Weak.AveragedResidual.zeroExtended_forced_residual
      Q (fun i y => F y i) (fun _ => 0) hres0 φ hφ
    simpa [Q0, F0,
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension] using hext
  have hQ0 : MemLp Q0 p.q μfull :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp
      Q hQenergy.value_memLp
  have hQ0Int : Integrable Q0 μfull := by
    apply memLp_one_iff_integrable.mp
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp
      Q (memLp_one_iff_integrable.mpr hQrawInt)
  have hF0 (i : Fin n) : MemLp (F0 i) p.dual.q μfull :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp
      (fun y => F y i) (hFraw.eval_piLp i)
  have hzeroFull : MemLp (fun _ : PParabolic.Space n × ℝ => (0 : ℝ))
      p.dual.q μfull := MemLp.zero
  have hresDirect : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder D.carrier b τ), (∀ y, 0 ≤ φ.val y) →
      (∫ y, -Q0 y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y +
        (∑ i, F0 i y * PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i) -
          (0 : ℝ) * φ.val y ∂μfull) ≤ 0 := by
    intro φ hφ
    simpa only [Q0, F0] using hresFull φ hφ
  have hExtIdem (g : PParabolic.Space n × ℝ → ℝ) :
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension
        b τ (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension
          b τ g) = PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension
            b τ g := by
    funext y
    by_cases ht : y.2 ∈ Ioo b τ <;>
      simp [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,
        ht]
  have hQ0Idem :
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension
        b τ Q0 = Q0 := by
    simpa only [Q0] using hExtIdem Q
  have hF0Idem (i : Fin n) :
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension
        b τ (F0 i) = F0 i := by
    simpa only [F0, PiLp.toLp_apply] using hExtIdem (fun y => F y i)
  have hzeroIdem :
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension
        b τ (fun _ : PParabolic.Space n × ℝ => (0 : ℝ)) =
        (fun _ => 0) := by
    funext y
    simp [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension]
  have hback : ∀ h : ℝ, 0 < h →
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.spaceTimeCylinder D.carrier (b + h) τ),
        (∀ y, 0 ≤ φ.val y) →
        let μfull := (volume.restrict D.carrier).prod (volume : Measure ℝ)
        let A := fun y : PParabolic.Space n × ℝ =>
          h⁻¹ * (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension
              b τ Q y - PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension
              b τ Q (y.1, y.2 - h)) * φ.val y +
            (∑ i, PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
              (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension
                b τ (fun y => F y i) (y.1, t)) y.2 *
              PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y i) -
            PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h
              (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension
                b τ (fun _ => (0 : ℝ)) (y.1, t)) y.2 * φ.val y
        Integrable A μfull ∧ (∫ y, A y ∂μfull) ≤ 0 := by
    intro h hh φ hφ
    have hbackDirect :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.backwardDifference_forced_residual
        p Q0 F0 (fun _ => 0) hQ0 hQ0Int hF0 hzeroFull hresDirect hh φ hφ
    simpa only [Q0, F0, hQ0Idem, fun i => hF0Idem i, hzeroIdem] using hbackDirect
  have hzeroCyl : MemLp (fun _ : PParabolic.Space n × ℝ => (0 : ℝ))
      p.dual.q μraw := MemLp.zero
  have hdist : PParabolic.Equation.LocalEnergy.Weak.SignedCapDistribution
      D.carrier b τ 1 Q GQ F (fun _ => 0) :=
    PParabolic.Comparison.Energy.signedCapDistribution_of_backward_residual
      (D := D.carrier) hn p D.geometry.1 D.geometry.2.2.1
      (b := b) (T := τ) (k := 1) hbt (by norm_num) Q GQ F (fun _ => 0)
      hQenergy hFraw hzeroCyl zpos hzposSections hback
  have hflux : ∀ᵐ y ∂μraw,
      0 ≤ inner ℝ (F y) (if 0 < Q y ∧ Q y < 1 then GQ y else 0) := by
    apply Eventually.of_forall
    intro y
    by_cases hcap : 0 < Q y ∧ Q y < 1
    · have hmono := PParabolic.Equation.Internal.pFlux_monotone p
        (HU (y.1, b + τ - y.2))
        (Gv (y.1, PParabolic.Equation.Internal.timeSubtypeRepresentative hbt (b + τ - y.2)))
      have hpair : 0 ≤ inner ℝ (F y) (GQ y) := by
        simpa [F, GQ, reflectedFluxDifference,
          reflectedGradientDifference] using hmono
      simpa [hcap] using hpair
    · simp [hcap]
  exact ⟨hdist, hflux⟩
end PParabolic.Existence.Internal.Replacement
