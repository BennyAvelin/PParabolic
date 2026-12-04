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
public import PParabolic.FunctionSpaces.TimeDependent.TimeReflection
public import PParabolic.Equation.Weak.Testing.GradientProductDuality
import PParabolic.Existence.HomogeneousReplacement.Terminal.DualTesting
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! Time reflection transfers forward flux solutions to the terminal equation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology ContDiff

namespace PParabolic.Existence.Internal.Replacement

private def backwardOpenReflectionHomeomorph (b τ : ℝ) (hbt : b < τ) :
    PParabolic.FunctionSpaces.Evolution.Time b τ ≃ₜ
      PParabolic.FunctionSpaces.Evolution.Time b τ where
  toEquiv := PParabolic.FunctionSpaces.Evolution.timeReflectionOpen b τ hbt
  continuous_toFun := by
    exact (continuous_const.sub continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    exact (continuous_const.sub continuous_subtype_val).subtype_mk _

private def backwardReflectionRealHomeomorph (b τ : ℝ) : ℝ ≃ₜ ℝ where
  toEquiv := {
    toFun := fun t => b + τ - t
    invFun := fun t => b + τ - t
    left_inv := by intro t; ring_nf
    right_inv := by intro t; ring_nf
  }
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem backward_reflection_test_derivatives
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
      ring_nf
  have hd := ((hφ.differentiable (by simp) (e q)).hasFDerivAt.comp q he).fderiv
  have hfun :
      (fun y : PParabolic.Space n × ℝ => φ (y.1, b + τ - y.2)) = φ ∘ e := by
    funext y
    change φ (y.1, b + τ - y.2) = φ (e y)
    rw [← heq y]
  constructor
  · change fderiv ℝ (fun y : PParabolic.Space n × ℝ => φ (y.1, b + τ - y.2)) q (0, 1) =
      -fderiv ℝ φ (q.1, b + τ - q.2) (0, 1)
    rw [hfun, hd, heq]
    change (fderiv ℝ φ (q.1, b + τ - q.2)) (0, -1) = _
    have hv : ((0 : PParabolic.Space n), (-1 : ℝ)) = -((0 : PParabolic.Space n), (1 : ℝ)) := by
      ext <;> simp
    rw [hv, map_neg]
  · apply PiLp.ext
    intro i
    change fderiv ℝ (fun y : PParabolic.Space n × ℝ => φ (y.1, b + τ - y.2)) q
        (PParabolic.FunctionSpaces.Internal.basisVec i, 0) =
      fderiv ℝ φ (q.1, b + τ - q.2)
        (PParabolic.FunctionSpaces.Internal.basisVec i, 0)
    rw [hfun, hd, heq]
    simp [J]

private theorem backward_reflection_test_mem
    {n : ℕ} {D : Set (PParabolic.Space n)} {b τ : ℝ}
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo b τ)) :
    (fun y : PParabolic.Space n × ℝ => φ.val (y.1, b + τ - y.2)) ∈
      PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo b τ) := by
  let R := backwardReflectionRealHomeomorph b τ
  let E := Homeomorph.prodCongr (Homeomorph.refl (PParabolic.Space n)) R
  have hcomp :
      (fun y : PParabolic.Space n × ℝ => φ.val (y.1, b + τ - y.2)) = φ.val ∘ E := by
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

/-- reflect one fixed forward tuple to the backward interval, preserving its actual closed H trace,
raw joint representatives, common-time equation, and signed smooth-test identity. -/
theorem exists_terminal_evolution_of_reflected_forward_flux
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b τ : ℝ) (hbt : b < τ)
    (F : Lp (PParabolic.HilbertVec n) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ))
    (h : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (W : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ)
    (z : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (d : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
      D.geometry.1 D.geometry.2.2.1) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (hvalue : (fun t => PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap
        (PParabolic.old_energy_exponent_bridge hn hp2) (z t)) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure b τ] W.interior)
    (hderiv : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
      hn p D.geometry.1 D.geometry.2.2.1
      (PParabolic.old_energy_exponent_bridge hn hp2) W (fun t => d t))
    (hinit : W (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = h)
    (hflux : d = PParabolic.Equation.Internal.fluxFunctionalMap hn p
        D.geometry.1 D.geometry.2.2.1 b τ F -
      PParabolic.Equation.Internal.fluxFunctionalMap hn p
        D.geometry.1 D.geometry.2.2.1 b τ
        (PParabolic.Equation.Internal.pFluxLp p
          (PParabolic.Equation.Internal.timeSliceGradientMap hn p
            D.geometry.1 D.geometry.2.2.1 b τ z))) :
    let μI := PParabolic.FunctionSpaces.Evolution.timeMeasure b τ
    let μQ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ
    let r := PParabolic.FunctionSpaces.Evolution.timeReflectionOpen b τ hbt
    let ρ := PParabolic.FunctionSpaces.Evolution.timeReflectionClosed b τ hbt
    let hm := PParabolic.FunctionSpaces.Evolution.measurePreserving_timeReflectionOpen b τ hbt
    let V : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ :=
      ⟨fun t => W (ρ t), W.continuous.comp ρ.continuous_toFun⟩
    let zR := Lp.compMeasurePreserving r hm z
    let dR := -Lp.compMeasurePreserving r hm d
    MeasurePreserving r μI μI ∧
    ∃ (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ → ℝ)
      (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ →
        PParabolic.HilbertVec n),
      PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives
        hn p D.geometry.1 D.geometry.2.2.1 V (fun t => zR t)
        (fun q => U (q.1, r q.2)) (fun q => G (q.1, r q.2)) ∧
      MemLp (fun q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ =>
        U (q.1, r q.2)) 2 μQ ∧
      MemLp (fun q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ =>
        G (q.1, r q.2)) p.q μQ ∧
      eLpNorm (fun q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ =>
        U (q.1, r q.2)) 2 μQ = eLpNorm U 2 μQ ∧
      eLpNorm (fun q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ =>
        G (q.1, r q.2)) p.q μQ = eLpNorm G p.q μQ ∧
      V (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = h ∧
      (fun t => PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap
        (PParabolic.old_energy_exponent_bridge hn hp2) (zR t)) =ᵐ[μI] V.interior ∧
      PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
        hn p D.geometry.1 D.geometry.2.2.1
        (PParabolic.old_energy_exponent_bridge hn hp2) V (fun t => dR t) ∧
      ‖zR‖ = ‖z‖ ∧ ‖dR‖ = ‖d‖ ∧
      (∀ᵐ t ∂μI, ∀ η : PParabolic.FunctionSpaces.DirichletSpace hn p
          D.geometry.1 D.geometry.2.2.1,
        Integrable (fun x => inner ℝ (F (x, r t)) (η.gradientLp x))
          (PParabolic.FunctionSpaces.spatialMeasure D.carrier) ∧
        Integrable (fun x => inner ℝ
          (PParabolic.Equation.pFlux p (G (x, r t))) (η.gradientLp x))
          (PParabolic.FunctionSpaces.spatialMeasure D.carrier) ∧
        -(dR t η) + (∫ x, inner ℝ
          (PParabolic.Equation.pFlux p (G (x, r t))) (η.gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) =
          ∫ x, inner ℝ (F (x, r t)) (η.gradientLp x)
            ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (D.carrier ×ˢ Ioo b τ),
        (∫ q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ,
          U (q.1, r q.2) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
            φ.val (q.1, q.2.val) ∂μQ) +
        (∫ q, inner ℝ (PParabolic.Equation.pFlux p (G (q.1, r q.2)))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
            (q.1, q.2.val)) ∂μQ) =
        ∫ q, inner ℝ (F (q.1, r q.2))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
            (q.1, q.2.val)) ∂μQ) := by
  classical
  let μI := PParabolic.FunctionSpaces.Evolution.timeMeasure b τ
  let μD := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let μQ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ
  let E := PParabolic.FunctionSpaces.DirichletSpace hn p
    D.geometry.1 D.geometry.2.2.1
  let hpE := PParabolic.old_energy_exponent_bridge hn hp2
  let J := PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap
    (hn := hn) (ho := D.geometry.1) (hb := D.geometry.2.2.1) hpE
  let r := PParabolic.FunctionSpaces.Evolution.timeReflectionOpen b τ hbt
  let ρ := PParabolic.FunctionSpaces.Evolution.timeReflectionClosed b τ hbt
  let hm := PParabolic.FunctionSpaces.Evolution.measurePreserving_timeReflectionOpen b τ hbt
  let V : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ :=
    ⟨fun t => W (ρ t), W.continuous.comp ρ.continuous_toFun⟩
  let zR : Lp E p.q μI := Lp.compMeasurePreserving r hm z
  let dR : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
      D.geometry.1 D.geometry.2.2.1) p.dual.q μI :=
    -Lp.compMeasurePreserving r hm d
  let ρprod : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ :=
    fun q => (q.1, r q.2)
  have hmprod : MeasurePreserving ρprod μQ μQ := by
    change MeasurePreserving ρprod (μD.prod μI) (μD.prod μI)
    change MeasurePreserving (fun q => (q.1, r q.2)) (μD.prod μI) (μD.prod μI)
    exact MeasurePreserving.prod (MeasurePreserving.id μD) hm
  have hemprod : MeasurableEmbedding ρprod := by
    exact (Homeomorph.prodCongr (Homeomorph.refl (PParabolic.Space n))
      (backwardOpenReflectionHomeomorph b τ hbt)).measurableEmbedding
  have hsmoothtest := PParabolic.Existence.Internal.Replacement.backward_smooth_testing_membership
    hn p hp2 D b τ hbt F h W z d hvalue hderiv hinit hflux
  rcases hsmoothtest with
    ⟨_, U, G, hJoint, hUmem, hGmem, hpoint, htest, _, _⟩
  let UR : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ → ℝ :=
    fun q => U (q.1, r q.2)
  let GR : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.HilbertVec n := fun q => G (q.1, r q.2)
  have hzcomp : zR =ᵐ[μI] fun t => z (r t) := by
    dsimp [zR]
    exact Lp.coeFn_compMeasurePreserving z hm
  have hdcomp : dR =ᵐ[μI] fun t => -d (r t) := by
    dsimp [dR]
    filter_upwards [Lp.coeFn_neg (Lp.compMeasurePreserving r hm d),
      Lp.coeFn_compMeasurePreserving d hm] with t hneg hcomp
    calc
      (-Lp.compMeasurePreserving r hm d) t =
          -(Lp.compMeasurePreserving r hm d t) := hneg
      _ = -d (r t) := congrArg Neg.neg hcomp
  have hVinterior (t : PParabolic.FunctionSpaces.Evolution.Time b τ) :
      V.interior t = W.interior (r t) := by
    change W (ρ (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) = _
    rw [PParabolic.FunctionSpaces.Evolution.timeReflectionClosed_toClosed]
    rfl
  have hsectionAE := hm.quasiMeasurePreserving.ae hJoint.2.2
  have hJointR : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives
      hn p D.geometry.1 D.geometry.2.2.1 V (fun t => zR t) UR GR := by
    refine ⟨hJoint.1.comp_measurePreserving hmprod,
      hJoint.2.1.comp_measurePreserving hmprod, ?_⟩
    filter_upwards [hsectionAE, hzcomp] with t ht hzt
    refine ⟨?_, ?_⟩
    · rw [hVinterior]
      exact ht.1
    · filter_upwards [ht.2] with x hx
      simpa only [hzt] using hx
  have hURmem : MemLp UR 2 μQ := hUmem.comp_measurePreserving hmprod
  have hGRmem : MemLp GR p.q μQ := hGmem.comp_measurePreserving hmprod
  have hURnorm : eLpNorm UR 2 μQ = eLpNorm U 2 μQ := by
    change eLpNorm (U ∘ ρprod) 2 μQ = eLpNorm U 2 μQ
    exact eLpNorm_comp_measurePreserving hUmem.aestronglyMeasurable hmprod
  have hGRnorm : eLpNorm GR p.q μQ = eLpNorm G p.q μQ := by
    change eLpNorm (G ∘ ρprod) p.q μQ = eLpNorm G p.q μQ
    exact eLpNorm_comp_measurePreserving hGmem.aestronglyMeasurable hmprod
  have hterminal : V (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = h := by
    change W (ρ (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) = h
    rw [PParabolic.FunctionSpaces.Evolution.timeReflectionClosed_terminal]
    exact hinit
  have hvalueR : (fun t => J (zR t)) =ᵐ[μI] V.interior := by
    have hvalAE := hm.quasiMeasurePreserving.ae hvalue
    filter_upwards [hvalAE, hzcomp] with t ht hzt
    rw [hzt, hVinterior]
    exact ht
  have hderivR : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
      hn p D.geometry.1 D.geometry.2.2.1 hpE V (fun t => dR t) := by
    intro η α hα hcα hsα
    let β : ℝ → ℝ := fun s => α (b + τ - s)
    let R := backwardReflectionRealHomeomorph b τ
    have hβfun : β = α ∘ R := by
      funext s
      rfl
    have hβsmooth : ContDiff ℝ (⊤ : ℕ∞) β := by
      change ContDiff ℝ (⊤ : ℕ∞) (α ∘ fun s : ℝ => b + τ - s)
      exact hα.comp (by fun_prop)
    have hβcompact : HasCompactSupport β := hcα.comp_homeomorph R
    have hβsupport : tsupport β ⊆ Ioo b τ := by
      rw [hβfun, tsupport_comp_eq_preimage]
      intro s hs
      have hs' := hsα hs
      change b < b + τ - s ∧ b + τ - s < τ at hs'
      constructor <;> linarith only [hs'.1, hs'.2]
    have hβderiv (s : ℝ) : deriv β s = -deriv α (b + τ - s) := by
      simpa only [β] using deriv_comp_const_sub (f := α) (b + τ) s
    have hme : MeasurableEmbedding r := by
      change MeasurableEmbedding
        (backwardOpenReflectionHomeomorph b τ hbt : _ → _)
      exact (backwardOpenReflectionHomeomorph b τ hbt).measurableEmbedding
    have hdb : dR =ᵐ[μI] fun t => -d (r t) := hdcomp
    let g : PParabolic.FunctionSpaces.Evolution.Time b τ → ℝ := fun s =>
      inner ℝ (W.interior s) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpE η) *
        deriv β s.val
    calc
      (∫ t, inner ℝ (V.interior t)
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpE η) *
          deriv α t.val ∂μI) = -(∫ t, g (r t) ∂μI) := by
        calc
          _ = ∫ t, -(g (r t)) ∂μI := by
            apply integral_congr_ae
            filter_upwards [] with t
            have htime : deriv β (r t).val = -deriv α t.val := by
              rw [hβderiv]
              rw [PParabolic.FunctionSpaces.Evolution.timeReflectionOpen_apply]
              ring_nf
            rw [hVinterior t]
            change inner ℝ (W.interior (r t))
                (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpE η) *
                deriv α t.val =
              -(inner ℝ (W.interior (r t))
                (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpE η) *
                deriv β (r t).val)
            rw [htime]
            ring_nf
          _ = _ := integral_neg _
      _ = -(∫ t, g t ∂μI) := by
        congr 1
        simpa only [μI] using hm.integral_comp hme g
      _ = ∫ t, d t η * β t.val ∂μI := by
        rw [neg_eq_iff_eq_neg]
        simpa only [g, μI] using hderiv η β hβsmooth hβcompact hβsupport
      _ = ∫ t, d (r t) η * α t.val ∂μI := by
        symm
        simpa [β, PParabolic.FunctionSpaces.Evolution.timeReflectionOpen_apply] using
          hm.integral_comp hme
            (fun s => d s η * β s.val)
      _ = -(∫ t, dR t η * α t.val ∂μI) := by
        calc
          _ = ∫ t, -(dR t η * α t.val) ∂μI := by
            apply integral_congr_ae
            filter_upwards [hdb] with t hdt
            have hdtη : dR t η = -(d (r t) η) := by
              exact congrArg (fun f => f η) hdt
            rw [hdtη]
            ring_nf
          _ = _ := integral_neg _
  have hpointR : ∀ᵐ t ∂μI, ∀ η : E,
      Integrable (fun x => inner ℝ (F (x, r t)) (η.gradientLp x)) μD ∧
      Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (G (x, r t)))
        (η.gradientLp x)) μD ∧
      -(dR t η) + (∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x, r t)))
        (η.gradientLp x) ∂μD) =
        ∫ x, inner ℝ (F (x, r t)) (η.gradientLp x) ∂μD := by
    have hsourceAE := hm.quasiMeasurePreserving.ae hpoint
    filter_upwards [hsourceAE, hdcomp] with t ht hdt
    intro η
    rcases ht η with ⟨hF, hG, heq⟩
    refine ⟨hF, hG, ?_⟩
    have hdtη : dR t η = -d (r t) η := congrArg (fun f => f η) hdt
    rw [hdtη]
    simpa using heq
  have hBT : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (D.carrier ×ˢ Ioo b τ),
      (∫ q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ,
        UR q * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
          φ.val (q.1, q.2.val) ∂μQ) +
      (∫ q, inner ℝ (PParabolic.Equation.pFlux p (GR q))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
          (q.1, q.2.val)) ∂μQ) =
      ∫ q, inner ℝ (F (q.1, r q.2))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
          (q.1, q.2.val)) ∂μQ := by
    intro φ
    let ψ : PParabolic.Analysis.smoothTestSubmodule (D.carrier ×ˢ Ioo b τ) :=
      ⟨fun y => φ.val (y.1, b + τ - y.2),
        backward_reflection_test_mem φ⟩
    have hTime :
        (∫ q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ,
          U q * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
            ψ.val (q.1, q.2.val) ∂μQ) =
        -(∫ q, UR q * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
          φ.val (q.1, q.2.val) ∂μQ) := by
      calc
        _ = ∫ q, U (ρprod q) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
            ψ.val ((ρprod q).1, (ρprod q).2.val) ∂μQ :=
          (hmprod.integral_comp hemprod _).symm
        _ = -(∫ q, UR q * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
            φ.val (q.1, q.2.val) ∂μQ) := by
          calc
            _ = ∫ q, -(UR q * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
                φ.val (q.1, q.2.val)) ∂μQ := by
              apply integral_congr_ae
              filter_upwards [] with q
              simp only [ρprod, UR, ψ]
              have hd := backward_reflection_test_derivatives (b := b) (τ := τ)
                φ.property.1
                (q.1, (r q.2).val)
              have hr : b + τ - (r q.2).val = q.2.val := by
                rw [PParabolic.FunctionSpaces.Evolution.timeReflectionOpen_apply]
                ring
              have htd :
                  PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
                    (fun y => φ.val (y.1, b + τ - y.2))
                    (q.1, (r q.2).val) =
                    -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
                      φ.val (q.1, q.2.val) := by
                calc
                  _ = -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
                      φ.val (q.1, b + τ - (r q.2).val) := hd.1
                  _ = _ := by rw [hr]
              calc
                _ = U (q.1, r q.2) *
                    (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
                      φ.val (q.1, q.2.val)) :=
                  congrArg (fun v => U (q.1, r q.2) * v) htd
                _ = _ := by ring_nf
            _ = _ := integral_neg _
    have hSpaceF :
        (∫ q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ,
          inner ℝ (F q) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
            ψ.val (q.1, q.2.val)) ∂μQ) =
        ∫ q, inner ℝ (F (q.1, r q.2))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
            φ.val (q.1, q.2.val)) ∂μQ := by
      calc
        _ = ∫ q, inner ℝ (F (ρprod q))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
              ψ.val ((ρprod q).1, (ρprod q).2.val)) ∂μQ :=
          (hmprod.integral_comp hemprod _).symm
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [] with q
          simp only [ρprod, ψ]
          have hd := backward_reflection_test_derivatives (b := b) (τ := τ)
            φ.property.1
            (q.1, (r q.2).val)
          have hr : b + τ - (r q.2).val = q.2.val := by
            rw [PParabolic.FunctionSpaces.Evolution.timeReflectionOpen_apply]
            ring_nf
          have hgrad :
              PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
                (fun y => φ.val (y.1, b + τ - y.2))
                (q.1, (r q.2).val) =
              PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
                φ.val (q.1, q.2.val) := by
            calc
              _ = PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
                  φ.val (q.1, b + τ - (r q.2).val) := hd.2
              _ = _ := by rw [hr]
          exact congrArg (fun v => inner ℝ (F (q.1, r q.2)) v) hgrad
    have hSpaceG :
        (∫ q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ,
          inner ℝ (PParabolic.Equation.pFlux p (G q))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
              ψ.val (q.1, q.2.val)) ∂μQ) =
        ∫ q, inner ℝ (PParabolic.Equation.pFlux p (GR q))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
            φ.val (q.1, q.2.val)) ∂μQ := by
      calc
        _ = ∫ q, inner ℝ (PParabolic.Equation.pFlux p (G (ρprod q)))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
              ψ.val ((ρprod q).1, (ρprod q).2.val)) ∂μQ :=
          (hmprod.integral_comp hemprod _).symm
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [] with q
          simp only [ρprod, GR, ψ]
          have hd := backward_reflection_test_derivatives (b := b) (τ := τ)
            φ.property.1
            (q.1, (r q.2).val)
          have hr : b + τ - (r q.2).val = q.2.val := by
            rw [PParabolic.FunctionSpaces.Evolution.timeReflectionOpen_apply]
            ring_nf
          have hgrad :
              PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
                (fun y => φ.val (y.1, b + τ - y.2))
                (q.1, (r q.2).val) =
              PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
                φ.val (q.1, q.2.val) := by
            calc
              _ = PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
                  φ.val (q.1, b + τ - (r q.2).val) := hd.2
              _ = _ := by rw [hr]
          exact congrArg
            (fun v => inner ℝ (PParabolic.Equation.pFlux p (G (q.1, r q.2))) v) hgrad
    have hforwardTest := htest ψ
    rw [hTime, hSpaceF, hSpaceG] at hforwardTest
    linarith
  refine ⟨hm, U, G, hJointR, hURmem, hGRmem, hURnorm, hGRnorm,
    hterminal, hvalueR, hderivR,
    ?_, ?_, hpointR, hBT⟩
  · change ‖Lp.compMeasurePreserving r hm z‖ = ‖z‖
    exact Lp.norm_compMeasurePreserving z hm
  · change ‖-Lp.compMeasurePreserving r hm d‖ = ‖d‖
    rw [norm_neg, Lp.norm_compMeasurePreserving d hm]

end PParabolic.Existence.Internal.Replacement
