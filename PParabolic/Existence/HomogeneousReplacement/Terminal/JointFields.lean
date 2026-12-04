/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.FunctionSpaces.API.DirichletValueEmbedding
public import PParabolic.Equation.Weak.Testing.GradientProductDuality
public import PParabolic.FunctionSpaces.TimeDependent.HPathJointRepresentatives
public import PParabolic.Equation.Operator.FluxLpContinuity

/-! Common raw fields and weak equations for forward flux solutions in the
homogeneous replacement construction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace PParabolic.Existence.Internal.Replacement

private theorem backward_ae_product_of_sections
    {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β}
    [SFinite μ] [SFinite ν] {f g : α × β → E}
    (hf : AEStronglyMeasurable f (μ.prod ν))
    (hg : AEStronglyMeasurable g (μ.prod ν))
    (h : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, f (x, y) = g (x, y)) :
    f =ᵐ[μ.prod ν] g := by
  have hm : MeasurableSet {z | hf.mk f z = hg.mk g z} :=
    hf.stronglyMeasurable_mk.measurableSet_eq_fun hg.stronglyMeasurable_mk
  have hfe : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, hf.mk f (x, y) = f (x, y) := by
    filter_upwards [Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae
        hf.ae_eq_mk)] with y hy
    filter_upwards [hy] with x hx
    simpa only [Prod.swap_prod_mk] using hx.symm
  have hge : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, hg.mk g (x, y) = g (x, y) := by
    filter_upwards [Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae
        hg.ae_eq_mk)] with y hy
    filter_upwards [hy] with x hx
    simpa only [Prod.swap_prod_mk] using hx.symm
  have hh : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, hf.mk f (x, y) = hg.mk g (x, y) := by
    filter_upwards [h, hfe, hge] with y hy hfy hgy
    filter_upwards [hy, hfy, hgy] with x hx hfx hgx
    exact hfx.trans (hx.trans hgx.symm)
  have hmk : hf.mk f =ᵐ[μ.prod ν] hg.mk g :=
    (Measure.ae_prod_iff_ae_ae hm).2 ((Measure.ae_ae_comm hm).2 hh)
  exact hf.ae_eq_mk.trans (hmk.trans hg.ae_eq_mk.symm)

/-- The fixed forward data. The profile and derivative are already elements of their stated Bochner
spaces. -/
noncomputable def IsForwardFluxSolution
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b τ : ℝ) (hbt : b < τ)
    (F : Lp (PParabolic.HilbertVec n) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ))
    (h : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (W : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ)
    (z : Lp
      (PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (d : Lp
      (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p D.geometry.1 D.geometry.2.2.1)
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ)) : Prop := by
  let hpE := PParabolic.old_energy_exponent_bridge hn hp2
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b τ
  exact
    (fun t => PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap hpE (z t)) =ᵐ[μ]
      W.interior ∧
    PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
      hn p D.geometry.1 D.geometry.2.2.1 hpE W (fun t => d t) ∧
    W (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = h ∧
    d = PParabolic.Equation.Internal.fluxFunctionalMap hn p
        D.geometry.1 D.geometry.2.2.1 b τ F -
      PParabolic.Equation.Internal.fluxFunctionalMap hn p
        D.geometry.1 D.geometry.2.2.1 b τ
        (PParabolic.Equation.Internal.pFluxLp p
          (PParabolic.Equation.Internal.timeSliceGradientMap hn p
            D.geometry.1 D.geometry.2.2.1 b τ z))

/-- From the same `W,z,d` and the outputs, obtain the common-time all-Dirichlet-test forward
equation and one raw value/gradient pair. The raw fields represent the same H path and
zero-trace Sobolev profile. -/
theorem exists_forward_flux_joint_fields
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b τ : ℝ) (hbt : b < τ)
    (F : Lp (PParabolic.HilbertVec n) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ))
    (h : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (W : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ)
    (z : Lp
      (PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (d : Lp
      (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p D.geometry.1 D.geometry.2.2.1)
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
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
    PParabolic.Existence.Internal.Replacement.IsForwardFluxSolution
        hn p hp2 D b τ hbt F h W z d ∧
      ∃ (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ → ℝ)
        (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ →
          PParabolic.HilbertVec n),
        PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives
          hn p D.geometry.1 D.geometry.2.2.1 W (fun t => z t) U G ∧
        MemLp U 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) ∧
        MemLp G p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b τ,
          ∀ η : PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1,
            Integrable (fun x => inner ℝ (F (x, t)) (η.gradientLp x))
              (PParabolic.FunctionSpaces.spatialMeasure D.carrier) ∧
            Integrable (fun x => inner ℝ
              (PParabolic.Equation.pFlux p (G (x, t))) (η.gradientLp x))
              (PParabolic.FunctionSpaces.spatialMeasure D.carrier) ∧
            d t η +
              (∫ x, inner ℝ
                (PParabolic.Equation.pFlux p (G (x, t))) (η.gradientLp x)
                ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) =
              ∫ x, inner ℝ (F (x, t)) (η.gradientLp x)
                ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) := by
  classical
  let hpE := PParabolic.old_energy_exponent_bridge hn hp2
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b τ
  let Γ := PParabolic.Equation.Internal.timeSliceGradientMap hn p
    D.geometry.1 D.geometry.2.2.1 b τ
  let Λ := PParabolic.Equation.Internal.fluxFunctionalMap hn p
    D.geometry.1 D.geometry.2.2.1 b τ
  let P := PParabolic.Equation.Internal.pFluxLp p (Γ z)
  let μD := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let μQ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ
  obtain ⟨hΓsections, _, _, _, _, hΛ⟩ :=
    PParabolic.Equation.Internal.exists_gradient_product_dual_pairings.{0}
      hn p D.geometry.1 D.geometry.2.2.1 hbt
  obtain ⟨U, G, hjoint, hU, hG⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.exists_joint_representatives
      W (fun t => z t) (Lp.memLp z)
  have hdAE : (fun t => d t) =ᵐ[μ] fun t => Λ F t - Λ P t := by
    rw [hflux]
    exact Lp.coeFn_sub _ _
  have hF := hΛ F
  have hP := hΛ P
  have hJoint := hjoint
  rcases hJoint with ⟨_, _, hsections⟩
  have hGsections : ∀ᵐ t ∂μ, ∀ᵐ x ∂μD,
      G (x, t) = (z t).gradientLp x := by
    filter_upwards [hsections] with t ht
    exact ht.2
  have hGΓsections : ∀ᵐ t ∂μ, ∀ᵐ x ∂μD, G (x, t) = Γ z (x, t) := by
    filter_upwards [hGsections, hΓsections z] with t hGt hΓt
    filter_upwards [hGt, hΓt] with x hx hγ
    exact hx.trans hγ.symm
  have hGΓ : (fun q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ =>
      G q) =ᵐ[μQ] fun q => Γ z q :=
    backward_ae_product_of_sections hG.aestronglyMeasurable
      (Lp.memLp (Γ z)).aestronglyMeasurable hGΓsections
  have hPraw : (fun q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ =>
      P q) =ᵐ[μQ] fun q => PParabolic.Equation.pFlux p (G q) := by
    filter_upwards [PParabolic.Equation.Internal.coeFn_pFluxLp p (Γ z), hGΓ] with q hq hqG
    rw [hq, hqG.symm]
  have hPrawSections : ∀ᵐ t ∂μ, ∀ᵐ x ∂μD,
      P (x, t) = PParabolic.Equation.pFlux p (G (x, t)) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := μ) (ν := μD)).quasiMeasurePreserving.ae hPraw)
  refine ⟨⟨hvalue, hderiv, hinit, hflux⟩, U, G, hjoint, hU, hG, ?_⟩
  filter_upwards [hdAE, hF, hP, hPrawSections] with t hdt hFt hPt hPrawt
  intro η
  refine ⟨(hFt η).1, ?_, ?_⟩
  · have hpairAE : (fun x => inner ℝ (P (x, t)) (η.gradientLp x)) =ᵐ[μD]
        fun x => inner ℝ (PParabolic.Equation.pFlux p (G (x, t))) (η.gradientLp x) := by
      filter_upwards [hPrawt] with x hx
      rw [hx]
    exact (hPt η).1.congr hpairAE
  have hpairAE : (fun x => inner ℝ (P (x, t)) (η.gradientLp x)) =ᵐ[μD]
      fun x => inner ℝ (PParabolic.Equation.pFlux p (G (x, t))) (η.gradientLp x) := by
    filter_upwards [hPrawt] with x hx
    rw [hx]
  have hIntegral := integral_congr_ae hpairAE
  have hEval : d t η = Λ F t η - Λ P t η := by
    rw [hdt]
    simp
  calc
    d t η +
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x, t))) (η.gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) =
        (Λ F t η - Λ P t η) + Λ P t η := by
          rw [hEval, hIntegral.symm, (hPt η).2]
    _ = Λ F t η := sub_add_cancel _ _
    _ = ∫ x, inner ℝ (F (x, t)) (η.gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier := (hFt η).2

end PParabolic.Existence.Internal.Replacement
