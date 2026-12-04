/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.GeneralReference.ReferenceDomain
import PParabolic.Equation.Weak.Testing.SpatialFluxTransport
public import PParabolic.Equation.Weak.Testing.GradientProductDuality
import PParabolic.Equation.Weak.Testing.SpatialFluxGreenIdentity
import PParabolic.Existence.HomogeneousReplacement.Terminal.FluxApproximation
import PParabolic.Equation.Operator.FluxLpContinuity
import PParabolic.Existence.Reaction.ReactionEvolutionExistenceUniqueness
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives

/-! Scalar forced evolution solutions for smooth flux approximants in the
homogeneous replacement construction. -/

public section
set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace PParabolic.Existence.Internal.Replacement

private theorem flux_transfer_eq {n : ℕ}
    (p : PParabolic.Exponent) (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b τ : ℝ) (hbt : b < τ)
    (F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hF : ContDiff ℝ 1 F) (hcF : HasCompactSupport F)
    (f : Lp (PParabolic.HilbertVec n) p.dual.q
      (volume.restrict (D.carrier ×ˢ Ioo b τ)))
    (hf : f =ᵐ[volume.restrict (D.carrier ×ˢ Ioo b τ)] F)
    (htransfer :
      (PParabolic.Equation.Internal.spaceTimeCylinderLpEquiv
        (D := D.carrier) hbt p.dual.q f) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ]
        fun z => f (z.1, z.2.val)) :
    PParabolic.Equation.Internal.spaceTimeCylinderLpEquiv
        (D := D.carrier) hbt p.dual.q f =
      PParabolic.Equation.Internal.spacetimeFluxClass
        p D b τ hbt F hF hcF := by
  apply Lp.ext
  let mp := PParabolic.Equation.Internal.measurePreserving_cylinderProductToSpaceTime D.carrier b τ
  have hf' := mp.quasiMeasurePreserving.ae hf
  have hclass := PParabolic.Equation.coe_spacetimeFluxClass_ae_eq p D b τ hbt F hF hcF
  filter_upwards [htransfer, hf', hclass] with z ht hf hclass
  exact ht.trans (hf.trans hclass.symm)


private theorem single_backward_scalar_approximant {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b τ : ℝ) (hbt : b < τ) (h : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (R : PParabolic.Space n × ℝ → ℝ) (M : ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hcF : HasCompactSupport F)
    (hR : ∀ z, R z = -(∑ i : Fin n,
      fderiv ℝ (fun w : PParabolic.Space n × ℝ => F w i) z
        (PParabolic.FunctionSpaces.Internal.basisVec i, 0)))
    (hRbound : ∀ z, ‖R z‖ ≤ M) :
    ∃ W : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ,
    ∃ z : PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1,
    ∃ d : PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.FunctionSpaces.Evolution.DirichletDual hn p D.geometry.1 D.geometry.2.2.1,
      MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ) ∧
      MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b τ,
        PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
            (PParabolic.old_energy_exponent_bridge hn hp2) (z t) =
          PParabolic.FunctionSpaces.Evolution.HPath.interior W t) ∧
      PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
        hn p D.geometry.1 D.geometry.2.2.1
        (PParabolic.old_energy_exponent_bridge hn hp2) W d ∧
      W (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = h ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b τ,
        ∀ η : PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1,
          d t η + (∫ x, inner ℝ
            (PParabolic.Equation.pFlux p ((z t).gradientLp x)) (η.gradientLp x)
              ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) =
          ∫ x, inner ℝ (F (x, t.val)) (η.gradientLp x)
            ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) := by
  classical
  let hpE : PParabolic.IsEnergyExponent n p :=
    PParabolic.old_energy_exponent_bridge hn hp2
  let g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b τ → ℝ → ℝ :=
    fun x t _ => -PParabolic.Equation.Internal.spaceTimeSpatialDivergence
      F (x, t.val)
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hdivContinuous : Continuous
      (PParabolic.Equation.Internal.spaceTimeSpatialDivergence F) :=
    PParabolic.Equation.Internal.continuous_spaceTimeSpatialDivergence hF1
  have hreactionContinuous : Continuous
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ =>
        -PParabolic.Equation.Internal.spaceTimeSpatialDivergence
          F (y.1, y.2.val)) := by
    exact (continuous_neg.comp hdivContinuous).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hreaction :
      PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction
        D.carrier b τ M g := by
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro s
        change NullMeasurable
          (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ =>
            -PParabolic.Equation.Internal.spaceTimeSpatialDivergence
              F (y.1, y.2.val))
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ)
        exact hreactionContinuous.measurable.nullMeasurable
      · filter_upwards [] with y
        exact continuous_const
    · filter_upwards [] with y
      refine ⟨?_, ?_⟩
      · intro s
        change |(-PParabolic.Equation.Internal.spaceTimeSpatialDivergence
            F (y.1, y.2.val))| ≤ M
        have hRformula : R (y.1, y.2.val) =
            -PParabolic.Equation.Internal.spaceTimeSpatialDivergence
              F (y.1, y.2.val) := by
          rw [hR (y.1, y.2.val)]
          rfl
        rw [← hRformula]
        simpa only [Real.norm_eq_abs] using hRbound (y.1, y.2.val)
      · intro s t _hst
        rfl
  obtain ⟨W, hsol, hdata, _huniq⟩ :=
    PParabolic.existsUnique_reaction_solution n hn p hpE D.carrier
      D.geometry.1 D.geometry.2.2.1 D.geometry.2.2.2 b τ hbt M g hreaction h
  rcases hdata with ⟨z, d, U, G, hwitness, _hrepresentatives, _henergy, _hclip⟩
  rcases hwitness with ⟨hz, hd, hvalue, hderivative, hequation⟩
  have hgreen := PParabolic.Equation.Internal.spatial_flux_dual_eq_neg_divergence_pairing
    hn p hp2 D F hF1 hcF b τ hbt
  have hgreenIntegral (t : PParabolic.FunctionSpaces.Evolution.Time b τ)
      (η : PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1) :
      (∫ x, g x t (PParabolic.FunctionSpaces.Evolution.HPath.interior W t x) *
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpE η) x
          ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) =
        ∫ x, inner ℝ (F (x, t.val)) (η.gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier := by
    have hvalueη := PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hpE η
    rcases hgreen.1 t.val η with ⟨_, _, hparts⟩
    calc
      _ = ∫ x,
          (-PParabolic.Equation.spatialDivergence
            (fun y : PParabolic.Space n => F (y, t.val)) x) * η.scalarLp x
            ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier := by
          apply integral_congr_ae
          filter_upwards [hvalueη] with x hη
          have hdiv := PParabolic.Equation.spaceTimeSpatialDivergence_eq_spatialFluxDivergence_slice hF1 t.val x
          simp only [g]
          rw [hdiv, hη]
      _ = _ := hparts
  refine ⟨W, z, d, hz, hd, hvalue, hderivative, hsol.1, ?_⟩
  filter_upwards [hequation] with t ht
  intro η
  calc
    _ = ∫ x, g x t (PParabolic.FunctionSpaces.Evolution.HPath.interior W t x) *
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpE η) x
          ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier := ht η
    _ = _ := hgreenIntegral t η


/-- Constructs one forward scalar-solution family for the fixed ambient flux approximants, retaining
its exact initial trace and the common flux-dual formula. -/
theorem exists_evolution_of_scalar_flux_approximants {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b τ : ℝ) (hbt : b < τ)
    (h : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (F : Lp (PParabolic.HilbertVec n) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ)) :
    ∃ Fseq : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
    ∃ Fclass : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q
      (volume.restrict (D.carrier ×ˢ Ioo b τ)),
    ∃ Rseq : ℕ → PParabolic.Space n × ℝ → ℝ,
    ∃ Mseq : ℕ → ℝ,
    ∃ Wseq : ℕ → PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ,
    ∃ zseq : ℕ → PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1,
    ∃ dseq : ℕ → PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.FunctionSpaces.Evolution.DirichletDual hn p D.geometry.1 D.geometry.2.2.1,
    ∃ zmemseq : ∀ j, MemLp (zseq j) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ),
    ∃ zclassseq : ℕ → Lp
      (PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ),
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (Fseq j) ∧ HasCompactSupport (Fseq j)) ∧
      (∀ j, Fclass j =ᵐ[volume.restrict (D.carrier ×ˢ Ioo b τ)] Fseq j) ∧
      (∀ j, ‖PParabolic.Equation.Internal.spaceTimeCylinderLpEquiv
        (D := D.carrier) hbt p.dual.q (Fclass j) - F‖ ≤
          (2 : ℝ) ^ (-(j : ℤ))) ∧
      (∀ j z, Rseq j z = -(∑ i : Fin n,
        fderiv ℝ (fun w : PParabolic.Space n × ℝ => Fseq j w i) z
          (PParabolic.FunctionSpaces.Internal.basisVec i, 0))) ∧
      (∀ j z, ‖Rseq j z‖ ≤ Mseq j) ∧
      (∀ j, 0 ≤ Mseq j) ∧
      (∀ j,
        zclassseq j = (zmemseq j).toLp (zseq j) ∧
        MemLp (dseq j) p.dual.q
          (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b τ,
          PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
              (PParabolic.old_energy_exponent_bridge hn hp2) (zseq j t) =
            PParabolic.FunctionSpaces.Evolution.HPath.interior (Wseq j) t) ∧
        PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
          hn p D.geometry.1 D.geometry.2.2.1
          (PParabolic.old_energy_exponent_bridge hn hp2) (Wseq j) (dseq j) ∧
        Wseq j (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = h ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b τ,
          ∀ η : PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1,
            dseq j t η + (∫ x, inner ℝ
              (PParabolic.Equation.pFlux p ((zseq j t).gradientLp x)) (η.gradientLp x)
                ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) =
            ∫ x, inner ℝ (Fseq j (x, t.val)) (η.gradientLp x)
              ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b τ,
          ∀ η : PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1,
            dseq j t η =
              (PParabolic.Equation.Internal.fluxFunctionalMap hn p
                D.geometry.1 D.geometry.2.2.1 b τ
                (PParabolic.Equation.Internal.spaceTimeCylinderLpEquiv
                  (D := D.carrier) hbt p.dual.q (Fclass j))) t η -
              (PParabolic.Equation.Internal.fluxFunctionalMap hn p
                D.geometry.1 D.geometry.2.2.1 b τ
                (PParabolic.Equation.Internal.pFluxLp p
                  (PParabolic.Equation.Internal.timeSliceGradientMap hn p
                    D.geometry.1 D.geometry.2.2.1 b τ
                    (zclassseq j)))) t η)) := by
  classical
  obtain ⟨Fseq, Fclass, Rseq, Mseq, hFseq, hFclass, happrox, hR, hRbound, hM⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_smooth_flux_approximation_with_bounded_divergence
      (p := p) (D := D.carrier) (b := b) (τ := τ) hbt F
  obtain ⟨hGrad, hInterfaceRest⟩ :=
    PParabolic.Equation.Internal.exists_gradient_product_dual_pairings
      hn p D.geometry.1 D.geometry.2.2.1 hbt
  have hCylinder : ∀ f : Lp (PParabolic.HilbertVec n) p.dual.q
      (volume.restrict (D.carrier ×ˢ Ioo b τ)),
      ‖PParabolic.Equation.Internal.spaceTimeCylinderLpEquiv
          (D := D.carrier) hbt p.dual.q f‖ = ‖f‖ ∧
      (PParabolic.Equation.Internal.spaceTimeCylinderLpEquiv
          (D := D.carrier) hbt p.dual.q f =ᵐ[
            PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ]
        fun z => f (z.1, z.2.val)) ∧
      ∀ g : Lp (PParabolic.HilbertVec n) p.dual.q
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ),
        ‖(PParabolic.Equation.Internal.spaceTimeCylinderLpEquiv
          (D := D.carrier) hbt p.dual.q).symm g‖ = ‖g‖ := by
    intro f
    exact hInterfaceRest.2.1 p.dual.q f
  have hLambda := hInterfaceRest.2.2.2.2
  have hsingle (j : ℕ) := single_backward_scalar_approximant
    hn p hp2 D b τ hbt h (Fseq j) (Rseq j) (Mseq j)
    (hFseq j).1 (hFseq j).2 (hR j) (hRbound j)
  choose Wseq zseq dseq hforward using hsingle
  let zmemseq : ∀ j, MemLp (zseq j) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ) := fun j => (hforward j).1
  let zclassseq : ℕ → Lp
      (PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ) :=
    fun j => (zmemseq j).toLp (zseq j)
  refine ⟨Fseq, Fclass, Rseq, Mseq, Wseq, zseq, dseq, zmemseq, zclassseq,
    hFseq, hFclass, happrox, hR, hRbound, hM, ?_⟩
  intro j
  rcases hforward j with ⟨hz, hd, hvalue, hderivative, hinitial, hweak⟩
  refine ⟨rfl, hd, hvalue, hderivative, hinitial, hweak, ?_⟩
  let zLp : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ) := hz.toLp (zseq j)
  let gradientClass := PParabolic.Equation.Internal.timeSliceGradientMap
    hn p D.geometry.1 D.geometry.2.2.1 b τ zLp
  let pFluxClass := PParabolic.Equation.Internal.pFluxLp p gradientClass
  let sourceClass := PParabolic.Equation.Internal.spaceTimeCylinderLpEquiv
    (D := D.carrier) hbt p.dual.q (Fclass j)
  have hsourceTransfer := hCylinder (Fclass j)
  have hsourceEq := flux_transfer_eq p D b τ hbt (Fseq j)
    ((hFseq j).1.of_le (by norm_num)) (hFseq j).2 (Fclass j) (hFclass j)
    hsourceTransfer.2.1
  have hsourceRep : (sourceClass : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time b τ → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ]
      fun z => Fseq j (z.1, z.2.val) := by
    change (PParabolic.Equation.Internal.spaceTimeCylinderLpEquiv
      (D := D.carrier) hbt p.dual.q (Fclass j) :
        PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ →
          PParabolic.HilbertVec n) =ᵐ[
            PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ] _
    rw [hsourceEq]
    exact PParabolic.Equation.coe_spacetimeFluxClass_ae_eq p D b τ hbt (Fseq j)
      ((hFseq j).1.of_le (by norm_num)) (hFseq j).2
  have hsourceSections := PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hsourceRep
  have hfluxRep := PParabolic.Equation.Internal.coeFn_pFluxLp p gradientClass
  have hfluxSections := PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hfluxRep
  have hgradientSections := hGrad zLp
  have hzRep := hz.coeFn_toLp
  have hpointFlux : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b τ,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
        pFluxClass (x, t) = PParabolic.Equation.pFlux p ((zseq j t).gradientLp x) := by
    filter_upwards [hfluxSections, hgradientSections, hzRep] with t hpf hgrad hzrep
    filter_upwards [hpf, hgrad] with x hpfx hgradx
    rw [hpfx, hgradx, hzrep]
  have hsourceLambda := hLambda sourceClass
  have hfluxLambda := hLambda pFluxClass
  have hsourceLambdaEq : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b τ,
      ∀ η : PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1,
        (PParabolic.Equation.Internal.fluxFunctionalMap hn p
          D.geometry.1 D.geometry.2.2.1 b τ sourceClass) t η =
          ∫ x, inner ℝ (Fseq j (x, t.val)) (η.gradientLp x)
            ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier := by
    filter_upwards [hsourceLambda, hsourceSections] with t ht hsections
    intro η
    calc
      _ = ∫ x, inner ℝ (sourceClass (x, t)) (η.gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier := (ht η).2
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hsections] with x hx
        rw [hx]
  have hfluxLambdaEq : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b τ,
      ∀ η : PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1,
        (PParabolic.Equation.Internal.fluxFunctionalMap hn p
          D.geometry.1 D.geometry.2.2.1 b τ pFluxClass) t η =
          ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zseq j t).gradientLp x))
              (η.gradientLp x)
            ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier := by
    filter_upwards [hfluxLambda, hpointFlux] with t ht hsections
    intro η
    calc
      _ = ∫ x, inner ℝ (pFluxClass (x, t)) (η.gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier := (ht η).2
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hsections] with x hx
        rw [hx]
  have hdual : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b τ,
      ∀ η : PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1,
        dseq j t η =
          (PParabolic.Equation.Internal.fluxFunctionalMap hn p
            D.geometry.1 D.geometry.2.2.1 b τ sourceClass) t η -
          (PParabolic.Equation.Internal.fluxFunctionalMap hn p
            D.geometry.1 D.geometry.2.2.1 b τ pFluxClass) t η := by
    filter_upwards [hweak, hsourceLambdaEq, hfluxLambdaEq] with t hw hs ha
    intro η
    have hEq := hw η
    rw [hs η, ha η]
    linarith
  exact hdual


end PParabolic.Existence.Internal.Replacement
end
