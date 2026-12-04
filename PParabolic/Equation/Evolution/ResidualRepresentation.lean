/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Equation.Evolution.SpaceTimeDualOperators
import PParabolic.Equation.Operator.Euler.FluxPairing
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives

/-! Joint derivative, flux, and reaction residual representatives.-/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
open PParabolic PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution

namespace PParabolic.Equation.Internal.Evolution

section ReactionResidual
variable {n : ℕ} {D : Set (Space n)} (hn : 2 ≤ n)
  (p : Exponent) (ho : IsOpen D) (hb : Bornology.IsBounded D)
local notation "V" => DirichletSpace hn p ho hb
local notation "Vstar" => StrongDual ℝ V

/-- (manuscript, `supp:lem:test-limit`): Form the actual time-dual residual from the
supplied derivative, flux, and reaction classes. The residual has a strongly
measurable conjugate-Lp representative, and its physical flux and reaction pairings
hold for every spatial test on one common full-measure set of times.
-/
theorem exists_reaction_residual_representation
    {b T : ℝ} (_hbt : b < T)
    (d : Lp Vstar p.dual.q (timeMeasure b T))
    (Xi : Lp (HilbertVec n) p.dual.q (spaceTimeMeasure D b T))
    (r : Lp ℝ p.dual.q (spaceTimeMeasure D b T)) :
    ∃ (AF : Lp (HilbertVec n) p.dual.q (spaceTimeMeasure D b T) →L[ℝ]
        Lp Vstar p.dual.q (timeMeasure b T))
      (AR : Lp ℝ p.dual.q (spaceTimeMeasure D b T) →L[ℝ]
        Lp Vstar p.dual.q (timeMeasure b T)),
      ‖AF‖ ≤ 1 ∧
      ‖AR‖ ≤ DirichletSpace.reactionDualConstant hn p ho hb ∧
      ∃ (residual : Lp Vstar p.dual.q (timeMeasure b T))
        (residualRep : Time b T → Vstar),
        residual = d + AF Xi - AR r ∧
        MemLp residual p.dual.q (timeMeasure b T) ∧
        StronglyMeasurable residualRep ∧
        MemLp residualRep p.dual.q (timeMeasure b T) ∧
        residualRep =ᵐ[timeMeasure b T] residual ∧
        ∀ᵐ t ∂timeMeasure b T, ∀ v : V,
          Integrable (fun x => inner ℝ (Xi (x, t)) (v.gradientLp x))
            (spatialMeasure D) ∧
          Integrable (fun x => r (x, t) * v.scalarLp x) (spatialMeasure D) ∧
          residualRep t v = d t v +
            (∫ x, inner ℝ (Xi (x, t)) (v.gradientLp x) ∂spatialMeasure D) -
            (∫ x, r (x, t) * v.scalarLp x ∂spatialMeasure D) := by
  obtain ⟨AF, AR, hAF, hAR, hmaps⟩ :=
    Equation.Internal.Evolution.exists_spaceTimeDensityToDual
      (hn := hn) (p := p) (ho := ho) (hb := hb) (b := b) (T := T)
  let residual : Lp Vstar p.dual.q (timeMeasure b T) := d + AF Xi - AR r
  have hresidualMem : MemLp residual p.dual.q (timeMeasure b T) := Lp.memLp residual
  let residualRep : Time b T → Vstar := hresidualMem.1.mk residual
  have hresidualStrong : StronglyMeasurable residualRep :=
    hresidualMem.1.stronglyMeasurable_mk
  have hresidualRepMem : MemLp residualRep p.dual.q (timeMeasure b T) :=
    hresidualMem.ae_eq hresidualMem.1.ae_eq_mk
  have hresidualRepAe : residualRep =ᵐ[timeMeasure b T] residual :=
    hresidualMem.1.ae_eq_mk.symm
  have hphysical := (hmaps Xi r).2
  have hpairings : ∀ᵐ t ∂timeMeasure b T, ∀ v : V,
      Integrable (fun x => inner ℝ (Xi (x, t)) (v.gradientLp x))
        (spatialMeasure D) ∧
      Integrable (fun x => r (x, t) * v.scalarLp x) (spatialMeasure D) ∧
      residualRep t v = d t v +
        (∫ x, inner ℝ (Xi (x, t)) (v.gradientLp x) ∂spatialMeasure D) -
        (∫ x, r (x, t) * v.scalarLp x ∂spatialMeasure D) := by
    filter_upwards [hphysical, hresidualRepAe,
      Lp.coeFn_add d (AF Xi), Lp.coeFn_sub (d + AF Xi) (AR r)]
      with t ht hrep hadd hsub
    intro v
    rcases ht v with ⟨hfluxInt, hreactInt, hfluxPair, hreactPair, _heq, _hlegacy⟩
    have hresidualValue : residualRep t v = d t v + AF Xi t v - AR r t v := by
      calc
        residualRep t v = residual t v := congrArg (fun q : Vstar => q v) hrep
        _ = d t v + AF Xi t v - AR r t v := by
          change (d + AF Xi - AR r) t v = _
          rw [hsub]
          change ((d + AF Xi) t - (AR r) t) v = _
          rw [hadd]
          simp
    refine ⟨hfluxInt, hreactInt, ?_⟩
    calc
      residualRep t v = d t v + AF Xi t v - AR r t v := hresidualValue
      _ = d t v +
          (∫ x, inner ℝ (Xi (x, t)) (v.gradientLp x) ∂spatialMeasure D) -
          (∫ x, r (x, t) * v.scalarLp x ∂spatialMeasure D) := by
        rw [hfluxPair, hreactPair]
  exact ⟨AF, AR, hAF, hAR, residual, residualRep, rfl, hresidualMem,
    hresidualStrong, hresidualRepMem, hresidualRepAe, hpairings⟩

end ReactionResidual

section HomogeneousResidual
open FunctionSpaces FunctionSpaces.Evolution

/-- (manuscript, `nproof:homogeneous-replacement`), (manuscript,
`bridge:negative-part-membership`), (manuscript, `bridge:weighted-power-test`):
Build the space-time flux dual class from the supplied gradient sections and add
the original derivative as an `Lp` class. The chosen representative is strongly
measurable even though the raw derivative is only assumed `MemLp`. Its physical
pairings share one full-measure time set before the spatial test is chosen.
-/
theorem exists_homogeneous_residual_representation
    (p : Exponent) (_hp2 : 2 < p.val)
    {n : ℕ} (hn : 2 ≤ n)
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (δ τ : ℝ) (_hδτ : δ < τ)
    (u : Time δ τ → Sobolev p ho)
    (d : Time δ τ → DirichletDual hn p ho hb)
    (hu : MemLp u p.q (timeMeasure δ τ))
    (hd : MemLp d p.dual.q (timeMeasure δ τ))
    (G : Space n × Time δ τ → HilbertVec n)
    (hG : AEStronglyMeasurable G (spaceTimeMeasure D δ τ))
    (hGu : ∀ᵐ t ∂timeMeasure δ τ,
      (fun x => G (x, t)) =ᵐ[spatialMeasure D]
        ((u t).val.snd : Space n → HilbertVec n)) :
    ∃ (AF : Lp (HilbertVec n) p.dual.q (spaceTimeMeasure D δ τ) →L[ℝ]
        Lp (DirichletDual hn p ho hb) p.dual.q (timeMeasure δ τ))
      (F : Lp (HilbertVec n) p.dual.q (spaceTimeMeasure D δ τ))
      (R : Lp (DirichletDual hn p ho hb) p.dual.q (timeMeasure δ τ))
      (R0 : Time δ τ → DirichletDual hn p ho hb),
      (∀ᵐ t ∂timeMeasure δ τ,
        (fun x => F (x, t)) =ᵐ[spatialMeasure D]
          fun x => Equation.pFlux p ((u t).val.snd x)) ∧
      R = hd.toLp d + AF F ∧
      StronglyMeasurable R0 ∧
      MemLp R0 p.dual.q (timeMeasure δ τ) ∧
      R0 =ᵐ[timeMeasure δ τ] R ∧
      (∀ᵐ t ∂timeMeasure δ τ, ∀ φ : DirichletSpace hn p ho hb,
        Integrable (fun x => inner ℝ
          (Equation.pFlux p ((u t).val.snd x)) (φ.gradientLp x))
          (spatialMeasure D) ∧
        R0 t φ = d t φ +
          ∫ x, inner ℝ (Equation.pFlux p ((u t).val.snd x))
            (φ.gradientLp x) ∂spatialMeasure D) := by
  obtain ⟨_v, G', hsections⟩ :=
    FunctionSpaces.Internal.LocalEnergy.Caccioppoli.exists_full_joint_value_gradient
      hb u hu
  have hGae : G =ᵐ[spaceTimeMeasure D δ τ] G' := by
    apply FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections
      hG (Lp.aestronglyMeasurable G')
    filter_upwards [hGu, hsections] with t ht hs
    exact ht.trans hs.2.symm
  have hGM : MemLp G p.q (spaceTimeMeasure D δ τ) :=
    (Lp.memLp G').ae_eq hGae.symm
  have hflux : MemLp (fun z => Equation.pFlux p (G z)) p.dual.q
      (spaceTimeMeasure D δ τ) :=
    Equation.Internal.memLp_pFlux p hGM
  let F : Lp (HilbertVec n) p.dual.q (spaceTimeMeasure D δ τ) :=
    hflux.toLp (fun z => Equation.pFlux p (G z))
  have hFsections : ∀ᵐ t ∂timeMeasure δ τ,
      (fun x => F (x, t)) =ᵐ[spatialMeasure D]
        fun x => Equation.pFlux p ((u t).val.snd x) := by
    filter_upwards [
      FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections
        hflux.coeFn_toLp,
      hGu] with t htF htG
    filter_upwards [htF, htG.fun_comp (Equation.pFlux p)] with x hxF hxG
    exact hxF.trans hxG
  obtain ⟨AF, _AR, _hAFnorm, _hARnorm, hsectionsAF⟩ :=
    Equation.Internal.Evolution.exists_spaceTimeDensityToDual
      (hn := hn) (p := p) (ho := ho) (hb := hb) (b := δ) (T := τ)
  have hphysical := (hsectionsAF F
    (0 : Lp ℝ p.dual.q (spaceTimeMeasure D δ τ))).2
  let R : Lp (DirichletDual hn p ho hb) p.dual.q (timeMeasure δ τ) :=
    hd.toLp d + AF F
  have hRmem : MemLp R p.dual.q (timeMeasure δ τ) := Lp.memLp R
  let R0 : Time δ τ → DirichletDual hn p ho hb := hRmem.1.mk R
  have hR0strong : StronglyMeasurable R0 := hRmem.1.stronglyMeasurable_mk
  have hR0mem : MemLp R0 p.dual.q (timeMeasure δ τ) :=
    hRmem.ae_eq hRmem.1.ae_eq_mk
  have hR0ae : R0 =ᵐ[timeMeasure δ τ] R := hRmem.1.ae_eq_mk.symm
  have hpairings : ∀ᵐ t ∂timeMeasure δ τ, ∀ φ : DirichletSpace hn p ho hb,
      Integrable (fun x => inner ℝ
        (Equation.pFlux p ((u t).val.snd x)) (φ.gradientLp x))
        (spatialMeasure D) ∧
      R0 t φ = d t φ +
        ∫ x, inner ℝ (Equation.pFlux p ((u t).val.snd x))
          (φ.gradientLp x) ∂spatialMeasure D := by
    filter_upwards [hphysical, hFsections, hR0ae, hd.coeFn_toLp,
      Lp.coeFn_add (hd.toLp d) (AF F)] with t hphys hF hR0 hdrep hadd
    intro φ
    have hsec : (fun x => inner ℝ (F (x, t)) (φ.gradientLp x)) =ᵐ[spatialMeasure D]
        fun x => inner ℝ (Equation.pFlux p ((u t).val.snd x)) (φ.gradientLp x) := by
      filter_upwards [hF] with x hx
      rw [hx]
    have hfluxInt := (hphys φ).1.congr hsec
    have hfluxPair : AF F t φ =
        ∫ x, inner ℝ (Equation.pFlux p ((u t).val.snd x))
          (φ.gradientLp x) ∂spatialMeasure D := by
      calc
        AF F t φ = ∫ x, inner ℝ (F (x, t)) (φ.gradientLp x)
            ∂spatialMeasure D := (hphys φ).2.2.1
        _ = ∫ x, inner ℝ (Equation.pFlux p ((u t).val.snd x))
            (φ.gradientLp x) ∂spatialMeasure D := integral_congr_ae hsec
    have hRval : R0 t φ = d t φ + AF F t φ := by
      calc
        R0 t φ = R t φ := congrArg (fun q : DirichletDual hn p ho hb => q φ) hR0
        _ = (hd.toLp d t) φ + AF F t φ := by
          change ((hd.toLp d + AF F) t) φ = _
          rw [hadd]
          simp
        _ = d t φ + AF F t φ := by rw [hdrep]
    refine ⟨hfluxInt, ?_⟩
    calc
      R0 t φ = d t φ + AF F t φ := hRval
      _ = d t φ + ∫ x, inner ℝ (Equation.pFlux p ((u t).val.snd x))
          (φ.gradientLp x) ∂spatialMeasure D := by rw [hfluxPair]
  exact ⟨AF, F, R, R0, hFsections, rfl, hR0strong, hR0mem, hR0ae, hpairings⟩

end HomogeneousResidual

end PParabolic.Equation.Internal.Evolution
end
