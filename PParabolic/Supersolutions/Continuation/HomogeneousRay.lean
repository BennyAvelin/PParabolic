/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.API.ExponentGuards
import PParabolic.Capacity.Infrastructure.Necessity.RestrictedDensityHeightCapacity
public import PParabolic.Equation.Evolution.Equation
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Existence.Evolution.HomogeneousSemigroup
import PParabolic.Existence.Reaction.HomogeneousBoundsProvider
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceGraphGradientBound
import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.SourceResidual
import PParabolic.Regularity.Degenerate.ForcedFlux.SignedJoint
import PParabolic.Obstacle.Penalty.Sufficiency.ZeroTraceHorizonGluing
import PParabolic.Analysis.SmoothApproximation.SpatialSectionsNorm
import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonFutureGradientIdentities
import PParabolic.Existence.Reaction.SupplementRepresentatives.Compatibility
import PParabolic.GeneralReference.Continuation.ZeroReferenceValues

/-! Homogeneous semigroup continuation with globally controlled ray data.-/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace PParabolic.Supersolutions.Internal.Continuation

private theorem ae_product_eq_of_sections {n : ℕ}
    {D : Set (PParabolic.Space n)} {b T : ℝ} {E : Type*}
    [NormedAddCommGroup E]
    {f g : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → E}
    (hf : AEStronglyMeasurable f
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hg : AEStronglyMeasurable g
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (h : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, f (x,t) = g (x,t)) :
    f =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T] g := by
  have hm : MeasurableSet {y | hf.mk f y = hg.mk g y} :=
    hf.stronglyMeasurable_mk.measurableSet_eq_fun hg.stronglyMeasurable_mk
  have hh : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        hf.mk f (x,t) = hg.mk g (x,t) := by
    filter_upwards [h,
      Measure.ae_ae_of_ae_prod
        (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hf.ae_eq_mk),
      Measure.ae_ae_of_ae_prod
        (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hg.ae_eq_mk)]
      with t ht hft hgt
    filter_upwards [ht, hft, hgt] with x hx hfx hgx
    exact hfx.symm.trans (hx.trans hgx)
  have hmk : hf.mk f =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T]
      hg.mk g := (Measure.ae_prod_iff_ae_ae hm).2 ((Measure.ae_ae_comm hm).2 hh)
  exact hf.ae_eq_mk.trans (hmk.trans hg.ae_eq_mk.symm)

/-- The zero reaction satisfies the bounded nonincreasing condition on every
domain and time interval.-/
theorem homogeneous_zero_reaction {n : ℕ}
    (D : Set (PParabolic.Space n)) (b T : ℝ) :
    PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T 0
      (fun _ _ _ => (0 : ℝ)) := by
  refine ⟨⟨fun _ => measurable_const.nullMeasurable,
    Filter.Eventually.of_forall fun _ => continuous_const⟩, ?_⟩
  filter_upwards with y
  exact ⟨fun _ => by simp, antitone_const⟩

private theorem homogeneous_ray_raw_gluing {n : ℕ}
    (p : PParabolic.Exponent) (D : PParabolic.GeneralReference.ReferenceDomain n)
    (τ : ℝ)
    (P : ∀ S : ℝ, τ < S → PParabolic.FunctionSpaces.Evolution.HPath D.carrier τ S)
    (hcompat : ∀ S₁ (h₁ : τ < S₁) S₂ (h₂ : τ < S₂)
      (t : ℝ) (hτt : τ ≤ t) (ht₁ : t ≤ S₁) (ht₂ : t ≤ S₂),
      P S₁ h₁ ⟨t, hτt, ht₁⟩ = P S₂ h₂ ⟨t, hτt, ht₂⟩)
    (U : ∀ S : ℝ, τ < S → PParabolic.Space n × ℝ → ℝ)
    (H : ∀ S : ℝ, τ < S → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hUm : ∀ S hS, AEStronglyMeasurable (U S hS)
      (volume.restrict (PParabolic.spaceTimeCylinder D.carrier τ S)))
    (hshare : ∀ S hS, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ S,
      (fun x => U S hS (x, t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        (P S hS).interior t)
    (henergy : ∀ S hS,
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier τ S
        (U S hS) (H S hS)) :
    ∃ v K,
      AEStronglyMeasurable v (volume.restrict (D.carrier ×ˢ Ioi τ)) ∧
      (∀ S hS, v =ᵐ[volume.restrict
        (PParabolic.spaceTimeCylinder D.carrier τ S)] (U S hS)) ∧
      PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
        (D.carrier ×ˢ Ioi τ) v ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
        (D.carrier ×ˢ Ioi τ) v K ∧
      (∀ S hS, K =ᵐ[volume.restrict
        (PParabolic.spaceTimeCylinder D.carrier τ S)] (H S hS)) := by
  have hD : IsOpen D.carrier := D.geometry.1
  obtain ⟨v, hvm, hVeq⟩ :=
    PParabolic.Capacity.Internal.Necessity.compatible_energy_paths_measurable_glue
      D.carrier hD τ τ P hcompat U hUm hshare
  obtain ⟨hlocal, K, hcoherent⟩ :=
    PParabolic.Capacity.Internal.Necessity.finite_energy_representative_local
      p D.carrier hD τ τ v U hvm hVeq (fun S hS => ⟨H S hS, henergy S hS⟩)
  have hGradEq :=
    (PParabolic.Capacity.Internal.Necessity.coherent_gradient_pairing_on_horizons
      p D.carrier hD τ τ v K U H hlocal hcoherent hVeq henergy).1
  exact ⟨v, K, hvm, hVeq, hlocal, hcoherent, hGradEq⟩


/-- Almost-everywhere bounds on time sections imply the corresponding bounds
for product measure when the function is strongly measurable.-/
theorem ae_bounds_of_sections {n : ℕ}
    {D : Set (PParabolic.Space n)} {b T M : ℝ}
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (D ×ˢ Ioo b T)))
    (hsections : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ∀ᵐ x ∂volume.restrict D, 0 ≤ u (x,t) ∧ u (x,t) ≤ M) :
    ∀ᵐ y ∂volume.restrict (D ×ˢ Ioo b T),
      0 ≤ u y ∧ u y ≤ M := by
  let μ : Measure (PParabolic.Space n) := volume.restrict D
  let ν : Measure ℝ := volume.restrict (Ioo b T)
  have hμν : μ.prod ν = volume.restrict (D ×ˢ Ioo b T) := by
    dsimp [μ, ν]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have huProd : AEStronglyMeasurable u (μ.prod ν) := by
    rw [hμν]
    exact hu
  let u' := huProd.mk u
  have hu'm : Measurable u' := huProd.stronglyMeasurable_mk.measurable
  have hu'ae : u' =ᵐ[μ.prod ν] u := huProd.ae_eq_mk.symm
  have hu'sections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, u' (x,t) = u (x,t) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae
        hu'ae)
  have hs' : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ,
      0 ≤ u' (x,t) ∧ u' (x,t) ≤ M := by
    filter_upwards [hsections, hu'sections] with t ht hr
    filter_upwards [ht, hr] with x hx heq
    rw [heq]
    exact hx
  have hset : MeasurableSet {y : PParabolic.Space n × ℝ |
      0 ≤ u' y ∧ u' y ≤ M} :=
    (measurableSet_le measurable_const hu'm).inter
      (measurableSet_le hu'm measurable_const)
  have hprod := (Measure.ae_prod_iff_ae_ae hset).mpr
    ((Measure.ae_ae_comm hset).mpr hs')
  have huBound : ∀ᵐ y ∂μ.prod ν, 0 ≤ u y ∧ u y ≤ M := by
    filter_upwards [hprod, hu'ae] with y hy heq
    rw [← heq]
    exact hy
  rw [hμν] at huBound
  exact huBound


private theorem homogeneous_ray_finite_data {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (τ M : ℝ)
    (_hM : 0 ≤ M) (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ g x ∧ g x ≤ M) :
    ∃ z : ∀ S : ℝ, τ < S →
        PParabolic.FunctionSpaces.Evolution.Time τ S →
          PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1,
    ∃ U : ∀ S : ℝ, τ < S → PParabolic.Space n × ℝ → ℝ,
    ∃ H : ∀ S : ℝ, τ < S → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      (∀ S (hτS : τ < S),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier τ S
          (U S hτS) (H S hτS)) ∧
      (∀ S (hτS : τ < S),
        MemLp (z S hτS) p.q
          (PParabolic.FunctionSpaces.Evolution.timeMeasure τ S)) ∧
      (∀ S (hτS : τ < S),
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ S,
          PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
              ((PParabolic.isEnergyExponent_iff n p).1
                (PParabolic.IsWienerExponent.isEnergyExponent hn p hp)) (z S hτS t) =
            (PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hτS).interior t) ∧
      (∀ S (hτS : τ < S),
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ S,
          ((z S hτS t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[
              PParabolic.FunctionSpaces.spatialMeasure D.carrier]
            (PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hτS).interior t) ∧
      (∀ S (hτS : τ < S),
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ S,
          (fun x => U S hτS (x, t.val)) =ᵐ[
              PParabolic.FunctionSpaces.spatialMeasure D.carrier]
            (PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hτS).interior t ∧
          (fun x => H S hτS (x, t.val)) =ᵐ[
              PParabolic.FunctionSpaces.spatialMeasure D.carrier]
            ((z S hτS t).gradientLp :
                PParabolic.Space n → PParabolic.HilbertVec n)) ∧
      (∀ S (hτS : τ < S),
        PParabolic.FunctionSpaces.Evolution.HasEnergyIdentity p
          (fun _ _ _ => (0 : ℝ))
          (PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hτS)
          (fun y => U S hτS (y.1, y.2.val))
          (fun y => H S hτS (y.1, y.2.val))) ∧
      (∀ S (hτS : τ < S)
          (t : PParabolic.FunctionSpaces.Evolution.ClosedTime τ S),
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
          0 ≤ PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hτS t x ∧
            PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hτS t x ≤ M) ∧
      (∀ S (hτS : τ < S)
          (φ : PParabolic.Analysis.smoothTestSubmodule
            (PParabolic.spaceTimeCylinder D.carrier τ S)),
        Integrable
          (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (U S hτS) (H S hτS) φ.val)
          (volume.restrict (PParabolic.spaceTimeCylinder D.carrier τ S)) ∧
        (∫ y in PParabolic.spaceTimeCylinder D.carrier τ S,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (U S hτS) (H S hτS) φ.val y) = 0) := by
  classical
  let hpE := PParabolic.IsWienerExponent.isEnergyExponent hn p hp
  have hpLow : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val :=
    (PParabolic.isEnergyExponent_iff n p).1 hpE
  have hreaction (S : ℝ) (hτS : τ < S) :=
    homogeneous_zero_reaction D.carrier τ S
  have htuple (S : ℝ) (hτS : τ < S) :=
    (PParabolic.Equation.Evolution.homogeneousPath_spec hn p hp D τ g S hτS).2
  choose z d U₀ G₀ hW _hrep _henergy using htuple
  have hscalarValue (S : ℝ) (hτS : τ < S) :
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ S,
        ((z S hτS t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          (PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hτS).interior t := by
    have hfull := (hW S hτS).toFullEnergyWitness hpLow
    simpa only [PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_fst]
      using hfull.2.2.1
  have hraw (S : ℝ) (hτS : τ < S) :
      ∃ U H,
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier τ S U H ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ S,
          (fun x => U (x, t.val)) =ᵐ[
              PParabolic.FunctionSpaces.spatialMeasure D.carrier]
            (PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hτS).interior t ∧
          (fun x => H (x, t.val)) =ᵐ[
              PParabolic.FunctionSpaces.spatialMeasure D.carrier]
            ((z S hτS t).gradientLp :
              PParabolic.Space n → PParabolic.HilbertVec n)) := by
    obtain ⟨U, H, hE, hshare, _hforcing, _hpositive⟩ :=
      (hW S hτS).exists_forced_raw_joint_equation hpLow hτS (hreaction S hτS)
    exact ⟨U, H, hE, hshare⟩
  choose U H hEnergy hshare using hraw
  have hmeasure (S : ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier τ S =
        volume.restrict (PParabolic.spaceTimeCylinder D.carrier τ S) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hEnergyId (S : ℝ) (hτS : τ < S) :
      PParabolic.FunctionSpaces.Evolution.HasEnergyIdentity p
        (fun _ _ _ => (0 : ℝ))
        (PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hτS)
        (fun y => U S hτS (y.1, y.2.val))
        (fun y => H S hτS (y.1, y.2.val)) := by
    have hUmP : MemLp
        (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time τ S =>
          U S hτS (y.1, y.2.val)) p.q
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier τ S) :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff
        (D := D.carrier) (b := τ) (T := S) (f := U S hτS)).mpr
        (hEnergy S hτS).value_memLp
    have hHm : MemLp
        (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time τ S =>
          H S hτS (y.1, y.2.val)) p.q
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier τ S) :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff
        (D := D.carrier) (b := τ) (T := S) (f := H S hτS)).mpr
        (hEnergy S hτS).gradient_memLp
    obtain ⟨U₂, H₂, hrep₂, hUm₂, _hHm₂⟩ :=
      PParabolic.FunctionSpaces.Internal.Evolution.exists_joint_representatives
        (PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hτS) (z S hτS) (hW S hτS).1
    have hUeq := ae_product_eq_of_sections
      hUmP.aestronglyMeasurable hrep₂.1 (by
        filter_upwards [hshare S hτS, hrep₂.2.2] with t hraw hcanonical
        exact hraw.1.trans hcanonical.1.symm)
    have hUnorm : ∀ᵐ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time τ S
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier τ S,
        ‖U₂ y‖ = ‖U S hτS (y.1, y.2.val)‖ :=
      hUeq.symm.mono fun _ hy => congrArg norm hy
    have hUm : MemLp
        (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time τ S =>
          U S hτS (y.1, y.2.val)) 2
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier τ S) :=
      hUm₂.congr_norm hUmP.aestronglyMeasurable hUnorm
    have hrep : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p
        D.geometry.1 D.geometry.2.2.1
        (PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hτS)
        (z S hτS)
        (fun y => U S hτS (y.1, y.2.val))
        (fun y => H S hτS (y.1, y.2.val)) :=
      ⟨hUm.aestronglyMeasurable, hHm.aestronglyMeasurable, hshare S hτS⟩
    exact (hW S hτS).has_energy_identity hpLow hτS (hreaction S hτS)
      hrep hUm hHm
  have hbound (S : ℝ) (hτS : τ < S)
      (t : PParabolic.FunctionSpaces.Evolution.ClosedTime τ S) :
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
        0 ≤ PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hτS t x ∧
          PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hτS t x ≤ M := by
    have hpLow : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val :=
      (PParabolic.isEnergyExponent_iff n p).1 (PParabolic.IsWienerExponent.isEnergyExponent hn p hp)
    have hsol := (PParabolic.Equation.Evolution.homogeneousPath_spec hn p hp D τ g S hτS).1
    exact PParabolic.Existence.Internal.Evolution.HomogeneousBoundsProvider.homogeneous_evolution_bounds
      n hn p hpLow D.carrier D.geometry.1 D.geometry.2.2.1 D.geometry.2.2.2 τ S hτS M g hg
      (PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hτS)
      (PParabolic.Equation.Evolution.homogeneousPath_spec hn p hp D τ g S hτS).1 t
  have hpositive (S : ℝ) (hτS : τ < S)
      (φ : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.spaceTimeCylinder D.carrier τ S)) :
      Integrable
        (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (U S hτS) (H S hτS) φ.val)
        (volume.restrict (PParabolic.spaceTimeCylinder D.carrier τ S)) ∧
      (∫ y in PParabolic.spaceTimeCylinder D.carrier τ S,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (U S hτS) (H S hτS) φ.val y) = 0 := by
    have hwit := hW S hτS
    let zSob : PParabolic.FunctionSpaces.Evolution.Time τ S →
        PParabolic.Sobolev p D.geometry.1 := fun t =>
      PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap
        (z S hτS t)
    have hfull := hwit.toFullEnergyWitness hpLow
    have hf0 : MemLp
        (fun _ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time τ S =>
          (0 : ℝ)) ⊤
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier τ S) :=
      MemLp.zero
    have hforced : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation
        hn p D.geometry.1 D.geometry.2.2.1 hpLow
        (fun _ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time τ S =>
          (0 : ℝ)) zSob (d S hτS) := by
      filter_upwards [hwit.2.2.2.2] with t ht
      intro v
      simpa [zSob,
        PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using ht v
    have hshareFull : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ S,
        (fun x => U S hτS (x, t.val)) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          (PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hτS).interior t ∧
        (fun x => H S hτS (x, t.val)) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          ((zSob t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) := by
      filter_upwards [hshare S hτS] with t ht
      exact ⟨ht.1, by simpa [zSob] using ht.2⟩
    have hSigned :=
      PParabolic.Regularity.Internal.Necessity.fullEnergy_forced_joint_equation
        hn p D.geometry.1 D.geometry.2.2.1 hpLow hτS
        (PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hτS) (zSob) (d S hτS)
        hfull (fun _ => (0 : ℝ)) hf0 hforced (U S hτS) (H S hτS)
        (hEnergy S hτS) hshareFull φ
    have hCM := hmeasure S
    have hIntegrable : Integrable
        (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (U S hτS) (H S hτS) φ.val)
        (volume.restrict (PParabolic.spaceTimeCylinder D.carrier τ S)) := by
      rw [← hCM]
      exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand
        (h := hEnergy S hτS) D.geometry.2.2.1
        φ.property.1 φ.property.2.1
    refine ⟨hIntegrable, ?_⟩
    calc
      (∫ y in PParabolic.spaceTimeCylinder D.carrier τ S,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (U S hτS) (H S hτS) φ.val y) =
        ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time τ S,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (U S hτS) (H S hτS) φ.val (y.1, y.2.val)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier τ S := by
            rw [← hCM]
            exact (PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure
              D.carrier τ S _).symm
      _ = 0 := by
        simpa [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand] using hSigned
  exact ⟨z, U, H, hEnergy,
    (fun S hS => (hW S hS).1),
    (fun S hS => (hW S hS).2.2.1),
    hscalarValue, hshare, hEnergyId, hbound, hpositive⟩


private theorem homogeneous_ray_horizon_gradient_bound {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (τ : ℝ)
    (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (U : ∀ S : ℝ, τ < S → PParabolic.Space n × ℝ → ℝ)
    (H : ∀ S : ℝ, τ < S → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hEnergy : ∀ S (hτS : τ < S),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier τ S
        (U S hτS) (H S hτS))
    (hEnergyId : ∀ S (hτS : τ < S),
      PParabolic.FunctionSpaces.Evolution.HasEnergyIdentity p
        (fun _ _ _ => (0 : ℝ))
        (PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hτS)
        (fun y => U S hτS (y.1, y.2.val))
        (fun y => H S hτS (y.1, y.2.val))) :
    ∀ S (hτS : τ < S),
      Integrable (fun y => ‖H S hτS y‖ ^ p.val)
        (volume.restrict (D.carrier ×ˢ Ioo τ S)) ∧
      (∫ y in D.carrier ×ˢ Ioo τ S, ‖H S hτS y‖ ^ p.val) ≤
        ‖g‖ ^ 2 / 2 := by
  intro S hτS
  let Hs : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time τ S →
      PParabolic.HilbertVec n := fun y => H S hτS (y.1, y.2.val)
  have hraw := hEnergy S hτS
  have hHm : MemLp Hs p.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier τ S) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff
      (D := D.carrier) (b := τ) (T := S) (f := H S hτS)).mpr
      hraw.gradient_memLp
  have hpowInt : Integrable (fun y => ‖Hs y‖ ^ p.val)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier τ S) := by
    have h := hHm.integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
    simpa only [PParabolic.Exponent.q_toReal] using h
  have hiter :
      (∫ t, ∫ x, ‖Hs (x,t)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ S) =
      ∫ y, ‖Hs y‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier τ S := by
    simpa only [PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure] using
      (integral_prod_symm _ hpowInt).symm
  have htime :
      PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
          (PParabolic.FunctionSpaces.Evolution.initialTime hτS)
          (PParabolic.FunctionSpaces.Evolution.terminalTime hτS) =
        PParabolic.FunctionSpaces.Evolution.timeMeasure τ S := by
    have hs : PParabolic.FunctionSpaces.Internal.Evolution.timeSlice
        (PParabolic.FunctionSpaces.Evolution.initialTime hτS)
        (PParabolic.FunctionSpaces.Evolution.terminalTime hτS) = Set.univ := by
      ext t
      change τ < t.val ∧ t.val ≤ S ↔ True
      exact ⟨fun _ => trivial, fun _ => ⟨t.property.1, t.property.2.le⟩⟩
    rw [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure, hs,
      Measure.restrict_univ]
  let t₀ := PParabolic.FunctionSpaces.Evolution.initialTime hτS
  let t₁ := PParabolic.FunctionSpaces.Evolution.terminalTime hτS
  have hidentity := (hEnergyId S hτS) t₀ t₁ hτS.le
  have hinitial := (PParabolic.Equation.Evolution.homogeneousPath_spec hn p hp D τ g S hτS).1.1
  have hidentity' :
      ‖PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hτS t₁‖ ^ 2 / 2 +
        (∫ t, ∫ x, ‖Hs (x,t)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure t₀ t₁) =
        ‖g‖ ^ 2 / 2 := by
    simpa [t₀, t₁, hinitial] using hidentity
  have hslice :
      (∫ t, ∫ x, ‖Hs (x,t)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure t₀ t₁) ≤
        ‖g‖ ^ 2 / 2 := by
    have hnonneg : 0 ≤ (∫ t, ∫ x, ‖Hs (x,t)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure t₀ t₁) :=
      integral_nonneg fun t => integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
    have hpath : 0 ≤ ‖PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hτS t₁‖ ^ 2 / 2 :=
      by positivity
    linarith [hidentity', hpath]
  have hslice' :
      (∫ t, ∫ x, ‖Hs (x,t)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ S) ≤
        ‖g‖ ^ 2 / 2 := by
    simpa only [t₀, t₁, htime] using hslice
  have hCM :
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier τ S =
        volume.restrict (PParabolic.spaceTimeCylinder D.carrier τ S) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hiterRaw :
      (∫ t, ∫ x, ‖Hs (x,t)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ S) =
      ∫ y in D.carrier ×ˢ Ioo τ S, ‖H S hτS y‖ ^ p.val := by
    calc
      _ = ∫ y, ‖Hs y‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier τ S := hiter
      _ = ∫ y, ‖H S hτS y‖ ^ p.val
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier τ S :=
        PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure
          D.carrier τ S (fun y => ‖H S hτS y‖ ^ p.val)
      _ = _ := by rw [hCM]; rfl
  have hInt : Integrable (fun y => ‖H S hτS y‖ ^ p.val)
      (volume.restrict (D.carrier ×ˢ Ioo τ S)) := by
    have hbase : Integrable (fun y => ‖H S hτS y‖ ^ p.val)
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier τ S) := by
      simpa only [PParabolic.Exponent.q_toReal] using
        (hraw.gradient_memLp.integrable_norm_rpow
          (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top)
    rw [hCM] at hbase
    simpa [PParabolic.spaceTimeCylinder] using hbase
  exact ⟨hInt, by simpa only [hiterRaw] using hslice'⟩

/-- one selected semigroup ray agrees with the prescribed finite-horizon paths,
whose evolution witnesses and energy identities are retained horizon by horizon.-/
theorem exists_homogeneous_ray_path {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (τ : ℝ)
    (g : PParabolic.FunctionSpaces.ValueLp D.carrier) :
    ∃ V : Set.Ici τ → PParabolic.FunctionSpaces.ValueLp D.carrier,
      V (⟨τ, show τ ≤ τ from le_rfl⟩ : Set.Ici τ) = g ∧ Continuous V ∧
      (∀ t : Set.Ici τ, V t = PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D τ
        ⟨t.val - τ, Set.mem_Ici.mpr (sub_nonneg.mpr (Set.mem_Ici.mp t.property))⟩ g) ∧
      (∀ S (hτS : τ < S),
        ∃ z : PParabolic.FunctionSpaces.Evolution.Time τ S →
            PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1,
          ∃ d : PParabolic.FunctionSpaces.Evolution.Time τ S →
              PParabolic.FunctionSpaces.Evolution.DirichletDual hn p D.geometry.1 D.geometry.2.2.1,
            ∃ U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time τ S → ℝ,
              ∃ G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time τ S →
                  PParabolic.HilbertVec n,
                PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p
                  D.geometry.1 D.geometry.2.2.1
                  (PParabolic.IsWienerExponent.isEnergyExponent hn p hp)
                  (fun _ _ _ => 0)
                  (PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hτS) z d ∧
                PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p
                  D.geometry.1 D.geometry.2.2.1
                  (PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hτS) z U G ∧
                PParabolic.FunctionSpaces.Evolution.HasEnergyIdentity p
                  (fun _ _ _ => 0)
                  (PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hτS) U G ∧
                (∀ t : PParabolic.FunctionSpaces.Evolution.Time τ S,
                  V ⟨t.val, Set.mem_Ici.mpr (Set.mem_Ioo.mp t.property).1.le⟩ =
                    PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hτS
                      (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) := by
  classical
  let V : Set.Ici τ → PParabolic.FunctionSpaces.ValueLp D.carrier := fun t =>
    PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D τ
      ⟨t.val - τ, Set.mem_Ici.mpr (sub_nonneg.mpr (Set.mem_Ici.mp t.property))⟩ g
  have harg : Continuous (fun t : Set.Ici τ =>
      (⟨t.val - τ,
        Set.mem_Ici.mpr (sub_nonneg.mpr (Set.mem_Ici.mp t.property))⟩ :
        Set.Ici (0 : ℝ))) :=
    (continuous_subtype_val.sub continuous_const).subtype_mk
      (fun t => sub_nonneg.mpr (Set.mem_Ici.mp t.property))
  have hcont : Continuous V :=
    (PParabolic.Equation.Evolution.continuous_homogeneousSemigroup hn p hp D τ g).comp harg
  have hinit : V (⟨τ, show τ ≤ τ from le_rfl⟩ : Set.Ici τ) = g := by
    have hzero : (⟨τ - τ, Set.mem_Ici.mpr (by norm_num)⟩ : Set.Ici (0 : ℝ)) =
        ⟨0, Set.mem_Ici.mpr (by norm_num)⟩ := Subtype.ext (by ring)
    simpa [V, hzero] using PParabolic.Equation.Evolution.homogeneousSemigroup_zero hn p hp D τ g
  have hpath (S : ℝ) (hτS : τ < S)
      (t : PParabolic.FunctionSpaces.Evolution.Time τ S) :
      V ⟨t.val, Set.mem_Ici.mpr (Set.mem_Ioo.mp t.property).1.le⟩ =
        PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hτS
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
    have htmem : τ < t.val ∧ t.val < S := Set.mem_Ioo.mp t.property
    let R : ℝ := τ + (t.val - τ) + 1
    have hτR : τ < R := by
      dsimp [R]
      have hδ : 0 < t.val - τ := sub_pos.mpr htmem.1
      linarith
    let r : PParabolic.FunctionSpaces.Evolution.ClosedTime τ R :=
      ⟨τ + (t.val - τ), by linarith [htmem.1], by dsimp [R]; linarith
        ⟩
    have hsem : V ⟨t.val, Set.mem_Ici.mpr htmem.1.le⟩ =
        PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g R hτR r := by
      dsimp [V, R, r]
      unfold PParabolic.Equation.Evolution.homogeneousSemigroup
      rfl
    let C : ℝ := min S R
    have hτC : τ < C := lt_min hτS hτR
    have hCS : C ≤ S := min_le_left _ _
    have hCR : C ≤ R := min_le_right _ _
    have htimeS : τ + (t.val - τ) ≤ S := by
      have ht : τ + (t.val - τ) = t.val := by ring
      rw [ht]
      exact htmem.2.le
    have htimeR : τ + (t.val - τ) ≤ R := by dsimp [R]; linarith
    let c : PParabolic.FunctionSpaces.Evolution.ClosedTime τ C :=
      ⟨τ + (t.val - τ), by linarith [htmem.1], le_min htimeS htimeR⟩
    have hsmallS := PParabolic.Equation.Evolution.homogeneousPath_compatible hn p hp D τ C S hτC hCS g c
    have hsmallR := PParabolic.Equation.Evolution.homogeneousPath_compatible hn p hp D τ C R hτC hCR g c
    have hS : PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g C hτC c =
        PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hτS
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
      simpa [c, PParabolic.FunctionSpaces.Evolution.Time.toClosed,
        add_sub_cancel_left] using hsmallS
    have hR' : PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g C hτC c =
        PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g R hτR r := by
      simpa [c, r] using hsmallR
    calc
      V ⟨t.val, Set.mem_Ici.mpr htmem.1.le⟩ =
          PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g R hτR r := hsem
      _ = PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g C hτC c := hR'.symm
      _ = PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hτS
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := hS
  refine ⟨V, hinit, hcont, ?_, ?_⟩
  · intro t
    rfl
  intro S hτS
  obtain ⟨_hsol, htuple⟩ := PParabolic.Equation.Evolution.homogeneousPath_spec hn p hp D τ g S hτS
  obtain ⟨z, d, U, G, hw, hrep, he⟩ := htuple
  refine ⟨z, d, U, G, hw, hrep, he, ?_⟩
  intro t
  exact hpath S hτS t

/-- the fixed homogeneous semigroup ray has one global raw value and gradient,
the sharp global gradient budget, every finite-horizon weak equation, and the
same pointwise H-energy bound. This supporting export is completed by the
full zero-trace profile in `exists_bounded_homogeneous_ray`.-/
theorem exists_bounded_homogeneous_ray_joint_fields {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (τ M : ℝ)
    (hM : 0 ≤ M) (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ g x ∧ g x ≤ M) :
    ∃ V : Set.Ici τ → PParabolic.FunctionSpaces.ValueLp D.carrier,
      V (⟨τ, show τ ≤ τ from le_rfl⟩ : Set.Ici τ) = g ∧ Continuous V ∧
      (∀ t : Set.Ici τ,
        V t = PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D τ
          ⟨t.val - τ,
            Set.mem_Ici.mpr (sub_nonneg.mpr (Set.mem_Ici.mp t.property))⟩ g) ∧
      (∀ t : Set.Ici τ,
        ‖V t‖ ^ 2 / 2 ≤ ‖g‖ ^ 2 / 2) ∧
      ∃ v : PParabolic.Space n × ℝ → ℝ,
      ∃ K : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        AEStronglyMeasurable v (volume.restrict (D.carrier ×ˢ Ioi τ)) ∧
        PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev
          p (D.carrier ×ˢ Ioi τ) v ∧
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient
          p (D.carrier ×ˢ Ioi τ) v K ∧
      (∀ S (hτS : τ < S),
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier τ S v K ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ S,
            (fun x => v (x,t.val)) =ᵐ[
                PParabolic.FunctionSpaces.spatialMeasure D.carrier]
              (PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hτS).interior t) ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule
              (PParabolic.spaceTimeCylinder D.carrier τ S),
            Integrable
              (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v K φ.val)
              (volume.restrict
                (PParabolic.spaceTimeCylinder D.carrier τ S)) ∧
            (∫ y in PParabolic.spaceTimeCylinder D.carrier τ S,
              PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v K φ.val y) = 0) ∧
        (∀ᵐ y ∂volume.restrict (D.carrier ×ˢ Ioi τ),
          0 ≤ v y ∧ v y ≤ M) ∧
        MemLp K p.q (volume.restrict (D.carrier ×ˢ Ioi τ)) ∧
        (∫⁻ y, ‖K y‖ₑ ^ p.val ∂volume.restrict (D.carrier ×ˢ Ioi τ)) ≤
          ENNReal.ofReal (‖g‖ ^ 2 / 2) := by
  classical
  obtain ⟨V, hVτ, hVcont, hVsemigroup, hpathFacts⟩ :=
    exists_homogeneous_ray_path hn p hp D τ g
  obtain ⟨z, U, H, hEnergy, hzMem, hzValue, hscalarPath, hshare, hEnergyId,
      hpathBounds, hpositive⟩ :=
    homogeneous_ray_finite_data hn p hp D τ M hM g hg
  have hPcompat : ∀ S₁ (h₁ : τ < S₁) S₂ (h₂ : τ < S₂)
      (t : ℝ) (hτt : τ ≤ t) (ht₁ : t ≤ S₁) (ht₂ : t ≤ S₂),
      PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S₁ h₁
          ⟨t, hτt, ht₁⟩ =
        PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S₂ h₂
          ⟨t, hτt, ht₂⟩ := by
    intro S₁ h₁ S₂ h₂ t hτt ht₁ ht₂
    let C := min S₁ S₂
    have hτC : τ < C := lt_min h₁ h₂
    have hC₁ : C ≤ S₁ := min_le_left _ _
    have hC₂ : C ≤ S₂ := min_le_right _ _
    let c : PParabolic.FunctionSpaces.Evolution.ClosedTime τ C :=
      ⟨t, hτt, le_min ht₁ ht₂⟩
    have h₁' := PParabolic.Equation.Evolution.homogeneousPath_compatible hn p hp D τ C S₁
      hτC hC₁ g c
    have h₂' := PParabolic.Equation.Evolution.homogeneousPath_compatible hn p hp D τ C S₂
      hτC hC₂ g c
    exact h₁'.symm.trans h₂'
  have hUm (S : ℝ) (hS : τ < S) :
      AEStronglyMeasurable (U S hS)
        (volume.restrict (PParabolic.spaceTimeCylinder D.carrier τ S)) := by
    rw [← (by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
        Measure.prod_restrict, ← Measure.volume_eq_prod]
      rfl : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
          D.carrier τ S = volume.restrict
            (PParabolic.spaceTimeCylinder D.carrier τ S))]
    exact (hEnergy S hS).value_memLp.aestronglyMeasurable
  have hmeasure (S : ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier τ S =
        volume.restrict (PParabolic.spaceTimeCylinder D.carrier τ S) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  obtain ⟨v, K, hvmeas, hvEq, hlocal, hcoherent, hGradEq⟩ :=
    homogeneous_ray_raw_gluing p D τ
      (fun S hS => PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hS)
      (by
        intro S₁ h₁ S₂ h₂ t hτt ht₁ ht₂
        exact hPcompat S₁ h₁ S₂ h₂ t hτt ht₁ ht₂)
      U H (fun S hS => hUm S hS)
      (fun S hS => (hshare S hS).mono fun t ht => ht.1)
      hEnergy
  let Ω : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioi τ
  let Cenergy : ℝ := ‖g‖ ^ 2 / 2
  have hfiniteK (S : ℝ) (hS : τ < S) :
      Integrable (fun y => ‖K y‖ ^ p.val)
          (volume.restrict (D.carrier ×ˢ Ioo τ S)) ∧
        (∫ y in D.carrier ×ˢ Ioo τ S, ‖K y‖ ^ p.val) ≤ Cenergy := by
    have hKH : K =ᵐ[volume.restrict
        (D.carrier ×ˢ Ioo τ S)] (H S hS) := by
      simpa [PParabolic.spaceTimeCylinder] using hGradEq S hS
    have hpow : (fun y => ‖K y‖ ^ p.val) =ᵐ[
        volume.restrict (D.carrier ×ˢ Ioo τ S)]
        fun y => ‖H S hS y‖ ^ p.val := by
      filter_upwards [hKH] with y hy
      rw [hy]
    have hraw := homogeneous_ray_horizon_gradient_bound hn p hp D τ g
      U H hEnergy hEnergyId S hS
    refine ⟨hraw.1.congr hpow.symm, ?_⟩
    calc
      (∫ y in D.carrier ×ˢ Ioo τ S, ‖K y‖ ^ p.val) =
          ∫ y in D.carrier ×ˢ Ioo τ S, ‖H S hS y‖ ^ p.val :=
        integral_congr_ae hpow
      _ ≤ Cenergy := hraw.2
  have hCenergy : 0 ≤ Cenergy := by
    dsimp [Cenergy]
    positivity
  have hKenergy := PParabolic.GeneralReference.integral_gradient_le_of_horizon_bounds (D := D.carrier) p
    D.geometry.1 τ Cenergy hCenergy K hcoherent.1 hfiniteK
  have hKmem : MemLp K p.q (volume.restrict Ω) := by
    apply (integrable_norm_rpow_iff hcoherent.1 p.q_ne_zero
      p.q_lt_top.ne).mp
    simpa only [PParabolic.Exponent.q_toReal] using hKenergy.1
  have hKlin :
      (∫⁻ y, ‖K y‖ₑ ^ p.val ∂volume.restrict Ω) ≤
        ENNReal.ofReal Cenergy := by
    have hnonneg : ∀ᵐ y ∂volume.restrict Ω,
        0 ≤ ‖K y‖ ^ p.val :=
      Eventually.of_forall fun y => Real.rpow_nonneg (norm_nonneg _) _
    have hnorm : (fun y => ‖K y‖ₑ ^ p.val) =ᵐ[
        volume.restrict Ω]
        fun y => ENNReal.ofReal (‖K y‖ ^ p.val) := by
      filter_upwards with y
      have hy : ‖K y‖ₑ = ENNReal.ofReal ‖K y‖ := by
        rw [enorm_eq_nnnorm, ENNReal.coe_nnreal_eq]
        exact congrArg ENNReal.ofReal (coe_nnnorm (K y))
      rw [hy, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le]
    calc
      _ = ∫⁻ y, ENNReal.ofReal (‖K y‖ ^ p.val)
          ∂volume.restrict Ω := lintegral_congr_ae hnorm
      _ = ENNReal.ofReal (∫ y in Ω, ‖K y‖ ^ p.val) :=
        (ofReal_integral_eq_lintegral_ofReal hKenergy.1 hnonneg).symm
      _ ≤ ENNReal.ofReal Cenergy := ENNReal.ofReal_le_ofReal hKenergy.2
  have hsections (S : ℝ) (hS : τ < S) :
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ S,
        (fun x => v (x,t.val)) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          (PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hS).interior t := by
    have hVeqST :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
        (P := fun y => v y = U S hS y)).mpr (by
          rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
            Measure.prod_restrict, ← Measure.volume_eq_prod]
          exact hvEq S hS)
    have hsectionsVU :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hVeqST
    filter_upwards [hsectionsVU, hshare S hS] with t hVU hU
    filter_upwards [hVU, hU.1] with x hx hu
    exact hx.trans hu
  have hboundFinite (S : ℝ) (hS : τ < S) :
      ∀ᵐ y ∂volume.restrict (D.carrier ×ˢ Ioo τ S),
        0 ≤ v y ∧ v y ≤ M := by
    have hsectionTime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ S,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
          0 ≤ v (x,t.val) ∧ v (x,t.val) ≤ M := by
      filter_upwards [hsections S hS] with t ht
      filter_upwards [hpathBounds S hS (PParabolic.FunctionSpaces.Evolution.Time.toClosed t),
        ht] with x hx hval
      rw [hval]
      exact hx
    have hsectionInterval :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff
        (P := fun t => ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
          0 ≤ v (x,t) ∧ v (x,t) ≤ M)).mp hsectionTime
    have hQΩ : D.carrier ×ˢ Ioo τ S ⊆ Ω :=
      fun _ hy => ⟨hy.1, hy.2.1⟩
    have hvQ : AEStronglyMeasurable v
        (volume.restrict (D.carrier ×ˢ Ioo τ S)) :=
      hvmeas.mono_measure (Measure.restrict_mono_set volume hQΩ)
    exact ae_bounds_of_sections v hvQ hsectionInterval
  have hcover : (⋃ k : ℕ, D.carrier ×ˢ Ioo τ
      (τ + (k : ℝ) + 1)) = Ω := by
    ext y
    simp only [mem_iUnion, mem_prod, mem_Ioo, mem_Ioi, Ω]
    constructor
    · rintro ⟨k, hx, hτy, hy⟩
      exact ⟨hx, hτy⟩
    · rintro ⟨hx, hτy⟩
      obtain ⟨k, hk⟩ := exists_nat_gt (y.2 - τ)
      exact ⟨k, hx, hτy, by linarith⟩
  have hboundGlobal : ∀ᵐ y ∂volume.restrict Ω,
      0 ≤ v y ∧ v y ≤ M := by
    rw [← hcover, ae_restrict_iUnion_iff]
    intro k
    have hτk : τ < τ + (k : ℝ) + 1 := by
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    exact hboundFinite (τ + (k : ℝ) + 1) hτk
  have hVenergy (t : Set.Ici τ) : ‖V t‖ ^ 2 / 2 ≤ ‖g‖ ^ 2 / 2 := by
    by_cases ht : t.val = τ
    · have hteq : t = (⟨τ, show τ ≤ τ from le_rfl⟩ : Set.Ici τ) :=
        Subtype.ext ht
      rw [hteq, hVτ]
    · have hτt : τ < t.val := lt_of_le_of_ne t.property (Ne.symm ht)
      let S := t.val + 1
      have hτS : τ < S := by dsimp [S]; linarith
      let s : PParabolic.FunctionSpaces.Evolution.Time τ S :=
        ⟨t.val, hτt, by dsimp [S]; linarith⟩
      let sClosed := PParabolic.FunctionSpaces.Evolution.Time.toClosed s
      let t₀ := PParabolic.FunctionSpaces.Evolution.initialTime hτS
      have hidentity := (hEnergyId S hτS) t₀ sClosed (by
        dsimp [t₀, sClosed, s]
        exact hτt.le)
      have hinitial := (PParabolic.Equation.Evolution.homogeneousPath_spec hn p hp D τ g S hτS).1.1
      have hidentity' :
          ‖PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hτS sClosed‖ ^ 2 / 2 +
            (∫ r, ∫ x, ‖H S hτS (x,r.val)‖ ^ p.val
              ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier
              ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure t₀ sClosed) =
          ‖g‖ ^ 2 / 2 := by
        simpa [t₀, sClosed, hinitial] using hidentity
      have hgrad0 : 0 ≤ (∫ r, ∫ x, ‖H S hτS (x,r.val)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure t₀ sClosed) :=
        integral_nonneg fun r => integral_nonneg fun x =>
          Real.rpow_nonneg (norm_nonneg _) _
      have hnorm0 : 0 ≤
          ‖PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hτS sClosed‖ ^ 2 / 2 := by
        positivity
      have hpathEnergy :
          ‖PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hτS sClosed‖ ^ 2 / 2 ≤
            ‖g‖ ^ 2 / 2 := by
        linarith [hidentity', hgrad0]
      have hVpath : V t =
          PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hτS sClosed := by
        have hfinite := hpathFacts S hτS
        rcases hfinite with ⟨_z, _d, _U, _G, _hw, _hrep, _he, hpath⟩
        have hp := hpath s
        have hSub : (⟨s.val, s.property.1.le⟩ : Set.Ici τ) = t :=
          Subtype.ext rfl
        simpa [sClosed, hSub] using hp
      rw [hVpath]
      exact hpathEnergy
  refine ⟨V, hVτ, hVcont, hVsemigroup, hVenergy, v, K, hvmeas, hlocal,
    hcoherent, ?_, hboundGlobal, hKmem, ?_⟩
  · intro S hS
    have hCM := hmeasure S
    have hvC : v =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        D.carrier τ S] (fun y => U S hS y) := by
      rw [hCM]
      exact hvEq S hS
    have hKC : K =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        D.carrier τ S] (H S hS) := by
      rw [hCM]
      exact hGradEq S hS
    have hE :=
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae
        (h := hEnergy S hS) hvC.symm hKC.symm
    have hsection := hsections S hS
    have hweak (φ : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.spaceTimeCylinder D.carrier τ S)) :
        Integrable
            (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v K φ.val)
            (volume.restrict (PParabolic.spaceTimeCylinder D.carrier τ S)) ∧
          (∫ y in PParabolic.spaceTimeCylinder D.carrier τ S,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v K φ.val y) = 0 := by
      obtain ⟨hInt, hzero⟩ := hpositive S hS φ
      have hIntegrandEq :
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v K φ.val =ᵐ[
            volume.restrict (PParabolic.spaceTimeCylinder D.carrier τ S)]
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (U S hS) (H S hS) φ.val := by
        filter_upwards [hvEq S hS, hGradEq S hS] with y hyU hyK
        simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hyU, hyK]
      refine ⟨hInt.congr hIntegrandEq.symm, ?_⟩
      calc
        (∫ y in PParabolic.spaceTimeCylinder D.carrier τ S,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v K φ.val y) =
          ∫ y in PParabolic.spaceTimeCylinder D.carrier τ S,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (U S hS) (H S hS) φ.val y := integral_congr_ae hIntegrandEq
        _ = 0 := hzero
    exact ⟨hE, hsection, fun φ => hweak φ⟩
  · simpa only [Cenergy, Ω] using hKlin

private theorem homogeneous_ray_global_zero_trace_profile {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (τ : ℝ)
    (v : PParabolic.Space n × ℝ → ℝ)
    (K : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hvmeas : AEStronglyMeasurable v
      (volume.restrict (D.carrier ×ˢ Ioi τ)))
    (hcoherent : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient
      p (D.carrier ×ˢ Ioi τ) v K)
    (hKmem : MemLp K p.q (volume.restrict (D.carrier ×ˢ Ioi τ)))
    (z : ∀ S : ℝ, τ < S →
      PParabolic.FunctionSpaces.Evolution.Time τ S →
        PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
    (hzMem : ∀ S (hS : τ < S),
      MemLp (z S hS) p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure τ S))
    (hzValue : ∀ S (hS : τ < S),
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ S,
        ((z S hS t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          fun x => v (x, t.val)) :
    ∃ wv : ℝ → PParabolic.SobolevZero p D.geometry.1,
      MemLp wv p.q (volume.restrict (Ioi τ)) ∧
      (∀ᵐ t ∂volume.restrict (Ioi τ),
        ((wv t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          fun x => v (x, t)) ∧
      (∀ᵐ t ∂volume.restrict (Ioi τ),
        ((wv t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          fun x => K (x, t)) := by
  classical
  let Ω : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioi τ
  let μ : Measure (PParabolic.Space n) := volume.restrict D.carrier
  let Ctime (S : ℝ) : Measure ℝ := volume.restrict (Ioo τ S)
  let : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
  have hrawΩ :=
    PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy
      hvmeas hcoherent
  let : NeZero n := ⟨by omega⟩
  obtain ⟨Cgraph, hCgraph, hGraph⟩ :=
    PParabolic.FunctionSpaces.ZeroTraceClass.exists_graph_gradient_bound
      p D.geometry.1 D.geometry.2.2.1
  let Cprofile : ℝ≥0∞ := ENNReal.ofReal Cgraph *
    eLpNorm K p.q (volume.restrict Ω)
  have hCprofile : Cprofile < ⊤ := by
    dsimp [Cprofile]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hKmem.eLpNorm_lt_top
  have hprofiles : ∀ S : ℝ, τ < S →
      ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1,
        MemLp w p.q (volume.restrict (Ioo τ S)) ∧
        eLpNorm w p.q (volume.restrict (Ioo τ S)) ≤ Cprofile ∧
        ∀ᵐ t ∂volume.restrict (Ioo τ S),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure D.carrier]
            fun x => v (x,t) := by
    intro S hS
    let classMap :=
      (PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv
        (hn := hn) (p := p) (ho := D.geometry.1)
        (hb := D.geometry.2.2.1)).toContinuousLinearMap
    let wT : PParabolic.FunctionSpaces.Evolution.Time τ S →
        PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1 :=
      fun t => classMap (z S hS t)
    let w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1 :=
      Function.extend Subtype.val wT (fun _ => 0)
    have hwe (t : PParabolic.FunctionSpaces.Evolution.Time τ S) :
        w t.val = wT t := Subtype.val_injective.extend_apply _ _ t
    have hwclass : MemLp wT p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure τ S) :=
      classMap.comp_memLp' (hzMem S hS)
    have hwMem : MemLp w p.q (volume.restrict (Ioo τ S)) := by
      apply (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff).mp
      exact hwclass.ae_eq (Eventually.of_forall fun t => (hwe t).symm)
    have hwval : ∀ᵐ t ∂volume.restrict (Ioo τ S),
        ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          fun x => v (x,t) := by
      rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff]
      filter_upwards [hzValue S hS] with t ht
      rw [hwe t]
      change ((z S hS t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => v (x,t.val)
      exact ht
    have hQΩ : D.carrier ×ˢ Ioo τ S ⊆ Ω :=
      fun _ hy => ⟨hy.1, hy.2.1⟩
    have hrawQ : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen
        p (D.carrier ×ˢ Ioo τ S) v K := by
      refine ⟨(hrawΩ.1).mono_measure (Measure.restrict_mono_set volume hQΩ),
        (hrawΩ.2.1).mono_measure (Measure.restrict_mono_set volume hQΩ), ?_⟩
      intro U hU hUc a b hab hsub
      exact hrawΩ.2.2 U hU hUc a b hab (hsub.trans hQΩ)
    obtain ⟨_, hwgrad⟩ :=
      PParabolic.Capacity.Internal.Necessity.zeroTrace_profile_matches_raw_gradient
        p D.geometry.1 D.geometry.2.2.1 v K hrawQ w hwMem hwval
    let ν := Ctime S
    let : IsFiniteMeasure ν :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    have hμν : μ.prod ν = volume.restrict (D.carrier ×ˢ Ioo τ S) := by
      dsimp [μ, ν, Ctime]
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    let Wgrad : ℝ → Lp (PParabolic.HilbertVec n) p.q μ :=
      fun t => (w t).val.snd
    have hKprod : AEStronglyMeasurable K (μ.prod ν) := by
      rw [hμν]
      exact hKmem.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono_set volume hQΩ)
    have hnormEq : eLpNorm K p.q (μ.prod ν) = eLpNorm Wgrad p.q ν :=
      PParabolic.Analysis.Internal.eLpNorm_prod_eq_of_Lp_sections p.q_lt_top.ne
        hKprod Wgrad hwgrad
    have hKnorm : eLpNorm K p.q (μ.prod ν) ≤
        eLpNorm K p.q (volume.restrict Ω) := by
      rw [hμν]
      exact eLpNorm_mono_measure (p := p.q) K
        (Measure.restrict_mono_set volume hQΩ)
    have hwNorm : eLpNorm w p.q ν ≤
        ENNReal.ofReal Cgraph * eLpNorm Wgrad p.q ν := by
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul hwMem.aestronglyMeasurable _ p.q
      exact Eventually.of_forall fun t => hGraph (w t)
    refine ⟨w, hwMem, ?_, hwval⟩
    calc
      eLpNorm w p.q ν ≤ ENNReal.ofReal Cgraph * eLpNorm Wgrad p.q ν := hwNorm
      _ = ENNReal.ofReal Cgraph * eLpNorm K p.q (μ.prod ν) := by rw [hnormEq]
      _ ≤ Cprofile := by
        dsimp [Cprofile, Ω]
        exact mul_le_mul_right hKnorm (ENNReal.ofReal Cgraph)
  obtain ⟨wv, hwv, hwvValue⟩ :=
    PParabolic.Obstacle.Internal.Sufficiency.Penalization.zeroTrace_global_of_uniform_horizon_profiles
      p D.carrier D.geometry.1 τ v Cprofile hCprofile hprofiles
  have hcover : (⋃ k : ℕ, Ioo τ (τ + (k : ℝ) + 1)) = Ioi τ := by
    ext t
    simp only [mem_iUnion, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨k, hτt, _⟩
      exact hτt
    · intro hτt
      obtain ⟨k, hk⟩ := exists_nat_gt (t - τ)
      exact ⟨k, hτt, by linarith⟩
  have hwvGradient : ∀ᵐ t ∂volume.restrict (Ioi τ),
      ((wv t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => K (x,t) := by
    rw [← hcover, ae_restrict_iUnion_iff]
    intro k
    let S := τ + (k : ℝ) + 1
    have hτS : τ < S := by
      dsimp [S]
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hI : Ioo τ S ⊆ Ioi τ := fun _ ht => ht.1
    have hwvS : MemLp wv p.q (volume.restrict (Ioo τ S)) :=
      hwv.mono_measure (Measure.restrict_mono_set volume hI)
    have hwvValueS : ∀ᵐ t ∂volume.restrict (Ioo τ S),
        ((wv t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => v (x,t) :=
      hwvValue.filter_mono (ae_mono (Measure.restrict_mono_set volume hI))
    have hQΩ : D.carrier ×ˢ Ioo τ S ⊆ Ω :=
      fun _ hy => ⟨hy.1, hy.2.1⟩
    have hrawQ : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen
        p (D.carrier ×ˢ Ioo τ S) v K := by
      refine ⟨(hrawΩ.1).mono_measure (Measure.restrict_mono_set volume hQΩ),
        (hrawΩ.2.1).mono_measure (Measure.restrict_mono_set volume hQΩ), ?_⟩
      intro U hU hUc a b hab hsub
      exact hrawΩ.2.2 U hU hUc a b hab (hsub.trans hQΩ)
    obtain ⟨_, hgrad⟩ :=
      PParabolic.Capacity.Internal.Necessity.zeroTrace_profile_matches_raw_gradient
        p D.geometry.1 D.geometry.2.2.1 v K hrawQ wv hwvS hwvValueS
    exact hgrad
  exact ⟨wv, hwv, hwvValue, hwvGradient⟩

/-- the fixed semigroup ray has one global raw value, coherent gradient, and zero-trace
profile, with every finite-horizon homogeneous identity and the sharp tail budget.-/
theorem exists_bounded_homogeneous_ray {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (τ M : ℝ)
    (hM : 0 ≤ M) (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ g x ∧ g x ≤ M) :
    ∃ V : Set.Ici τ → PParabolic.FunctionSpaces.ValueLp D.carrier,
      V (⟨τ, show τ ≤ τ from le_rfl⟩ : Set.Ici τ) = g ∧ Continuous V ∧
      (∀ t : Set.Ici τ,
        V t = PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D τ
          ⟨t.val - τ,
            Set.mem_Ici.mpr (sub_nonneg.mpr (Set.mem_Ici.mp t.property))⟩ g) ∧
      (∀ t : Set.Ici τ, ‖V t‖ ^ 2 / 2 ≤ ‖g‖ ^ 2 / 2) ∧
      ∃ v : PParabolic.Space n × ℝ → ℝ,
      ∃ K : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        AEStronglyMeasurable v (volume.restrict (D.carrier ×ˢ Ioi τ)) ∧
        PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev
          p (D.carrier ×ˢ Ioi τ) v ∧
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient
          p (D.carrier ×ˢ Ioi τ) v K ∧
        ∃ wv : ℝ → PParabolic.SobolevZero p D.geometry.1,
          MemLp wv p.q (volume.restrict (Ioi τ)) ∧
          (∀ᵐ t ∂volume.restrict (Ioi τ),
            ((wv t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
                PParabolic.FunctionSpaces.spatialMeasure D.carrier]
              fun x => v (x,t)) ∧
          (∀ᵐ t ∂volume.restrict (Ioi τ),
            ((wv t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
                PParabolic.FunctionSpaces.spatialMeasure D.carrier]
              fun x => K (x,t)) ∧
          (∀ S (hτS : τ < S),
            PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier τ S v K ∧
            (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ S,
              (fun x => v (x,t.val)) =ᵐ[
                  PParabolic.FunctionSpaces.spatialMeasure D.carrier]
                (PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hτS).interior t) ∧
            ∀ φ : PParabolic.Analysis.smoothTestSubmodule
                (PParabolic.spaceTimeCylinder D.carrier τ S),
              Integrable
                (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v K φ.val)
                (volume.restrict (PParabolic.spaceTimeCylinder D.carrier τ S)) ∧
              (∫ y in PParabolic.spaceTimeCylinder D.carrier τ S,
                PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v K φ.val y) = 0) ∧
          (∀ᵐ y ∂volume.restrict (D.carrier ×ˢ Ioi τ),
            0 ≤ v y ∧ v y ≤ M) ∧
          MemLp K p.q (volume.restrict (D.carrier ×ˢ Ioi τ)) ∧
          (∫⁻ y, ‖K y‖ₑ ^ p.val ∂volume.restrict (D.carrier ×ˢ Ioi τ)) ≤
            ENNReal.ofReal (‖g‖ ^ 2 / 2) := by
  obtain ⟨V, hVτ, hVcont, hVsemigroup, hVenergy, hdata⟩ :=
    exists_bounded_homogeneous_ray_joint_fields hn p hp D τ M hM g hg
  obtain ⟨v, K, hvmeas, hlocal, hcoherent, hfinite, hbound, hKmem, hKtail⟩ := hdata
  obtain ⟨z, _U, _H, _hEnergy, hzMem, _hzValue, hzScalarPath,
      _hshare, _hEnergyId, _hpathBounds, _hpositive⟩ :=
    homogeneous_ray_finite_data hn p hp D τ M hM g hg
  have hzScalarV (S : ℝ) (hS : τ < S) :
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ S,
        ((z S hS t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          fun x => v (x,t.val) := by
    filter_upwards [hzScalarPath S hS, (hfinite S hS).2.1] with t hz hv
    filter_upwards [hz, hv] with x hx hvx
    exact hx.trans hvx.symm
  obtain ⟨wv, hwv, hwvValue, hwvGradient⟩ :=
    homogeneous_ray_global_zero_trace_profile hn p D τ v K hvmeas
      hcoherent hKmem z hzMem hzScalarV
  exact ⟨V, hVτ, hVcont, hVsemigroup, hVenergy, v, K, hvmeas, hlocal, hcoherent,
    wv, hwv, hwvValue, hwvGradient, hfinite, hbound, hKmem, hKtail⟩


end PParabolic.Supersolutions.Internal.Continuation
