/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Capacity.Variational.EnergyCompetitors
public import PParabolic.Existence.HomogeneousReplacement.Terminal.DualTesting
public import PParabolic.Existence.HomogeneousReplacement.Terminal.UniformEnergy
public import PParabolic.Existence.Reaction.HorizonRestriction
public import PParabolic.FunctionSpaces.GelfandTriple.DirichletTimeReflection
import PParabolic.Capacity.Variational.TerminalData
import PParabolic.Existence.HomogeneousReplacement.Terminal.DualEvolution
import PParabolic.Existence.HomogeneousReplacement.Terminal.ReflectedComparison
import PParabolic.Existence.HomogeneousReplacement.Terminal.TerminalCap

/-! Ordered backward competitors for finite-energy capacity data. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace PParabolic.Capacity.Internal.Variational


/-- The producer returns the same-witness clauses and all output fields. -/
abbrev BackwardCompetitorFields
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) {b τ : ℝ}
    (hbt : b < τ) (U : PParabolic.Space n × ℝ → ℝ)
    (HU : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (huτ : MemLp (fun x : PParabolic.Space n => U (x, τ)) 2
      (PParabolic.FunctionSpaces.spatialMeasure D.carrier))
    (V : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ)
    (z : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (d : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
      D.geometry.1 D.geometry.2.2.1) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (v : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ → ℝ)
    (Gv : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.HilbertVec n) : Prop :=
  PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives
      hn p D.geometry.1 D.geometry.2.2.1 V (fun t => z t) v Gv ∧
    MemLp v 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) ∧
    MemLp Gv p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) ∧
    (fun t => PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap
      (PParabolic.old_energy_exponent_bridge hn hp2) (z t)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure b τ] V.interior ∧
    PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
      hn p D.geometry.1 D.geometry.2.2.1
      (PParabolic.old_energy_exponent_bridge hn hp2) V (fun t => d t) ∧
    V (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) =
      huτ.toLp (fun x => U (x, τ)) ∧
    (‖PParabolic.Existence.Internal.Replacement.backwardDerivativeFunctional hn p D b τ d‖ ≤ ‖d‖) ∧
    (⨆ ψ : {ψ : PParabolic.Space n × ℝ → ℝ //
      ContDiff ℝ (∞ : ℕ∞ω) ψ ∧ HasCompactSupport ψ ∧
        tsupport ψ ⊆ D.carrier ×ˢ Set.Ioo b τ ∧
        (∫⁻ q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ,
          ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ
            (q.1, q.2.val)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) ≤ 1},
      ENNReal.ofReal |∫ q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ,
        v q * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ
          (q.1, q.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ|) ≤
      ENNReal.ofReal ‖d‖ ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b τ,
      ∀ η : PParabolic.FunctionSpaces.DirichletSpace hn p
        D.geometry.1 D.geometry.2.2.1,
        Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (Gv (x, t)))
          (η.gradientLp x)) (PParabolic.FunctionSpaces.spatialMeasure D.carrier) ∧
        Integrable (fun x => inner ℝ
          (PParabolic.Equation.pFlux p (HU (x, t.val))) (η.gradientLp x))
          (PParabolic.FunctionSpaces.spatialMeasure D.carrier) ∧
        -(d t η) +
          ∫ x, inner ℝ (PParabolic.Equation.pFlux p (Gv (x, t)))
            (η.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier =
        2 * ∫ x, inner ℝ (PParabolic.Equation.pFlux p (HU (x, t.val)))
          (η.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) ∧
    (∀ φ : PParabolic.Analysis.smoothTestSubmodule
        (D.carrier ×ˢ Set.Ioo b τ),
      (∫ q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ,
        v q * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val
          (q.1, q.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) +
      (∫ q, inner ℝ (PParabolic.Equation.pFlux p (Gv q))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
          (q.1, q.2.val))
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) =
      2 * (∫ q, inner ℝ (PParabolic.Equation.pFlux p
          (HU (q.1, q.2.val)))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
          (q.1, q.2.val))
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ)) ∧
    (∀ T (_hbT : b < T) (hTτ : T < τ),
      let ι : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.Evolution.Time b τ :=
    PParabolic.Existence.Evolution.horizonTimeInclusion (b := b) hTτ.le
      let VT := V.restrictHorizon hTτ.le
      let zT := fun t => z (ι t)
      let dT := fun t => d (ι t)
      let vT := fun q => v (q.1, ι q.2)
      let GT := fun q => Gv (q.1, ι q.2)
      PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives
        hn p D.geometry.1 D.geometry.2.2.1 VT zT vT GT ∧
      MemLp zT p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      MemLp dT p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      MemLp vT 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T) ∧
      MemLp GT p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T) ∧
      (fun t => PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap
        (PParabolic.old_energy_exponent_bridge hn hp2) (zT t)) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure b T] VT.interior ∧
      PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
        hn p D.geometry.1 D.geometry.2.2.1
        (PParabolic.old_energy_exponent_bridge hn hp2) VT dT ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ∀ η : PParabolic.FunctionSpaces.DirichletSpace hn p
          D.geometry.1 D.geometry.2.2.1,
          Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (GT (x, t)))
            (η.gradientLp x)) (PParabolic.FunctionSpaces.spatialMeasure D.carrier) ∧
          Integrable (fun x => inner ℝ
            (PParabolic.Equation.pFlux p (HU (x, t.val))) (η.gradientLp x))
            (PParabolic.FunctionSpaces.spatialMeasure D.carrier) ∧
          -(dT t η) +
            ∫ x, inner ℝ (PParabolic.Equation.pFlux p (GT (x, t)))
              (η.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier =
          2 * ∫ x, inner ℝ (PParabolic.Equation.pFlux p (HU (x, t.val)))
            (η.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule
          (D.carrier ×ˢ Set.Ioo b T),
        (∫ q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
          vT q * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val
            (q.1, q.2.val)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T) +
        (∫ q, inner ℝ (PParabolic.Equation.pFlux p (GT q))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
            (q.1, q.2.val))
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T) =
        2 * (∫ q, inner ℝ (PParabolic.Equation.pFlux p
            (HU (q.1, q.2.val)))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
            (q.1, q.2.val))
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T)))

private theorem backward_energy_order_order_feeds_majorant
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) {b T τ : ℝ}
    (hTτ : T < τ)
    (K : Set (PParabolic.Space n × ℝ))
    (U : PParabolic.Space n × ℝ → ℝ)
    (vfull : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ → ℝ)
    (hcontact : ∀ y ∈ D.carrier ×ˢ Ioo b T,
      Set.indicator K (fun _ => (1 : ℝ)) y ≤ U y)
    (horder : ∀ᵐ q ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ,
      U (q.1, q.2.val) ≤ vfull q)
    (VT : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b T)
    (zT : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
    (vT : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hvT : ∀ q, vT q = vfull (q.1,
      PParabolic.Existence.Evolution.horizonTimeInclusion (b := b) hTτ.le q.2))
    (G_T : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.HilbertVec n)
    (hjoint : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives
      hn p D.geometry.1 D.geometry.2.2.1 VT zT vT G_T)
    (hshared : (fun t => PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap
        (PParabolic.old_energy_exponent_bridge hn hp2) (zT t)) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure b T] VT.interior) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
        Set.indicator K (fun _ => (1 : ℝ)) (x, t.val) ≤ (zT t).scalarLp x := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let ι : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.Evolution.Time b τ :=
    PParabolic.Existence.Evolution.horizonTimeInclusion (b := b) hTτ.le
  have hprod : ∀ᵐ q ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ,
      U (q.1, q.2.val) ≤ vfull q := horder
  have hswap := (Measure.measurePreserving_swap
      (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b τ) (ν := μ)).quasiMeasurePreserving.ae hprod
  have hsec := Measure.ae_ae_of_ae_prod hswap
  have hsecT : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂μ, U (x, t.val) ≤ vfull (x, ι t) :=
    QuasiMeasurePreserving.ae
      (PParabolic.Existence.Internal.Evolution.quasiMeasurePreserving_horizonTimeInclusion
        (b := b) hTτ.le) hsec
  change (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
      (PParabolic.old_energy_exponent_bridge hn hp2) (zT t)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure b T] VT.interior at hshared
  filter_upwards [hsecT, hjoint.2.2, hshared] with t hvt ht hst
  have hvalue : (VT.interior t : PParabolic.Space n → ℝ) =ᵐ[μ] (zT t).scalarLp := by
    rw [← hst, PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap_apply]
    exact PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae
      (PParabolic.old_energy_exponent_bridge hn hp2) (zT t)
  filter_upwards [hvt, ht.1, hvalue,
      ae_restrict_mem D.geometry.1.measurableSet] with x hvx hx hxvalue hxD
  have hrestriction : vfull (x, ι t) = vT (x,t) := by
    simpa [ι] using (hvT (x,t)).symm
  exact (hcontact (x, t.val) ⟨hxD, t.property⟩).trans
    (hvx.trans_eq (hrestriction.trans (hx.trans hxvalue)))

private theorem backward_energy_order_derivative_feeds_smoothing
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b T : ℝ)
    (V : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b T)
    (z : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (dFun : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
        D.geometry.1 D.geometry.2.2.1)
    (hd : MemLp dFun p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hshared : (fun t => PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap
        (PParabolic.old_energy_exponent_bridge hn hp2) (z t)) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure b T] V.interior)
    (hderiv : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
      hn p D.geometry.1 D.geometry.2.2.1
      (PParabolic.old_energy_exponent_bridge hn hp2) V dFun) :
    ∀ (x : PParabolic.FunctionSpaces.DirichletSpace hn p
        D.geometry.1 D.geometry.2.2.1)
      (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ),
      HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      PParabolic.Existence.Internal.Replacement.backwardDerivativeFunctional hn p D b T (hd.toLp dFun)
          (PParabolic.FunctionSpaces.DirichletSpace.continuousTimeTensorToLp
            φ hφ.continuous x).val =
        -(∫ q, PParabolic.FunctionSpaces.DirichletSpace.valueToDual
          (PParabolic.old_energy_exponent_bridge hn hp2) (z q) x * deriv φ q.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  intro x φ hφ hc hs
  rw [PParabolic.Existence.Internal.Replacement.backward_derivative_functional_apply]
  let zφ := PParabolic.FunctionSpaces.DirichletSpace.continuousTimeTensorToLp
    (b := b) (T := T) φ hφ.continuous x
  have hr0 : ∫ t, (hd.toLp dFun) t (zφ.val t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T =
      ∫ t, dFun t (zφ.val t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    apply integral_congr_ae
    filter_upwards [hd.coeFn_toLp] with t ht
    rw [ht]
  have hr1 : ∫ t, dFun t (zφ.val t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T =
      ∫ t, dFun t x * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    apply integral_congr_ae
    filter_upwards [zφ.property] with t ht
    rw [ht, map_smul]
    exact mul_comm _ _
  rw [show (PParabolic.FunctionSpaces.DirichletSpace.continuousTimeTensorToLp
      (b := b) (T := T) φ hφ.continuous x).val = zφ.val from rfl, hr0, hr1,
    ← neg_neg (∫ t, dFun t x * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
    ← hderiv x φ hφ hc hs]
  congr 1
  apply integral_congr_ae
  filter_upwards [hshared] with t ht
  simp only [PParabolic.FunctionSpaces.DirichletSpace.valueToDual,
    ContinuousLinearMap.comp_apply]
  rw [ht]
  change inner ℝ (V.interior t)
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
        (PParabolic.old_energy_exponent_bridge hn hp2) x) * deriv φ t.val =
    inner ℝ (V.interior t)
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
        (PParabolic.old_energy_exponent_bridge hn hp2) x) * deriv φ t.val
  rfl

private theorem backward_energy_order_time_map_le {b T τ : ℝ} (hTτ : T ≤ τ) :
    (PParabolic.FunctionSpaces.Evolution.timeMeasure b T).map
        (PParabolic.Existence.Evolution.horizonTimeInclusion (b := b) hTτ) ≤
      PParabolic.FunctionSpaces.Evolution.timeMeasure b τ := by
  have hcont : Continuous
      (PParabolic.Existence.Evolution.horizonTimeInclusion (b := b) hTτ) :=
    continuous_subtype_val.subtype_mk _
  have hS : MeasurableSet {t : PParabolic.FunctionSpaces.Evolution.Time b τ | t.val < T} :=
    measurableSet_lt measurable_subtype_coe measurable_const
  have heq : (PParabolic.FunctionSpaces.Evolution.timeMeasure b T).map
      (PParabolic.Existence.Evolution.horizonTimeInclusion (b := b) hTτ) =
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ).restrict
        {t : PParabolic.FunctionSpaces.Evolution.Time b τ | t.val < T} := by
    ext s hs
    rw [Measure.map_apply hcont.measurable hs,
      PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_apply b T
        _ (hs.preimage hcont.measurable),
      Measure.restrict_apply hs,
      PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_apply b τ _
        (hs.inter hS)]
    congr 1
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨PParabolic.Existence.Evolution.horizonTimeInclusion (b := b) hTτ t,
        ⟨ht, t.property.2⟩, rfl⟩
    · rintro ⟨t, ⟨ht, htT⟩, rfl⟩
      exact ⟨⟨t.val, t.property.1, htT⟩, ht, rfl⟩
  rw [heq]
  exact Measure.restrict_le_self

private theorem backward_energy_order_space_time_map_le {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n) {b T τ : ℝ}
    (hTτ : T ≤ τ) :
    (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T).map
      (fun q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        (q.1, PParabolic.Existence.Evolution.horizonTimeInclusion (b := b) hTτ q.2)) ≤
      PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ := by
  let μD := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let μT := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let μτ := PParabolic.FunctionSpaces.Evolution.timeMeasure b τ
  let ι := PParabolic.Existence.Evolution.horizonTimeInclusion (b := b) hTτ
  have hιc : Continuous ι := by
    change Continuous (PParabolic.Existence.Evolution.horizonTimeInclusion (b := b) hTτ)
    exact continuous_subtype_val.subtype_mk _
  have hι : Measurable ι := hιc.measurable
  have hmap : (μD.prod μT).map (fun q => (q.1, ι q.2)) = μD.prod (μT.map ι) := by
    calc
      (μD.prod μT).map (fun q => (q.1, ι q.2)) =
          (μD.map id).prod (μT.map ι) := by
            symm
            exact Measure.map_prod_map μD μT measurable_id hι
      _ = μD.prod (μT.map ι) := by simp
  change (μD.prod μT).map (fun q => (q.1, ι q.2)) ≤ μD.prod μτ
  rw [hmap]
  exact Measure.prod_mono le_rfl (backward_energy_order_time_map_le hTτ)

private theorem backward_energy_order_lp_map_norm_le
    {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β}
    (r : ℝ≥0∞) (fmap : α → β) (hmapMeas : Measurable fmap)
    (hmapLe : μ.map fmap ≤ ν) (f : Lp E r ν)
    (hf : MemLp (fun x => f (fmap x)) r μ) :
    ‖hf.toLp (fun x => f (fmap x))‖ ≤ ‖f‖ := by
  have hcomp : eLpNorm (fun x => f (fmap x)) r μ =
      eLpNorm f r (μ.map fmap) := by
    symm
    apply eLpNorm_map_measure
    · exact (Lp.aestronglyMeasurable f).mono_measure hmapLe
    · exact hmapMeas.aemeasurable
  have hnorm : eLpNorm (fun x => f (fmap x)) r μ ≤ eLpNorm f r ν := by
    rw [hcomp]
    exact eLpNorm_mono_measure f hmapLe
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top hnorm

private theorem backward_energy_order_lp_energy
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (p : PParabolic.Exponent) (f : α → E)
    (hf : MemLp f p.q μ) :
    (∫ x, ‖f x‖ ^ p.val ∂μ) = ‖hf.toLp f‖ ^ p.val := by
  calc
    (∫ x, ‖f x‖ ^ p.val ∂μ) =
        ∫ x, ‖(hf.toLp f) x‖ ^ p.val ∂μ := by
          apply integral_congr_ae
          exact (hf.coeFn_toLp.fun_comp fun v => ‖v‖ ^ p.val).symm
    _ = ‖hf.toLp f‖ ^ p.val :=
      (PParabolic.Analysis.Internal.lp_norm_rpow_integral p (hf.toLp f)).symm

set_option linter.style.haveILetI false in
private theorem backward_energy_order_profile_norm_eq
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) {b T : ℝ}
    (z : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (v : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.HilbertVec n)
    (hG : MemLp G p.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T))
    (V : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b T)
    (hjoint : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives
      hn p D.geometry.1 D.geometry.2.2.1 V (fun t => z t) v G) :
    ‖z‖ = ‖hG.toLp G‖ := by
  haveI c10gBackwardEnergyOrderSpatialFinite :
      IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D.carrier) :=
    isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
  let f := hG.toLp G
  obtain ⟨g, hg⟩ := PParabolic.FunctionSpaces.Internal.exists_iteratedLp_sections p f
  let g2 := PParabolic.FunctionSpaces.Internal.Evolution.timeGradientLinearIsometry
    (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1) b T z
  have hGsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => f (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        fun x => G (x,t) := by
    have hswap := (Measure.measurePreserving_swap
        (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
        (ν := PParabolic.FunctionSpaces.spatialMeasure D.carrier)).quasiMeasurePreserving.ae
      hG.coeFn_toLp
    exact Measure.ae_ae_of_ae_prod hswap
  have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      g t = (z t).gradientLp := by
    filter_upwards [hg, hGsections, hjoint.2.2] with t hgt hGt ht
    apply Lp.ext
    filter_upwards [hgt, hGt, ht.2] with x hx hGx hJointG
    exact hx.trans (hGx.trans hJointG)
  have hgradAE := PParabolic.FunctionSpaces.Internal.Evolution.timeGradientLinearIsometry_ae
    (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1) b T z
  have hgeq : g = g2 := by
    apply Lp.ext
    filter_upwards [hsections, hgradAE] with t ht1 ht2
    exact ht1.trans ht2.symm
  have hnormSections := PParabolic.FunctionSpaces.Internal.norm_eq_of_lp_sections p f g hg
  calc
    ‖z‖ = ‖g2‖ := ((PParabolic.FunctionSpaces.Internal.Evolution.timeGradientLinearIsometry
      (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1) b T).norm_map z).symm
    _ = ‖g‖ := by rw [hgeq]
    _ = ‖f‖ := hnormSections


/-- The construction fixes the uniform coefficient, selects an actual late slice, and returns the same-witness tuple with its order, energy estimates, and shorter-horizon smoothing inputs. -/
theorem exists_ordered_backward_competitor {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    (let C : ℝ := 6 * PParabolic.Existence.Internal.Replacement.backwardDerivativeEnergyConstant p;
    0 < C ∧
    ∀ (datum : PParabolic.GeneralReference.CapacityDatum n)
      (u₀ : PParabolic.Space n × ℝ → ℝ)
      (G₀ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.GeneralReference.IsEnergyCompetitor p datum u₀ G₀ →
      ∃ Gc : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.GeneralReference.IsEnergyCompetitor p datum (fun y => min (u₀ y) 1) Gc ∧
        PParabolic.GeneralReference.energyCost p datum (fun y => min (u₀ y) 1) Gc ≤
          PParabolic.GeneralReference.energyCost p datum u₀ G₀ ∧
        ∃ (U : PParabolic.Space n × ℝ → ℝ)
          (HU : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
          (w : ℝ → PParabolic.SobolevZero p datum.domain.geometry.1),
          (∀ y ∈ datum.domain.carrier ×ˢ Ioo datum.bottom datum.top,
            U y = min (u₀ y) 1) ∧
          PParabolic.IsWeakSupersolutionWith p
            (datum.domain.carrier ×ˢ Ioi datum.bottom) U HU ∧
          (∀ᵐ y ∂volume.restrict
            (datum.domain.carrier ×ˢ Ioo datum.bottom datum.top), HU y = Gc y) ∧
          MemLp w p.q (volume.restrict (Ioi datum.bottom)) ∧
          (∀ᵐ t ∂volume.restrict (Ioi datum.bottom),
            ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
              volume.restrict datum.domain.carrier] fun x => U (x,t)) ∧
          (∀ᵐ y ∂volume.restrict
            (datum.domain.carrier ×ˢ Ioi datum.bottom), 0 ≤ U y ∧ U y ≤ 1) ∧
          MemLp HU p.q
            (volume.restrict (datum.domain.carrier ×ˢ Ioi datum.bottom)) ∧
          ∃ τ : ℝ, ∃ (hTτ : datum.top < τ), τ < datum.top + 1 ∧
            ∃ huτ : MemLp (fun x : PParabolic.Space n => U (x,τ)) 2
                (PParabolic.FunctionSpaces.spatialMeasure datum.domain.carrier),
              Tendsto (fun δ : ℝ => δ⁻¹ *
                ∫ t in Ioo (τ - δ) τ,
                  (∫ x, (U (x,t) - U (x,τ)) ^ 2
                    ∂PParabolic.FunctionSpaces.spatialMeasure datum.domain.carrier)
                  ∂volume)
                (𝓝[>] 0) (𝓝 0) ∧
              PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
                datum.domain.carrier datum.bottom τ U HU ∧
              (∀ᵐ t ∂volume.restrict (Ioo datum.bottom τ),
                ((w t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
                  volume.restrict datum.domain.carrier] fun x => HU (x,t)) ∧
              PParabolic.Existence.Internal.Replacement.terminalFluxEnergy p datum.domain
                (huτ.toLp (fun x => U (x,τ)))
                (fun q : PParabolic.Space n ×
                  PParabolic.FunctionSpaces.Evolution.Time datum.bottom τ =>
                    HU (q.1,q.2.val)) ≤
                3 * (PParabolic.GeneralReference.energyCost p datum u₀ G₀).toReal ∧
              ∃ (V : PParabolic.FunctionSpaces.Evolution.HPath
                    datum.domain.carrier datum.bottom τ)
                (z : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p
                    datum.domain.geometry.1 datum.domain.geometry.2.2.1)
                  p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure
                    datum.bottom τ))
                (dTilde : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
                    datum.domain.geometry.1 datum.domain.geometry.2.2.1)
                  p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure
                    datum.bottom τ))
                (v : PParabolic.Space n ×
                  PParabolic.FunctionSpaces.Evolution.Time datum.bottom τ → ℝ)
                (Gv : PParabolic.Space n ×
                  PParabolic.FunctionSpaces.Evolution.Time datum.bottom τ →
                    PParabolic.HilbertVec n),
                BackwardCompetitorFields hn p hp2 datum.domain
                  (b := datum.bottom) (τ := τ) (datum.bottom_lt_top.trans hTτ) U HU huτ
                  V z dTilde v Gv ∧
                (∀ᵐ q ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
                    datum.domain.carrier datum.bottom τ,
                  U (q.1,q.2.val) ≤ v q) ∧
                ‖dTilde‖ ^ p.conjugate ≤ PParabolic.Existence.Internal.Replacement.backwardDerivativeEnergyConstant p *
                  PParabolic.Existence.Internal.Replacement.terminalFluxEnergy p datum.domain
                    (huτ.toLp (fun x => U (x,τ)))
                    (fun q : PParabolic.Space n ×
                      PParabolic.FunctionSpaces.Evolution.Time datum.bottom τ =>
                        HU (q.1,q.2.val)) ∧
                (∫ q, ‖Gv q‖ ^ p.val
                  ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
                    datum.domain.carrier datum.bottom τ) ≤
                  PParabolic.Existence.Internal.Replacement.backwardDerivativeEnergyConstant p *
                    PParabolic.Existence.Internal.Replacement.terminalFluxEnergy p datum.domain
                      (huτ.toLp (fun x => U (x,τ)))
                      (fun q : PParabolic.Space n ×
                        PParabolic.FunctionSpaces.Evolution.Time datum.bottom τ =>
                          HU (q.1,q.2.val)) ∧
                let ι := PParabolic.Existence.Evolution.horizonTimeInclusion
                  (b := datum.bottom) (le_of_lt hTτ);
                let VT := V.restrictHorizon (le_of_lt hTτ);
                let zTfun := fun t => z (ι t);
                let dTfun := fun t => dTilde (ι t);
                let vT := fun q => v (q.1, ι q.2);
                let GT := fun q => Gv (q.1, ι q.2);
                ∃ hzT : MemLp zTfun p.q
                    (PParabolic.FunctionSpaces.Evolution.timeMeasure
                      datum.bottom datum.top),
                ∃ hdT : MemLp dTfun p.dual.q
                    (PParabolic.FunctionSpaces.Evolution.timeMeasure
                      datum.bottom datum.top),
                  PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives
                    hn p datum.domain.geometry.1 datum.domain.geometry.2.2.1
                    VT zTfun vT GT ∧
                  MemLp vT 2
                    (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
                      datum.domain.carrier datum.bottom datum.top) ∧
                  MemLp GT p.q
                    (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
                      datum.domain.carrier datum.bottom datum.top) ∧
                  (fun t => PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap
                    (PParabolic.old_energy_exponent_bridge hn hp2) (zTfun t)) =ᵐ[
                      PParabolic.FunctionSpaces.Evolution.timeMeasure
                        datum.bottom datum.top] VT.interior ∧
                  PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
                    hn p datum.domain.geometry.1 datum.domain.geometry.2.2.1
                    (PParabolic.old_energy_exponent_bridge hn hp2) VT dTfun ∧
                  (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure
                      datum.bottom datum.top,
                    ∀ η : PParabolic.FunctionSpaces.DirichletSpace hn p
                      datum.domain.geometry.1 datum.domain.geometry.2.2.1,
                      Integrable (fun x => inner ℝ
                        (PParabolic.Equation.pFlux p (GT (x,t)))
                        (η.gradientLp x))
                        (PParabolic.FunctionSpaces.spatialMeasure datum.domain.carrier) ∧
                      Integrable (fun x => inner ℝ
                        (PParabolic.Equation.pFlux p
                          (HU (x,t.val))) (η.gradientLp x))
                        (PParabolic.FunctionSpaces.spatialMeasure datum.domain.carrier) ∧
                      -(dTfun t η) +
                        ∫ x, inner ℝ (PParabolic.Equation.pFlux p (GT (x,t)))
                          (η.gradientLp x)
                          ∂PParabolic.FunctionSpaces.spatialMeasure datum.domain.carrier =
                      2 * ∫ x, inner ℝ
                        (PParabolic.Equation.pFlux p (HU (x,t.val)))
                        (η.gradientLp x)
                        ∂PParabolic.FunctionSpaces.spatialMeasure datum.domain.carrier) ∧
                  (∀ φ : PParabolic.Analysis.smoothTestSubmodule
                      (datum.domain.carrier ×ˢ Ioo datum.bottom datum.top),
                    (∫ q, vT q * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
                        φ.val (q.1,q.2.val)
                      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
                        datum.domain.carrier datum.bottom datum.top) +
                    (∫ q, inner ℝ (PParabolic.Equation.pFlux p (GT q))
                      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
                        φ.val (q.1,q.2.val))
                      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
                        datum.domain.carrier datum.bottom datum.top) =
                    2 * (∫ q, inner ℝ (PParabolic.Equation.pFlux p
                        (HU (q.1,q.2.val)))
                      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
                        φ.val (q.1,q.2.val))
                      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
                        datum.domain.carrier datum.bottom datum.top)) ∧
                  let zT := hzT.toLp zTfun;
                  let dT := hdT.toLp dTfun;
                  let L_T := PParabolic.Existence.Internal.Replacement.backwardDerivativeFunctional hn p
                    datum.domain datum.bottom datum.top dT;
                  (∀ (x : PParabolic.FunctionSpaces.DirichletSpace hn p
                      datum.domain.geometry.1 datum.domain.geometry.2.2.1)
                    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ),
                    HasCompactSupport φ →
                    tsupport φ ⊆ Ioo datum.bottom datum.top →
                    L_T (PParabolic.FunctionSpaces.DirichletSpace.continuousTimeTensorToLp
                      φ hφ.continuous x).val =
                      -(∫ q, PParabolic.FunctionSpaces.DirichletSpace.valueToDual
                        (PParabolic.old_energy_exponent_bridge hn hp2) (zT q) x *
                          deriv φ q.val
                        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure
                          datum.bottom datum.top)) ∧
                  (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure
                      datum.bottom datum.top,
                    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure datum.domain.carrier,
                      Set.indicator datum.compactSet (fun _ => (1 : ℝ))
                        (x,t.val) ≤ (zT t).scalarLp x) ∧
                  ‖zT‖ ^ p.val + ‖L_T‖ ^ p.conjugate ≤
                    C * (PParabolic.GeneralReference.energyCost p datum u₀ G₀).toReal) := by
  let C : ℝ := 6 * PParabolic.Existence.Internal.Replacement.backwardDerivativeEnergyConstant p
  have hCp := PParabolic.Existence.Internal.Replacement.backward_energy_order_uniform_cost hn p hp2
  rcases hCp with ⟨hCpPos,hcostUniform⟩
  have hCpos : 0 < C := by
    dsimp [C]
    exact mul_pos (by norm_num) hCpPos
  refine ⟨hCpos, ?_⟩
  intro datum u₀ G₀ hcompetitor
  rcases PParabolic.Capacity.Internal.Variational.backward_energy_order_terminal_data hn p hp2 datum u₀ G₀
      hcompetitor with
    ⟨Gc,hclip,hclipCost,U,HU,w,hagree,hweak,hgradientOld,hw,hwvalue,
      hbounded,hHray,τ,hTτ,hτwindow,huτ,hMS,hUenergy,
      hwgradient,hHUmem,hET⟩
  have hbt : datum.bottom < datum.top := datum.bottom_lt_top
  have hbtτ : datum.bottom < τ := hbt.trans hTτ
  rcases PParabolic.Existence.Internal.Replacement.exists_terminal_flux_evolution_with_dual_bounds
      hn p hp2 datum.domain datum.bottom τ hbtτ U HU 1 (by norm_num)
      hbounded hweak huτ hHUmem with
    ⟨V,z,dTilde,v,Gv,hjoint,hvMem,hGvMem,hshared,hderiv,hterminal,
      hnormD,hrawSup,heq,hweakTest,hhor⟩
  let hproducer : BackwardCompetitorFields hn p hp2 datum.domain
      (b := datum.bottom) (τ := τ) hbtτ U HU huτ V z dTilde v Gv :=
    ⟨hjoint,hvMem,hGvMem,hshared,hderiv,hterminal,hnormD,hrawSup,
      heq,hweakTest,hhor⟩
  have hgu : (huτ.toLp (fun x => U (x,τ)) : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure datum.domain.carrier]
        fun x => U (x,τ) := huτ.coeFn_toLp
  have hwvalueWindow : ∀ᵐ t ∂volume.restrict (Ioo datum.bottom τ),
      ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure datum.domain.carrier]
          fun x => U (x,t) := by
    have htime : volume.restrict (Ioo datum.bottom τ) ≤
        volume.restrict (Ioi datum.bottom) :=
      Measure.restrict_mono_set volume fun _ ht => ht.1
    exact hwvalue.filter_mono (ae_mono htime)
  rcases PParabolic.Existence.Internal.Replacement.backward_energy_order_reflected_cap hn p hp2 datum.domain
      hbtτ U HU hweak hUenergy w hw hwvalueWindow hwgradient V z v Gv hjoint hvMem
      hGvMem hshared hweakTest with ⟨hdist,hflux⟩
  have hcap := PParabolic.Existence.Internal.Replacement.backward_energy_order_terminal_cap hn p hp2 datum.domain
      hbtτ U HU hUenergy (huτ.toLp (fun x => U (x,τ))) hgu hMS V hterminal
      v (fun t => z t) Gv hjoint hdist hflux
  have horder := hcap.2
  let sourceGradient : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time datum.bottom τ → PParabolic.HilbertVec n :=
    fun q => HU (q.1,q.2.val)
  have hcosts := hcostUniform datum.domain (b := datum.bottom) (τ := τ) hbtτ
      V z dTilde (huτ.toLp (fun x => U (x,τ))) hshared hderiv hterminal
      v Gv sourceGradient hjoint hGvMem hHUmem heq
  rcases hcosts with ⟨hderivativeCost,hgradientCost⟩
  let ι : PParabolic.FunctionSpaces.Evolution.Time datum.bottom datum.top →
      PParabolic.FunctionSpaces.Evolution.Time datum.bottom τ :=
    PParabolic.Existence.Evolution.horizonTimeInclusion (b := datum.bottom)
      (le_of_lt hTτ)
  let VT := V.restrictHorizon (le_of_lt hTτ)
  let zTfun := fun t => z (ι t)
  let dTfun := fun t => dTilde (ι t)
  let vT : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time datum.bottom datum.top → ℝ :=
    fun q => v (q.1, ι q.2)
  let GT : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time datum.bottom datum.top →
        PParabolic.HilbertVec n := fun q => Gv (q.1, ι q.2)
  rcases hhor datum.top hbt (by exact hTτ) with
    ⟨hjointT,hzT,hdT,hvT,hGT,hsharedT,hderivT,heqT,hweakT⟩
  let zT := hzT.toLp zTfun
  let dT := hdT.toLp dTfun
  let L_T := PParabolic.Existence.Internal.Replacement.backwardDerivativeFunctional hn p datum.domain
      datum.bottom datum.top dT
  have hjointProfile : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives
      hn p datum.domain.geometry.1 datum.domain.geometry.2.2.1 VT
      (fun t => zT t) vT GT := by
    refine ⟨hjointT.1,hjointT.2.1,? _⟩
    filter_upwards [hjointT.2.2,hzT.coeFn_toLp] with t ht hzt
    refine ⟨ht.1,? _⟩
    filter_upwards [ht.2] with x hx
    exact hx.trans (congrArg (fun a => a.gradientLp x) hzt).symm
  have hsharedLp : (fun t =>
      PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap
        (PParabolic.old_energy_exponent_bridge hn hp2) (zT t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure datum.bottom datum.top]
        VT.interior := by
    filter_upwards [hzT.coeFn_toLp,hsharedT] with t hzt hst
    rw [hzt]
    exact hst
  have hcontact : ∀ y ∈ datum.domain.carrier ×ˢ Ioo datum.bottom datum.top,
      Set.indicator datum.compactSet (fun _ => (1 : ℝ)) y ≤ U y := by
    intro y hy
    rw [hagree y hy]
    have hclipContact := hclip.2.2.2.2.1
    change y ∈ PParabolic.GeneralReference.cylinder datum.toReferenceCylinder at hy
    exact hclipContact ⟨y, hy⟩
  have hmajorRaw := backward_energy_order_order_feeds_majorant hn p hp2
      datum.domain hTτ datum.compactSet U v hcontact horder VT zTfun vT
      (by intro q; rfl) GT hjointT hsharedT
  have hmajor : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure
      datum.bottom datum.top,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure datum.domain.carrier,
        Set.indicator datum.compactSet (fun _ => (1 : ℝ)) (x,t.val) ≤
          (zT t).scalarLp x := by
    filter_upwards [hmajorRaw, hzT.coeFn_toLp] with t ht hzt
    filter_upwards [ht] with x hx
    rw [hzt]
    exact hx
  have hW := backward_energy_order_derivative_feeds_smoothing hn p hp2
      datum.domain datum.bottom datum.top VT zT dTfun hdT hsharedLp hderivT
  have hzProfile := backward_energy_order_profile_norm_eq hn p datum.domain
      zT vT GT hGT VT hjointProfile
  have hιmeas : Measurable ι := by
    change Measurable (PParabolic.Existence.Evolution.horizonTimeInclusion
      (b := datum.bottom) (le_of_lt hTτ))
    exact (continuous_subtype_val.subtype_mk _).measurable
  have hρmeas : Measurable (fun q : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time datum.bottom datum.top => (q.1, ι q.2)) :=
    measurable_fst.prodMk (hιmeas.comp measurable_snd)
  have hρmapLe :
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
        datum.domain.carrier datum.bottom datum.top).map
          (fun q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time
            datum.bottom datum.top => (q.1,ι q.2)) ≤
      PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
        datum.domain.carrier datum.bottom τ := by
    exact backward_energy_order_space_time_map_le datum.domain
      (b := datum.bottom) (T := datum.top) (τ := τ) (le_of_lt hTτ)
  have hρqmp : QuasiMeasurePreserving
      (fun q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time
        datum.bottom datum.top => (q.1, ι q.2))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
        datum.domain.carrier datum.bottom datum.top)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
        datum.domain.carrier datum.bottom τ) :=
    ⟨hρmeas.aemeasurable, Measure.absolutelyContinuous_of_le hρmapLe⟩
  have hGmapAE : (fun q : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time datum.bottom datum.top =>
        (hGvMem.toLp Gv) (q.1,ι q.2)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
        datum.domain.carrier datum.bottom datum.top]
        (fun q : PParabolic.Space n ×
          PParabolic.FunctionSpaces.Evolution.Time datum.bottom datum.top =>
            Gv (q.1,ι q.2)) :=
    hρqmp.ae_eq_comp hGvMem.coeFn_toLp
  have hGmapMem : MemLp (fun q : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time datum.bottom datum.top =>
        (hGvMem.toLp Gv) (q.1, ι q.2)) p.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
        datum.domain.carrier datum.bottom datum.top) :=
    hGT.ae_eq (by simpa [GT] using hGmapAE.symm)
  have hshortGradNormRaw := backward_energy_order_lp_map_norm_le p.q
      (fun q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time
        datum.bottom datum.top => (q.1,ι q.2)) hρmeas
      hρmapLe (hGvMem.toLp Gv) hGmapMem
  have hGTlpEq : hGT.toLp GT =
      hGmapMem.toLp (fun q : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time datum.bottom datum.top =>
          (hGvMem.toLp Gv) (q.1,ι q.2)) := by
    apply Lp.ext
    filter_upwards [hGT.coeFn_toLp, hGmapMem.coeFn_toLp, hGmapAE.symm] with q hGTco hMco hAE
    have hAE' : GT q = (hGvMem.toLp Gv) (q.1, ι q.2) := by
      simpa [GT] using hAE
    exact hGTco.trans (hAE'.trans hMco.symm)
  have hshortGradNorm : ‖hGT.toLp GT‖ ≤ ‖hGvMem.toLp Gv‖ := by
    rw [hGTlpEq]
    exact hshortGradNormRaw
  have hshortDNorm := backward_energy_order_lp_map_norm_le p.dual.q ι
      (continuous_subtype_val.subtype_mk _).measurable
      (backward_energy_order_time_map_le (le_of_lt hTτ)) dTilde hdT
  have hLnorm : ‖L_T‖ ≤ ‖dT‖ :=
    PParabolic.Existence.Internal.Replacement.backward_derivative_functional_norm_le hn p datum.domain
      datum.bottom datum.top dT
  have hLTbound : ‖L_T‖ ^ p.conjugate ≤
      PParabolic.Existence.Internal.Replacement.backwardDerivativeEnergyConstant p *
        PParabolic.Existence.Internal.Replacement.terminalFluxEnergy p datum.domain
          (huτ.toLp (fun x => U (x,τ))) sourceGradient := by
    have hqpos : 0 < p.conjugate := p.real_holder_conjugate.symm.pos
    calc
      ‖L_T‖ ^ p.conjugate ≤ ‖dT‖ ^ p.conjugate :=
        Real.rpow_le_rpow (norm_nonneg _) hLnorm hqpos.le
      _ ≤ ‖dTilde‖ ^ p.conjugate :=
        Real.rpow_le_rpow (norm_nonneg _) hshortDNorm hqpos.le
      _ ≤ _ := hderivativeCost
  have hshortGEnergy :
      (∫ q, ‖GT q‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
          datum.domain.carrier datum.bottom datum.top) ≤
        PParabolic.Existence.Internal.Replacement.backwardDerivativeEnergyConstant p *
          PParabolic.Existence.Internal.Replacement.terminalFluxEnergy p datum.domain
            (huτ.toLp (fun x => U (x,τ))) sourceGradient := by
    calc
      (∫ q, ‖GT q‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
            datum.domain.carrier datum.bottom datum.top) = ‖hGT.toLp GT‖ ^ p.val :=
        backward_energy_order_lp_energy p GT hGT
      _ ≤ ‖hGvMem.toLp Gv‖ ^ p.val :=
        Real.rpow_le_rpow (norm_nonneg _) hshortGradNorm p.pos.le
      _ = ∫ q, ‖Gv q‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
            datum.domain.carrier datum.bottom τ :=
        (backward_energy_order_lp_energy p Gv hGvMem).symm
      _ ≤ _ := hgradientCost
  have hzTbound : ‖zT‖ ^ p.val ≤
      PParabolic.Existence.Internal.Replacement.backwardDerivativeEnergyConstant p *
        PParabolic.Existence.Internal.Replacement.terminalFluxEnergy p datum.domain
          (huτ.toLp (fun x => U (x,τ))) sourceGradient := by
    calc
      ‖zT‖ ^ p.val = ‖hGT.toLp GT‖ ^ p.val := by rw [hzProfile]
      _ = ∫ q, ‖GT q‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
            datum.domain.carrier datum.bottom datum.top :=
        (backward_energy_order_lp_energy p GT hGT).symm
      _ ≤ _ := hshortGEnergy
  have htotal : ‖zT‖ ^ p.val + ‖L_T‖ ^ p.conjugate ≤
      2 * PParabolic.Existence.Internal.Replacement.backwardDerivativeEnergyConstant p *
        PParabolic.Existence.Internal.Replacement.terminalFluxEnergy p datum.domain
          (huτ.toLp (fun x => U (x,τ))) sourceGradient := by
    linarith [hzTbound, hLTbound]
  have hfinal : ‖zT‖ ^ p.val + ‖L_T‖ ^ p.conjugate ≤
      C * (PParabolic.GeneralReference.energyCost p datum u₀ G₀).toReal := by
    dsimp [C]
    calc
      ‖zT‖ ^ p.val + ‖L_T‖ ^ p.conjugate ≤
          2 * PParabolic.Existence.Internal.Replacement.backwardDerivativeEnergyConstant p *
            PParabolic.Existence.Internal.Replacement.terminalFluxEnergy p datum.domain
              (huτ.toLp (fun x => U (x,τ))) sourceGradient := htotal
      _ ≤ 2 * PParabolic.Existence.Internal.Replacement.backwardDerivativeEnergyConstant p *
            (3 * (PParabolic.GeneralReference.energyCost p datum u₀ G₀).toReal) := by
          exact mul_le_mul_of_nonneg_left hET (by positivity)
      _ = 6 * PParabolic.Existence.Internal.Replacement.backwardDerivativeEnergyConstant p *
            (PParabolic.GeneralReference.energyCost p datum u₀ G₀).toReal := by ring
  refine ⟨Gc,hclip,hclipCost,U,HU,w,hagree,hweak,hgradientOld,hw,hwvalue,
    hbounded,hHray,τ,hTτ,hτwindow,huτ,hMS,hUenergy,hwgradient,
    hET,V,z,dTilde,v,Gv,hproducer,horder,hderivativeCost,hgradientCost,?_⟩
  dsimp only [ι, VT, zTfun, dTfun, vT, GT]
  refine ⟨hzT, ?_⟩
  refine ⟨hdT, ?_⟩
  refine ⟨hjointT, ?_⟩
  refine ⟨hvT, ?_⟩
  refine ⟨hGT, ?_⟩
  refine ⟨hsharedT, ?_⟩
  refine ⟨hderivT, ?_⟩
  refine ⟨heqT, ?_⟩
  refine ⟨hweakT, ?_⟩
  exact ⟨hW,hmajor,hfinal⟩

end PParabolic.Capacity.Internal.Variational
end
