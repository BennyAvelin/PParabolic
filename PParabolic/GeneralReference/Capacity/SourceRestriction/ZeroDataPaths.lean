/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Capacity.SourceRestriction.BoundedDensity
public import PParabolic.Capacity.Infrastructure.Necessity.SourceRestrictionComparison

import PParabolic.Existence.Reaction.ReactionEvolutionExistenceUniqueness
import PParabolic.Capacity.Infrastructure.Necessity.RestrictedDensityHeightCapacity
import PParabolic.Regularity.Degenerate.ForcedFlux.SignedJoint

/-! Proof-specific construction of nonnegative zero-data source paths. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace PParabolic.Internal.TierC.SourceRestriction

private theorem path_nonnegative {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {hD : IsOpen D} {hDb : Bornology.IsBounded D}
    {b T M : ℝ} {ρ : PParabolic.Space n × ℝ → ℝ}
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (hReaction : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M
      (fun x t _ => ρ (x,t.val)))
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hsol : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution
      hn p hD hDb hp hbt 0 (fun x t _ => ρ (x,t.val)) P)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb)
    (δ : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hDb)
    (hW : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness
      hn p hD hDb hp (fun x t _ => ρ (x,t.val)) P z δ)
    (hρ0 : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      0 ≤ ρ (y.1,y.2.val)) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ P t x := by
  obtain ⟨w,hw,hint,hfull⟩ := hW.exists_lower_truncation_dissipative hp hReaction hρ0
  have hWeak := hW.2.2.2.1
  have hShared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (w t) =
        Lp.posPart (-P.interior t) := hfull.mono fun _ ht => ht.1
  have hδ : MemLp (fun t => -δ t) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    convert hW.2.1.neg using 1 <;> rfl
  obtain ⟨_, hEnergy⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.positivePartEnergy_time_identity hp hbt
      (-P) 0 hδ hw (hWeak.neg hp)
      (hShared.mono fun _ ht => by
        simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior,
          ContinuousMap.neg_apply, sub_zero] using ht)
  have hInitial : PParabolic.Analysis.Internal.Analysis.positivePartEnergy
      ((-P) (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) 0 = 0 := by
    apply (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mpr
    filter_upwards [Lp.ext_iff.mp hsol.1,
      Lp.coeFn_neg (P (PParabolic.FunctionSpaces.Evolution.initialTime hbt)),
      Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hn hz
    change (-(P (PParabolic.FunctionSpaces.Evolution.initialTime hbt))) x =
      -(P (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x) at hn
    change (0 : PParabolic.FunctionSpaces.ValueLp D) x = 0 at hz
    have hx' : P (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x = 0 := by
      calc
        P (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x =
            (0 : PParabolic.FunctionSpaces.ValueLp D) x := hx
        _ = 0 := hz
    change (-(P (PParabolic.FunctionSpaces.Evolution.initialTime hbt))) x ≤
      (0 : PParabolic.FunctionSpaces.ValueLp D) x
    rw [hn, hz, hx']
    simp
  intro t
  have hEq := hEnergy (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t t.property.1
  have hSign : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (-δ τ) (w τ) ≤ 0 := hfull.mono fun _ ht => ht.2
  have hI : (∫ τ, (-δ τ) (w τ)
      ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t) ≤ 0 :=
    integral_nonpos_of_ae (hSign.filter_mono (ae_mono Measure.restrict_le_self))
  rw [hInitial, sub_zero] at hEq
  have hZero : PParabolic.Analysis.Internal.Analysis.positivePartEnergy (-P t) 0 = 0 :=
    le_antisymm (hEq.trans_le hI)
      (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_nonneg _ _)
  have hLower := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mp hZero
  filter_upwards [hLower, Lp.coeFn_neg (P t), Lp.coeFn_zero ℝ 2
    (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hn hz
  change (-(P t)) x = -(P t x) at hn
  change (0 : PParabolic.FunctionSpaces.ValueLp D) x = 0 at hz
  change (-(P t)) x ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x at hx
  rw [hn, hz] at hx
  exact neg_nonpos.mp hx

private theorem ae_nonnegative_of_slices {n : ℕ}
    {D : Set (PParabolic.Space n)} {b T : ℝ}
    {P : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    {U : PParabolic.Space n × ℝ → ℝ}
    (hU : AEStronglyMeasurable U
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] P.interior t)
    (horder : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ P.interior t x) :
    ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ U y := by
  let U' : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ :=
    fun y => U (y.1,y.2.val)
  have hU' : AEStronglyMeasurable U'
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime
      (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure]
    exact hU
  let V := hU'.mk U'
  have hUV : U' =ᵐ[PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T] V :=
    hU'.ae_eq_mk
  have hSwapped := (Measure.measurePreserving_swap
      (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
      (ν := PParabolic.FunctionSpaces.spatialMeasure D)).quasiMeasurePreserving.ae hUV
  have hSections := Measure.ae_ae_of_ae_prod hSwapped
  have hVmeas : Measurable V := hU'.stronglyMeasurable_mk.measurable
  have hPred : MeasurableSet {y : PParabolic.FunctionSpaces.Evolution.Time b T ×
      PParabolic.Space n | 0 ≤ V (y.2,y.1)} :=
    measurableSet_le measurable_const (hVmeas.comp measurable_swap)
  have hTime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ V (x,t) := by
    filter_upwards [hSections,hshare,horder] with t hsec hshare horder
    filter_upwards [hsec,hshare,horder] with x hsec hshare horder
    change U' (x,t) = V (x,t) at hsec
    rw [← hsec]
    change 0 ≤ U (x,t.val)
    rw [hshare]
    exact horder
  have hProd := (Measure.ae_prod_iff_ae_ae hPred).2 hTime
  have hSwap := (Measure.measurePreserving_swap
    (μ := PParabolic.FunctionSpaces.spatialMeasure D)
    (ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).quasiMeasurePreserving.ae hProd
  have hPos : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      0 ≤ U' y := by
    filter_upwards [hUV,hSwap] with y hy hs
    exact hy ▸ hs
  exact (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp hPos)

/-- (manuscript, `s:source-restriction`): from the exact raw
 data, select one bounded-density reaction solution on every finite horizon.
The solutions share one globally glued value and one coherent gradient; their
signed smooth-test equation retains the original restricted source pairings. -/
theorem zero_data_paths
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (A : PParabolic.GeneralReference.ReferenceCylinder n)
    (d : PParabolic.GeneralReference.CapacityDatum n)
    (hsub : PParabolic.GeneralReference.cylinder d.toReferenceCylinder ⊆
      PParabolic.GeneralReference.cylinder A)
    (u f : PParabolic.Space n × ℝ → ℝ)
    (G₀ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
      A.domain.carrier A.bottom A.top u G₀)
    (hf : MemLp f ⊤ (volume.restrict (PParabolic.GeneralReference.cylinder A)))
    (hf0 : ∀ᵐ z ∂volume.restrict (PParabolic.GeneralReference.cylinder A), 0 ≤ f z)
    (hub : ∀ᵐ z ∂volume.restrict (PParabolic.GeneralReference.cylinder A),
      0 ≤ u z ∧ u z ≤ d.height)
    (heq : ∀ φ : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.GeneralReference.cylinder A),
      (∫ z in PParabolic.GeneralReference.cylinder A,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G₀ φ.val z) =
      ∫ z in PParabolic.GeneralReference.cylinder A, f z * φ.val z) :
    ∃ (P : ∀ T : ℝ, d.bottom < T →
          PParabolic.FunctionSpaces.Evolution.HPath d.domain.carrier d.bottom T)
      (z : ∀ (T : ℝ) (_hT : d.bottom < T), PParabolic.FunctionSpaces.Evolution.Time d.bottom T →
          PParabolic.FunctionSpaces.DirichletSpace hn p d.domain.geometry.1
            d.domain.geometry.2.2.1)
      (δ : ∀ (T : ℝ) (_hT : d.bottom < T), PParabolic.FunctionSpaces.Evolution.Time d.bottom T →
          PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
            d.domain.geometry.1 d.domain.geometry.2.2.1)
      (V : ∀ (T : ℝ) (_hT : d.bottom < T), PParabolic.Space n × ℝ → ℝ)
      (H : ∀ (T : ℝ) (_hT : d.bottom < T), PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (v : PParabolic.Space n × ℝ → ℝ)
      (gradV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ (T : ℝ) (hT : d.bottom < T), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
        d.domain.geometry.1 d.domain.geometry.2.2.1
        (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hp)
        hT 0 (fun x t _ =>
          PParabolic.Capacity.sourceDensityVersion A d.compactSet f hf (x,t.val)) (P T hT)) ∧
      (∀ (T : ℝ) (hT : d.bottom < T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p
          d.domain.geometry.1 d.domain.geometry.2.2.1
          (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hp)
          (fun x t _ => PParabolic.Capacity.sourceDensityVersion A d.compactSet f hf (x,t.val))
          (P T hT) (z T hT) (δ T hT)) ∧
      (∀ (T : ℝ) (hT : d.bottom < T), PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
        d.domain.carrier d.bottom T (V T hT) (H T hT)) ∧
      (∀ (T : ℝ) (hT : d.bottom < T), ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure d.bottom T,
        (fun x => V T hT (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.domain.carrier]
          (P T hT).interior t ∧
        (fun x => H T hT (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.domain.carrier]
          ((z T hT t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n)) ∧
      (∀ (T₁ : ℝ) (h₁ : d.bottom < T₁) (T₂ : ℝ) (h₂ : d.bottom < T₂)
        (t : ℝ) (htb : d.bottom ≤ t)
        (ht₁ : t ≤ T₁) (ht₂ : t ≤ T₂),
        P T₁ h₁ ⟨t,htb,ht₁⟩ = P T₂ h₂ ⟨t,htb,ht₂⟩) ∧
      AEStronglyMeasurable v (volume.restrict
        (d.domain.carrier ×ˢ Ioi d.bottom)) ∧
      (∀ (T : ℝ) (hT : d.bottom < T), v =ᵐ[volume.restrict
        (PParabolic.spaceTimeCylinder d.domain.carrier d.bottom T)] V T hT) ∧
      PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
        (d.domain.carrier ×ˢ Ioi d.bottom) v ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
        (d.domain.carrier ×ˢ Ioi d.bottom) v gradV ∧
      (∀ (T : ℝ) (hT : d.bottom < T), gradV =ᵐ[volume.restrict
        (PParabolic.spaceTimeCylinder d.domain.carrier d.bottom T)] H T hT) ∧
      (∀ (T : ℝ) (_hT : d.bottom < T), ∀ᵐ y ∂volume.restrict
        (PParabolic.spaceTimeCylinder d.domain.carrier d.bottom T), 0 ≤ v y) ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule
          (PParabolic.GeneralReference.cylinder d.toReferenceCylinder),
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v gradV φ.val)
          (volume.restrict (PParabolic.GeneralReference.cylinder d.toReferenceCylinder)) ∧
        (∫ y in PParabolic.GeneralReference.cylinder d.toReferenceCylinder,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v gradV φ.val y) =
        ∫ y in d.compactSet, f y * φ.val y := by
  classical
  let K := d.compactSet
  let D := d.domain.carrier
  let Ω := D ×ˢ Ioi d.bottom
  let ρ := PParabolic.Capacity.sourceDensityVersion A K f hf
  let M := (eLpNorm f ⊤ (volume.restrict
    (PParabolic.GeneralReference.cylinder A))).toReal
  let hpE := PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hp
  have hsource := PParabolic.Capacity.sourceDensityVersion_spec hn p hp A d hsub u f G₀ hu hf hf0 hub heq
  rcases hsource with ⟨hρmeas₀,hρbound₀,_,hρae,hfK,_,_,_,_,_,_,_,_⟩
  have hρmeas : Measurable ρ := by simpa [ρ, K] using hρmeas₀
  have hρbound : ∀ y, 0 ≤ ρ y ∧ ρ y ≤ M := by
    simpa [ρ, K, M] using hρbound₀
  have hM : 0 ≤ M := by
    dsimp [M]
    exact ENNReal.toReal_nonneg
  have hD : IsOpen D := d.domain.geometry.1
  have hDb : Bornology.IsBounded D := d.domain.geometry.2.2.1
  have hDboundary : PParabolic.Analysis.HasLipschitzBoundary D :=
    d.domain.geometry.2.2.2
  have hReaction (T : ℝ) (hT : d.bottom < T) :
      PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D d.bottom T M
        (fun x t _ => ρ (x,t.val)) := by
    have hmeas : Measurable (fun y : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time d.bottom T => ρ (y.1,y.2.val)) :=
      hρmeas.comp (measurable_fst.prodMk
        (measurable_subtype_coe.comp measurable_snd))
    refine ⟨⟨fun _ => hmeas.nullMeasurable,
      Filter.Eventually.of_forall fun _ => continuous_const⟩, ?_⟩
    filter_upwards with y
    refine ⟨?_, antitone_const⟩
    intro s
    rw [abs_of_nonneg (hρbound (y.1,y.2.val)).1]
    exact (hρbound (y.1,y.2.val)).2
  have hExists (T : ℝ) (hT : d.bottom < T) :
      ∃ P : PParabolic.FunctionSpaces.Evolution.HPath D d.bottom T,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hD hDb
          hpE hT 0 (fun x t _ => ρ (x,t.val)) P ∧
        (∃ z : PParabolic.FunctionSpaces.Evolution.Time d.bottom T →
              PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb,
          ∃ δ : PParabolic.FunctionSpaces.Evolution.Time d.bottom T →
              PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hDb,
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p hD hDb
            hpE (fun x t _ => ρ (x,t.val)) P z δ) := by
    obtain ⟨P,hsol,⟨z,δ,_U,_H,hw,_hrep,_henergy⟩,_huniq⟩ :=
      PParabolic.existsUnique_reaction_solution n hn p hpE D hD hDb hDboundary
        d.bottom T hT M (fun x t _ => ρ (x,t.val)) (hReaction T hT) 0
    exact ⟨P,hsol,⟨z,δ,hw⟩⟩
  choose P hsol hzδ using hExists
  choose z δ hW using hzδ
  have hRaw (T : ℝ) (hT : d.bottom < T) :
      ∃ V H,
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D d.bottom T V H ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure d.bottom T,
          (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (P T hT).interior t ∧
          (fun x => H (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            ((z T hT t).gradientLp :
              PParabolic.Space n → PParabolic.HilbertVec n)) := by
    obtain ⟨V,H,hE,hshare,_hmem,_hpositive⟩ :=
      (hW T hT).exists_forced_raw_joint_equation hpE hT (hReaction T hT)
    exact ⟨V,H,hE,hshare⟩
  choose V H hEnergy hShare using hRaw
  have hcompat (T₁ : ℝ) (h₁ : d.bottom < T₁)
      (T₂ : ℝ) (h₂ : d.bottom < T₂)
      (t : ℝ) (htb : d.bottom ≤ t) (ht₁ : t ≤ T₁) (ht₂ : t ≤ T₂) :
      P T₁ h₁ ⟨t,htb,ht₁⟩ = P T₂ h₂ ⟨t,htb,ht₂⟩ := by
    rcases le_total T₁ T₂ with h12 | h21
    · have hh := PParabolic.Existence.Internal.reaction_evolution_horizon_compatible
        n hn p hpE D hD hDb hDboundary d.bottom T₁ T₂ h₁ h12 M
        (fun x τ _ => ρ (x,τ.val)) (hReaction T₂ h₂) 0
        (P T₁ h₁) (P T₂ h₂) (hsol T₁ h₁) (hsol T₂ h₂)
      exact hh ⟨t,htb,ht₁⟩
    · have hh := PParabolic.Existence.Internal.reaction_evolution_horizon_compatible
        n hn p hpE D hD hDb hDboundary d.bottom T₂ T₁ h₂ h21 M
        (fun x τ _ => ρ (x,τ.val)) (hReaction T₁ h₁) 0
        (P T₂ h₂) (P T₁ h₁) (hsol T₂ h₂) (hsol T₁ h₁)
      have ht₂' : t ≤ T₂ := ht₂
      have hrev := hh ⟨t,htb,ht₂'⟩
      exact hrev.symm
  have hUm (T : ℝ) (hT : d.bottom < T) :
      AEStronglyMeasurable (V T hT)
        (volume.restrict (PParabolic.spaceTimeCylinder D d.bottom T)) := by
    have hh := (hEnergy T hT).value_memLp.aestronglyMeasurable
    simpa [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      PParabolic.spaceTimeCylinder, Measure.prod_restrict, ← Measure.volume_eq_prod] using hh
  have hShareP (T : ℝ) (hT : d.bottom < T) :
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure d.bottom T,
        (fun x => V T hT (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (P T hT).interior t := (hShare T hT).mono fun _ hh => hh.1
  obtain ⟨v,hvm,hVeq⟩ :=
    PParabolic.Capacity.Internal.Necessity.compatible_energy_paths_measurable_glue
      D hD d.bottom d.bottom P hcompat V hUm hShareP
  have hlocal_and_gradient :=
    PParabolic.Capacity.Internal.Necessity.finite_energy_representative_local
      p D hD d.bottom d.bottom v V hvm hVeq (fun T hT => ⟨H T hT,hEnergy T hT⟩)
  obtain ⟨hlocal,gradV,hcoherent⟩ := hlocal_and_gradient
  have hGradEq :=
    (PParabolic.Capacity.Internal.Necessity.coherent_gradient_pairing_on_horizons
      p D hD d.bottom d.bottom v gradV V
      (fun T hT => H T hT) hlocal hcoherent hVeq hEnergy).1
  refine ⟨P,z,δ,V,H,v,gradV,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun T hT => hsol T hT
  · exact hW
  · exact hEnergy
  · exact hShare
  · exact hcompat
  · exact hvm
  · exact hVeq
  · exact hlocal
  · exact hcoherent
  · exact hGradEq
  · constructor
    · intro T hT
      have hρ0 : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D d.bottom T,
          0 ≤ ρ (y.1,y.2.val) := by
        filter_upwards with y
        exact (hρbound (y.1,y.2.val)).1
      have hPathNonneg := path_nonnegative hpE hT (hReaction T hT) (P T hT)
        (hsol T hT) (z T hT) (δ T hT) (hW T hT) hρ0
      have horder : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure d.bottom T,
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
            0 ≤ (P T hT).interior t x := by
        exact Filter.Eventually.of_forall fun t => by
          exact hPathNonneg (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
      have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D d.bottom T =
          volume.restrict (PParabolic.spaceTimeCylinder D d.bottom T) := by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict,
          ← Measure.volume_eq_prod]
        rfl
      have hUm' : AEStronglyMeasurable (V T hT)
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D d.bottom T) := by
        rw [hmeasure]
        exact hUm T hT
      have hjoint := ae_nonnegative_of_slices hUm' (hShareP T hT) horder
      have hVpos : ∀ᵐ y ∂volume.restrict (PParabolic.spaceTimeCylinder D d.bottom T),
          0 ≤ V T hT y := by
        rw [← hmeasure]
        exact hjoint
      filter_upwards [hVpos, hVeq T hT] with y hy heq
      rw [heq]
      exact hy
    · intro φ
      let T₀ := d.top
      have hT₀ : d.bottom < T₀ := d.bottom_lt_top
      have hQ : PParabolic.GeneralReference.cylinder d.toReferenceCylinder =
          PParabolic.spaceTimeCylinder D d.bottom T₀ := by
        rfl
      have hCM : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D d.bottom T₀ =
          volume.restrict (PParabolic.spaceTimeCylinder D d.bottom T₀) := by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict,
          ← Measure.volume_eq_prod]
        rfl
      have hKQ : K ⊆ PParabolic.spaceTimeCylinder D d.bottom T₀ := by
        simpa [PParabolic.GeneralReference.cylinder, D, T₀] using d.subset
      let f₀ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time d.bottom T₀ → ℝ :=
        fun y => ρ (y.1,y.2.val)
      have hf₀meas : Measurable f₀ :=
        hρmeas.comp (measurable_fst.prodMk
          (measurable_subtype_coe.comp measurable_snd))
      have hf₀ : MemLp f₀ ⊤
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D d.bottom T₀) := by
        apply memLp_top_of_bound hf₀meas.aestronglyMeasurable M
        filter_upwards with y
        rw [Real.norm_eq_abs, abs_of_nonneg (hρbound (y.1,y.2.val)).1]
        exact (hρbound (y.1,y.2.val)).2
      let Z : PParabolic.FunctionSpaces.Evolution.Time d.bottom T₀ → PParabolic.Sobolev p hD :=
        fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap
          (z T₀ hT₀ t)
      have hFull : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness
          hn p hD hDb hpE (P T₀ hT₀) Z (δ T₀ hT₀) :=
        (hW T₀ hT₀).toFullEnergyWitness hpE
      have hForced : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation
          hn p hD hDb hpE f₀ Z (δ T₀ hT₀) := by
        filter_upwards [(hW T₀ hT₀).2.2.2.2] with t ht
        intro ψ
        simpa only [f₀, Z,
          PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using ht ψ
      have hShareFull : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure d.bottom T₀,
          (fun x => V T₀ hT₀ (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (P T₀ hT₀).interior t ∧
          (fun x => H T₀ hT₀ (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            ((Z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) := by
        filter_upwards [hShare T₀ hT₀] with t ht
        exact ⟨ht.1, by simpa [Z] using ht.2⟩
      have hSigned := PParabolic.Regularity.Internal.Necessity.fullEnergy_forced_joint_equation
        hn p hD hDb hpE hT₀ (P T₀ hT₀) Z (δ T₀ hT₀) hFull f₀ hf₀ hForced
        (V T₀ hT₀) (H T₀ hT₀) (hEnergy T₀ hT₀) hShareFull φ
      have hVIntegrable : Integrable
          (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (V T₀ hT₀) (H T₀ hT₀) φ.val)
          (volume.restrict (PParabolic.spaceTimeCylinder D d.bottom T₀)) := by
        rw [← hCM]
        exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand
          (h := hEnergy T₀ hT₀) hDb φ.property.1 φ.property.2.1
      have hCongruent : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v gradV φ.val =ᵐ[
          volume.restrict (PParabolic.spaceTimeCylinder D d.bottom T₀)]
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (V T₀ hT₀) (H T₀ hT₀) φ.val := by
        filter_upwards [hVeq T₀ hT₀, hGradEq T₀ hT₀] with y hv hG
        simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hv, hG]
      have hSignedSubtype :
          (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time d.bottom T₀,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (V T₀ hT₀) (H T₀ hT₀) φ.val (y.1,y.2.val)
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D d.bottom T₀) =
          ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time d.bottom T₀,
            f₀ y * φ.val (y.1,y.2.val)
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D d.bottom T₀ := by
        calc
          _ = ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time d.bottom T₀,
              -V T₀ hT₀ (y.1,y.2.val) *
                  PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (y.1,y.2.val) +
                inner ℝ (PParabolic.Equation.pFlux p (H T₀ hT₀ (y.1,y.2.val)))
                  (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (y.1,y.2.val))
              ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D d.bottom T₀ := by
                apply integral_congr_ae
                filter_upwards with y
                rfl
          _ = ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time d.bottom T₀,
              f₀ y * φ.val (y.1,y.2.val)
              ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D d.bottom T₀ := by
                simpa only [f₀] using hSigned
      have hSignedRaw :
          (∫ y in PParabolic.spaceTimeCylinder D d.bottom T₀,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (V T₀ hT₀) (H T₀ hT₀) φ.val y) =
          ∫ y in PParabolic.spaceTimeCylinder D d.bottom T₀, ρ y * φ.val y := by
        calc
          _ = ∫ y : PParabolic.Space n × ℝ,
              PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
                (V T₀ hT₀) (H T₀ hT₀) φ.val y
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D d.bottom T₀ := by
                rw [hCM]
          _ = ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time d.bottom T₀,
              PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
                (V T₀ hT₀) (H T₀ hT₀) φ.val (y.1,y.2.val)
              ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D d.bottom T₀ :=
                (PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure
                  D d.bottom T₀ _).symm
          _ = ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time d.bottom T₀,
              f₀ y * φ.val (y.1,y.2.val)
              ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D d.bottom T₀ := hSignedSubtype
          _ = ∫ y : PParabolic.Space n × ℝ, ρ y * φ.val y
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D d.bottom T₀ :=
                by
                  simpa only [f₀] using
                    PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure
                      D d.bottom T₀ (fun y => ρ y * φ.val y)
          _ = ∫ y in PParabolic.spaceTimeCylinder D d.bottom T₀, ρ y * φ.val y := by
                rw [hCM]
      have hDensityAE : ρ =ᵐ[volume.restrict
          (PParabolic.spaceTimeCylinder D d.bottom T₀)]
          PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f :=
        hρae.filter_mono (ae_mono Measure.restrict_le_self)
      have hSourceIntegral :
          (∫ y in PParabolic.spaceTimeCylinder D d.bottom T₀, ρ y * φ.val y) =
          ∫ y in K, f y * φ.val y := by
        have hPairAE : (fun y => ρ y * φ.val y) =ᵐ[volume.restrict
            (PParabolic.spaceTimeCylinder D d.bottom T₀)]
            (fun y => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y *
              φ.val y) := by
          filter_upwards [hDensityAE] with y hy
          rw [hy]
        have hIndicatorFun :
            (fun y => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y *
              φ.val y) = fun y => K.indicator (fun z => f z * φ.val z) y := by
          funext y
          by_cases hy : y ∈ K <;>
            simp [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity, hy]
        calc
          _ = ∫ y in PParabolic.spaceTimeCylinder D d.bottom T₀,
              PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y * φ.val y :=
                integral_congr_ae hPairAE
          _ = ∫ y in PParabolic.spaceTimeCylinder D d.bottom T₀,
              K.indicator (fun y => f y * φ.val y) y := by
                rw [hIndicatorFun]
          _ = ∫ y in K, f y * φ.val y := by
                rw [integral_indicator d.isCompact.isClosed.measurableSet,
                  Measure.restrict_restrict_of_subset hKQ]
      constructor
      · simpa [PParabolic.GeneralReference.cylinder, D, T₀] using hVIntegrable.congr hCongruent.symm
      · have hCongruentIntegral := integral_congr_ae hCongruent
        calc
          (∫ y in PParabolic.GeneralReference.cylinder d.toReferenceCylinder,
              PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v gradV φ.val y) =
              ∫ y in PParabolic.spaceTimeCylinder D d.bottom T₀,
                PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v gradV φ.val y := by
                  simp [PParabolic.GeneralReference.cylinder, D, T₀]
          _ = ∫ y in PParabolic.spaceTimeCylinder D d.bottom T₀,
                PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
                  (V T₀ hT₀) (H T₀ hT₀) φ.val y := hCongruentIntegral
          _ = ∫ y in K, f y * φ.val y := hSignedRaw.trans hSourceIntegral

end PParabolic.Internal.TierC.SourceRestriction

end
