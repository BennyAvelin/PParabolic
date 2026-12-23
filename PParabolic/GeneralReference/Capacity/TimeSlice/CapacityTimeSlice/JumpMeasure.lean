/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Existence.Evolution.HomogeneousSemigroup
public import PParabolic.GeneralReference.ObstacleMeasure
public import PParabolic.GeneralReference.ObstaclePotential

import PParabolic.GeneralReference.Obstacle.ObstacleMeasureCharacterization
import PParabolic.Capacity.RieszMeasure.RepresentativeIndependence
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.CanonicalPasteAssembly
import PParabolic.GeneralReference.Obstacle.ObstaclePotentialCharacterization

/-! Proof-specific identification of the coefficient-one time-slice jump measure for the  capacity argument. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.haveILetI false
noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.CapacityTimeSlice

local instance instDecidableCarrierMem {n : ℕ} (D : GeneralReference.ReferenceDomain n) :
    DecidablePred (fun x : Space n => x ∈ D.carrier) :=
  fun x => Classical.propDecidable (x ∈ D.carrier)

/-- (arXiv:2610.26466v1, `lem:capacity-time-slice`):
the canonical old value at `T` and its separate raised L² trace determine a
single coefficient-one slice measure, which augments the old / measure
to the full Riesz measure of the same canonical concatenation. -/
theorem jump_measure {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (b T a : ℝ)
    (hbT : b < T) (ha : 0 ≤ a)
    (ψ : GeneralReference.ObstacleDatum D b)
    (hψcont : Continuous ψ.function)
    (hψa : ∀ z, ψ.function z ≤ a)
    (hψT : ∀ z ∈ tsupport ψ.function, z.2 < T)
    (x₀ : Space n) (ρ : ℝ)
    (hF : HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x₀) ρ ⊆ D.carrier) :
    let F : Set (Space n) :=
      HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x₀) ρ
    let Ω : Set (Space n × ℝ) := GeneralReference.continuation D b
    let μD : Measure (Space n) := FunctionSpaces.spatialMeasure D.carrier
    let μv : Measure Ω := GeneralReference.obstacleMeasure hn p hp D b ψ
    let i : F → Ω := fun x =>
      ⟨(x.val, T), by exact ⟨hF x.property, hbT⟩⟩
    let μT (v : Space n × ℝ → ℝ) : Measure Ω :=
      Measure.map i
        ((Measure.comap (Subtype.val : F → Space n) μD).withDensity
          (fun x => ENNReal.ofReal (a - v (i x).val)))
    ∃ (v : Space n × ℝ → ℝ) (f g : FunctionSpaces.ValueLp D.carrier)
        (Vg : Space n × ℝ → ℝ)
        (Kg G0 : Space n × ℝ → HilbertVec n)
        (q Ureal : Space n × ℝ → ℝ),
      (∀ z : Ω, v z.val = GeneralReference.obstaclePotential hn p hp D b ψ z) ∧
      ContinuousOn v Ω ∧
      IsWeakSupersolution p Ω v ∧
      (∀ z ∈ Ω, 0 ≤ v z ∧ v z ≤ a) ∧
      ((f : Space n → ℝ) =ᵐ[μD] fun x => v (x,T)) ∧
      ((g : Space n → ℝ) =ᵐ[μD] fun x =>
        if _hx : x ∈ D.carrier then
          let vT := v (x,T)
          vT + (a - vT) * F.indicator (fun _ => (1 : ℝ)) x
        else 0) ∧
      Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω v G0 ∧
      q =ᵐ[volume.restrict (D.carrier ×ˢ Ioi T)] Vg ∧
      IsPParabolic p (D.carrier ×ˢ Ioi T) q ∧
      (∀ t (ht : T < t), (fun x => q (x,t)) =ᵐ[μD]
        PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T ⟨t - T, sub_nonneg.mpr ht.le⟩ g) ∧
      (Ureal = fun z => if T < z.2 then q z else v z) ∧
      IsSuperparabolic p Ω (fun z => (Ureal z : EReal)) ∧
      (∀ z ∈ Ω, 0 ≤ v z ∧ v z ≤ Ureal z ∧ Ureal z ≤ a) ∧
      Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω Ureal
        (fun z => if T < z.2 then Kg z else G0 z) ∧
      IsWeakSupersolutionWith p Ω Ureal (fun z => if T < z.2 then Kg z else G0 z) ∧
      IsRieszMeasure p Ω v μv ∧
      IsRieszMeasure p Ω Ureal (μv + μT v) ∧
      (∀ φ : Analysis.smoothTestSubmodule Ω,
        let HW : Space n × ℝ → HilbertVec n := fun z => if T < z.2 then Kg z else G0 z
        Integrable (Equation.LocalEnergy.Weak.weakIntegrand p Ureal HW φ.val)
          (volume.restrict Ω) ∧
        (∫ z in Ω, Equation.LocalEnergy.Weak.weakIntegrand p Ureal HW φ.val z) =
          ∫ z : Ω, φ.val z.val ∂(μv + μT v)) := by
  classical
  let F : Set (Space n) :=
    HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x₀) ρ
  let Ω : Set (Space n × ℝ) := GeneralReference.continuation D b
  let μD : Measure (Space n) := FunctionSpaces.spatialMeasure D.carrier
  let μv : Measure Ω := GeneralReference.obstacleMeasure hn p hp D b ψ
  let i : F → Ω := fun x =>
    ⟨(x.val, T), by exact ⟨hF x.property, hbT⟩⟩
  let μT (u : Space n × ℝ → ℝ) : Measure Ω :=
    Measure.map i
      ((Measure.comap (Subtype.val : F → Space n) μD).withDensity
        (fun x => ENNReal.ofReal (a - u (i x).val)))

  have hΩopen : IsOpen Ω := by
    change IsOpen (D.carrier ×ˢ Ioi b)
    exact D.geometry.1.prod isOpen_Ioi

  have hFcompact : IsCompact F := by
    dsimp [F]
    exact (isCompact_closedBall (HilbertVec.ofVec x₀) ρ).image
      (HilbertVec.continuousLinearEquivVec n).continuous
  have hFmeas : MeasurableSet F := hFcompact.measurableSet

  obtain ⟨v, f, g, hmatch, hvcont, hzero, hweakOld, hvbounds, hsuperOld,
      hparaOff, hf, hg, hfgBounds, hboundary, hsemigroup⟩ :=
    PParabolic.Internal.TierC.CapacityAddedTimeSlice.canonical_glue hn p hp D b T a hbT ha ψ hψcont hψa hψT x₀ ρ hF
  rcases hsemigroup with ⟨hSinitial, hScont, hScontract, hSsemigroup, hfuture⟩
  rcases hfuture with
    ⟨Sg, Vg, Kg, Qg, hSgT, hSgcont, hSgray, hVgmeas, hVgloc, hVgcoh,
      hQgmem, hQgval, hQggrad, hVgfinite, hVgbounds, hKgmem, hKgenergy,
      hWzero, hqdata⟩
  rcases hqdata with ⟨q, hq, hqV, hqBounds, hqSections, hG0data⟩
  rcases hG0data with ⟨G0, hG0coh, hG0tail⟩
  rcases hG0tail with ⟨hG0finite, hUdata⟩
  rcases hUdata with
    ⟨Ureal, hUdef, hUsuper, hUae, hUzero, hUbounds, hUesslim, hAllc⟩

  let B (k : ℕ) : Set (Space n × ℝ) :=
    D.carrier ×ˢ Ioo b (T + (k : ℝ) + 1)
  have htop (k : ℕ) : T < T + (k : ℝ) + 1 := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hcover : (⋃ k, B k) = Ω := by
    ext z
    constructor
    · simp only [mem_iUnion]
      rintro ⟨k, hz⟩
      exact ⟨hz.1, hz.2.1⟩
    · intro hz
      obtain ⟨k, hk⟩ := exists_nat_gt (z.2 - T)
      refine mem_iUnion.mpr ⟨k, ?_⟩
      refine ⟨hz.1, hz.2, ?_⟩
      change z.2 < T + (k : ℝ) + 1
      linarith

  have hValueAEM : AEStronglyMeasurable Ureal (volume.restrict Ω) := by
    rw [← hcover]
    apply aestronglyMeasurable_iUnion_iff.mpr
    intro k
    rcases hAllc (T + (k : ℝ) + 1) (htop k) with
      ⟨_, _, _, _, _, _, hWeakU, _⟩
    exact hWeakU.1.1

  have hGradientAEM : AEStronglyMeasurable
      (fun z => if T < z.2 then Kg z else G0 z) (volume.restrict Ω) := by
    rw [← hcover]
    apply aestronglyMeasurable_iUnion_iff.mpr
    intro k
    rcases hAllc (T + (k : ℝ) + 1) (htop k) with
      ⟨_, _, _, _, _, hCoherentU, _, _⟩
    exact hCoherentU.1

  have hCoherentU : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω Ureal
      (fun z => if T < z.2 then Kg z else G0 z) := by
    refine ⟨hGradientAEM, ?_⟩
    intro E hE s t hst hcompact hsub
    let c : ℝ := max (T + 1) (t + 1)
    have hcT : T < c := by
      dsimp [c]
      exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have htc : t < c := by
      dsimp [c]
      exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hclosure :
        closure (spaceTimeCylinder E s t) = closure E ×ˢ Icc s t := by
      rw [spaceTimeCylinder, closure_prod_eq, closure_Ioo hst.ne]
    have hsubBc : closure (spaceTimeCylinder E s t) ⊆
        D.carrier ×ˢ Ioo b c := by
      intro z hz
      have hz' : z ∈ closure E ×ˢ Icc s t := hclosure ▸ hz
      have hzΩ := hsub hz
      exact ⟨hzΩ.1, hzΩ.2, lt_of_le_of_lt hz'.2.2 htc⟩
    rcases hAllc c hcT with ⟨_, _, _, _, _, hCoherentU, _, _⟩
    exact hCoherentU.2 E hE s t hst hcompact hsubBc

  have hRaw : Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Ω Ureal
      (fun z => if T < z.2 then Kg z else G0 z) := by
    refine ⟨hValueAEM, hGradientAEM, ?_⟩
    intro E hE hcompact s t hst hsub
    have hclosure :
        closure (spaceTimeCylinder E s t) = closure E ×ˢ Icc s t := by
      rw [spaceTimeCylinder, closure_prod_eq, closure_Ioo hst.ne]
    have hcompactCylinder : IsCompact (closure (spaceTimeCylinder E s t)) := by
      rw [hclosure]
      exact hcompact.prod isCompact_Icc
    exact hCoherentU.2 E hE s t hst hcompactCylinder (hclosure ▸ hsub)

  have hOldPot : GeneralReference.IsPotentialRieszMeasure p Ω
      (GeneralReference.balayage p D b ψ) μv := by
    simpa [μv] using
      (GeneralReference.obstacleMeasure_characterization hn p hp D b ψ μv).2 rfl
  rcases hOldPot with ⟨_, vold, hvold, hRieszOldAny⟩
  have hvBal : ∀ z : Ω, ((v z.val : ℝ) : EReal) =
      GeneralReference.balayage p D b ψ z := by
    have hfun : (fun z : Ω => v z.val) =
        GeneralReference.obstaclePotential hn p hp D b ψ := by
      funext z
      exact hmatch z
    exact (GeneralReference.obstaclePotential_characterization hn p hp D b ψ
      (fun z : Ω => v z.val)).2 hfun
  have hvoldEq : EqOn vold v Ω := by
    intro y hy
    let z : Ω := ⟨y, hy⟩
    apply EReal.coe_injective
    exact (hvold z).trans (hvBal z).symm
  have hRieszOldAnyV := PParabolic.IsRieszMeasure.congr_on p Ω hΩopen
    vold v hvoldEq μv hRieszOldAny
  rcases hRieszOldAnyV with ⟨hμvLocal, hμvRegular, Gv, hGv, hμvTests⟩

  obtain ⟨Gstar, hGstarMeas, hGstarEnergy, hGstarInt, hGstarUnique⟩ :=
    Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hΩopen v
      hweakOld.1
  have hGstarG0 : Gstar =ᵐ[volume.restrict Ω] G0 :=
    (hGstarUnique G0 hG0coh.1 hG0coh.2).1
  have hGstarGv : Gstar =ᵐ[volume.restrict Ω] Gv :=
    (hGstarUnique Gv hGv.1 hGv.2).1
  have hG0Gv : G0 =ᵐ[volume.restrict Ω] Gv := hGstarG0.symm.trans hGstarGv
  have hOldTestsG0 : ∀ φ : Analysis.smoothTestSubmodule Ω,
      Integrable (Equation.LocalEnergy.Weak.weakIntegrand p v G0 φ.val)
          (volume.restrict Ω) ∧
        (∫ z in Ω, Equation.LocalEnergy.Weak.weakIntegrand p v G0 φ.val z) =
          ∫ z : Ω, φ.val z.val ∂μv := by
    intro φ
    have hResidual :
        Equation.LocalEnergy.Weak.weakIntegrand p v G0 φ.val =ᵐ[volume.restrict Ω]
          Equation.LocalEnergy.Weak.weakIntegrand p v Gv φ.val := by
      filter_upwards [hG0Gv] with z hz
      simp only [Equation.LocalEnergy.Weak.weakIntegrand, hz]
    refine ⟨(hμvTests φ).1.congr hResidual.symm, ?_⟩
    calc
      (∫ z in Ω, Equation.LocalEnergy.Weak.weakIntegrand p v G0 φ.val z) =
          ∫ z in Ω, Equation.LocalEnergy.Weak.weakIntegrand p v Gv φ.val z :=
        integral_congr_ae hResidual
      _ = ∫ z : Ω, φ.val z.val ∂μv := (hμvTests φ).2
  have hOldRiesz : IsRieszMeasure p Ω v μv :=
    ⟨hμvLocal, hμvRegular, G0, hG0coh, hOldTestsG0⟩

  let νbase : Measure F := Measure.comap (Subtype.val : F → Space n) μD
  let density : F → ℝ≥0∞ := fun x => ENNReal.ofReal (a - v (i x).val)
  let atom : Measure Ω := Measure.map i (νbase.withDensity density)
  let HW : Space n × ℝ → HilbertVec n := fun z => if T < z.2 then Kg z else G0 z

  letI : IsFiniteMeasure μD :=
    isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
  have hbaseUniv : νbase Set.univ = μD F := by
    dsimp [νbase]
    rw [comap_subtype_coe_apply hFmeas μD Set.univ]
    simp
  have hbaseFinite : IsFiniteMeasure νbase := by
    refine ⟨?_⟩
    rw [hbaseUniv]
    exact measure_lt_top μD F
  letI : IsFiniteMeasure νbase := hbaseFinite

  have hi : Measurable i := by
    apply Continuous.measurable
    exact (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  have hiCont : Continuous i := by
    exact (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  have hvF : Continuous (fun x : F => v (i x).val) := by
    apply continuousOn_univ.mp
    exact hvcont.comp (continuous_subtype_val.comp hiCont).continuousOn
      (fun x _ => (i x).property)
  have hdensity : Measurable density := by
    dsimp [density]
    exact ENNReal.continuous_ofReal.measurable.comp (continuous_const.sub hvF).measurable
  have hcoef (x : F) : 0 ≤ a - v (i x).val ∧ a - v (i x).val ≤ a := by
    have h := hvbounds (i x).val (i x).property
    constructor <;> linarith
  have hdensityBound (x : F) : density x ≤ ENNReal.ofReal a := by
    dsimp [density]
    exact ENNReal.ofReal_le_ofReal (hcoef x).2
  have hdensityIntegral : (∫⁻ x : F, density x ∂νbase) < ∞ := by
    calc
      (∫⁻ x : F, density x ∂νbase) ≤
          ∫⁻ x : F, ENNReal.ofReal a ∂νbase :=
        lintegral_mono fun x => hdensityBound x
      _ = ENNReal.ofReal a * νbase Set.univ := by rw [lintegral_const]
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hbaseFinite.measure_univ_lt_top
  have hsourceFinite : IsFiniteMeasure (νbase.withDensity density) :=
    isFiniteMeasure_withDensity (ne_of_lt hdensityIntegral)
  have hAtomFinite : IsFiniteMeasure atom := by
    dsimp [atom]
    exact Measure.isFiniteMeasure_map _ _
  letI : IsFiniteMeasure atom := hAtomFinite

  have hOldLocal : IsLocallyFiniteMeasure μv := hμvLocal
  letI : IsLocallyFiniteMeasure μv := hOldLocal
  have hTotalLocal : IsLocallyFiniteMeasure (μv + μT v) := by
    refine ⟨fun z => ?_⟩
    obtain ⟨s, hzs, hsOpen, hμs⟩ := Measure.exists_isOpen_measure_lt_top μv z
    refine ⟨s, hsOpen.mem_nhds hzs, ?_⟩
    rw [Measure.add_apply μv (μT v) s]
    have hAtoms : μT v s ≤ μT v Set.univ := measure_mono (subset_univ s)
    rw [ENNReal.add_lt_top]
    exact ⟨hμs, lt_of_le_of_lt hAtoms (measure_lt_top (μT v) Set.univ)⟩
  have hTotalRegular : Measure.Regular (μv + μT v) := by
    letI : IsLocallyFiniteMeasure (μv + μT v) := hTotalLocal
    letI : LocallyCompactSpace Ω := hΩopen.locallyCompactSpace
    exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _

  have hAtomPair (φ : Analysis.smoothTestSubmodule Ω) :
      (∫ z : Ω, φ.val z.val ∂atom) =
        ∫ x, (F.indicator (fun x => a - v (x,T)) x) * φ.val (x,T) ∂μD := by
    have hφcont : Continuous (fun z : Ω => φ.val z.val) :=
      φ.property.1.continuous.comp continuous_subtype_val
    have hdenTop : ∀ᵐ x ∂νbase, density x < ∞ := by
      filter_upwards with x
      exact ENNReal.ofReal_lt_top
    have hpoint (x : F) : (density x).toReal = a - v (i x).val := by
      dsimp [density]
      exact ENNReal.toReal_ofReal (hcoef x).1
    calc
      (∫ z : Ω, φ.val z.val ∂atom) =
          ∫ x : F, φ.val (i x).val ∂νbase.withDensity density := by
        dsimp [atom]
        rw [MeasureTheory.integral_map hi.aemeasurable
          hφcont.stronglyMeasurable.aestronglyMeasurable]
      _ = ∫ x : F, (density x).toReal • φ.val (i x).val ∂νbase :=
        integral_withDensity_eq_integral_toReal_smul hdensity hdenTop _
      _ = ∫ x : F, (a - v (i x).val) * φ.val (i x).val ∂νbase := by
        apply integral_congr_ae
        filter_upwards with x
        rw [hpoint x, smul_eq_mul]
      _ = ∫ x in F, (a - v (x,T)) * φ.val (x,T) ∂μD := by
        simpa [νbase, i] using
          (integral_subtype_comap hFmeas
            (fun x : Space n => (a - v (x,T)) * φ.val (x,T)))
      _ = ∫ x, (F.indicator (fun x => (a - v (x,T)) * φ.val (x,T)) x) ∂μD := by
        rw [← integral_indicator hFmeas]
      _ = ∫ x, (F.indicator (fun x => a - v (x,T)) x) * φ.val (x,T) ∂μD := by
        apply integral_congr_ae
        filter_upwards with x
        by_cases hx : x ∈ F <;> simp [hx]

  have hCompactRestriction (φ : Analysis.smoothTestSubmodule Ω) :
      HasCompactSupport (fun z : Ω => φ.val z.val) := by
    have htsCompact : IsCompact (tsupport φ.val) := φ.property.2.1
    let K : Set Ω := (Subtype.val : Ω → Space n × ℝ) ⁻¹' tsupport φ.val
    have hKcompact : IsCompact K := by
      apply (Topology.IsEmbedding.subtypeVal.isCompact_iff).2
      have hKimage : (Subtype.val : Ω → Space n × ℝ) '' K = tsupport φ.val := by
        ext z
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact hy
        · intro hz
          exact ⟨⟨z, φ.property.2.2 hz⟩, hz, rfl⟩
      rw [hKimage]
      exact htsCompact
    have htsupportRestr : tsupport (fun z : Ω => φ.val z.val) ⊆ K := by
      change closure {z : Ω | φ.val z.val ≠ 0} ⊆ K
      apply closure_minimal
      · intro z hz
        exact mem_preimage.mpr (subset_closure hz)
      · exact hKcompact.isClosed
    exact hKcompact.of_isClosed_subset (isClosed_tsupport _) htsupportRestr

  have hDelta : (fun x => g x - f x) =ᵐ[μD]
      fun x => F.indicator (fun x => a - v (x,T)) x := by
    filter_upwards [hf, hg, ae_restrict_mem D.geometry.1.measurableSet]
      with x hfx hgx hxD
    rw [hgx, hfx]
    by_cases hxF : x ∈ F
    · have hInd : F.indicator (fun _ : Space n => (1 : ℝ)) x = 1 :=
        Set.indicator_of_mem hxF (fun _ => 1)
      have hcoef : F.indicator (fun y : Space n => a - v (y,T)) x = a - v (x,T) :=
        Set.indicator_of_mem hxF (fun y => a - v (y,T))
      rw [dif_pos hxD, hInd, hcoef]
      ring
    · have hInd : F.indicator (fun _ : Space n => (1 : ℝ)) x = 0 :=
        Set.indicator_of_notMem hxF (fun _ => 1)
      have hcoef : F.indicator (fun y : Space n => a - v (y,T)) x = 0 :=
        Set.indicator_of_notMem hxF (fun y => a - v (y,T))
      rw [dif_pos hxD, hInd, hcoef]
      ring

  have hAtomIntegrable (φ : Analysis.smoothTestSubmodule Ω) :
      Integrable (fun z : Ω => φ.val z.val) atom := by
    have htsCompact : IsCompact (tsupport φ.val) := φ.property.2.1
    obtain ⟨C, hC⟩ := htsCompact.bddAbove_image
      (continuous_norm.comp φ.property.1.continuous).continuousOn
    let C' : ℝ := max C 0 + 1
    have hC'nonneg : 0 ≤ C' := by
      dsimp [C']
      exact add_nonneg (le_max_right C 0) (by norm_num)
    have hCC' : C ≤ C' := by
      dsimp [C']
      exact (le_max_left C 0).trans (le_add_of_nonneg_right (by norm_num))
    apply Integrable.of_mem_Icc (-C') C'
    · exact (φ.property.1.continuous.comp continuous_subtype_val).measurable.aemeasurable
    · filter_upwards with z
      by_cases hz : z.val ∈ tsupport φ.val
      · have h : ‖φ.val z.val‖ ≤ C := hC (mem_image_of_mem _ hz)
        rw [Real.norm_eq_abs] at h
        have habs := abs_le.mp h
        exact ⟨(neg_le_neg hCC').trans habs.1, habs.2.trans hCC'⟩
      · have hzero : φ.val z.val = 0 := image_eq_zero_of_notMem_tsupport hz
        simp [hzero, hC'nonneg]

  have hNewTests (φ : Analysis.smoothTestSubmodule Ω) :
      Integrable (Equation.LocalEnergy.Weak.weakIntegrand p Ureal HW φ.val)
        (volume.restrict Ω) ∧
      (∫ z in Ω, Equation.LocalEnergy.Weak.weakIntegrand p Ureal HW φ.val z) =
        ∫ z : Ω, φ.val z.val ∂(μv + μT v) := by
    have hIntU := hRaw.integrable_weakIntegrand hΩopen φ
    let hResidual : Space n × ℝ → ℝ :=
      Equation.LocalEnergy.Weak.weakIntegrand p Ureal HW φ.val
    let hResidualOld : Space n × ℝ → ℝ :=
      Equation.LocalEnergy.Weak.weakIntegrand p v G0 φ.val
    have htsCompact : IsCompact (tsupport φ.val) := φ.property.2.1
    obtain ⟨M, hM⟩ := htsCompact.bddAbove_image continuous_snd.continuousOn
    let c : ℝ := max (T + 1) (M + 1)
    have hcT : T < c := by
      dsimp [c]
      exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hMc : M < c := by
      dsimp [c]
      exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have htsBc : tsupport φ.val ⊆ D.carrier ×ˢ Ioo b c := by
      intro z hz
      have hzΩ := φ.property.2.2 hz
      have hzt := hM (mem_image_of_mem (fun y : Space n × ℝ => y.2) hz)
      exact ⟨hzΩ.1, hzΩ.2, lt_of_le_of_lt hzt hMc⟩
    let φc : Analysis.smoothTestSubmodule (D.carrier ×ˢ Ioo b c) :=
      ⟨φ.val, φ.property.1, φ.property.2.1, htsBc⟩
    rcases hAllc c hcT with
      ⟨_, _, _, _, _, _, _, hUtest⟩
    have hUfinite := hUtest φc
    have hUtoAll : (∫ z in D.carrier ×ˢ Ioo b c, hResidual z) =
        ∫ z, hResidual z := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      simpa [hResidual] using
        (Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
          p Ureal HW φ.val (fun hm => hz (htsBc hm)))
    have hOldtoAll : (∫ z in D.carrier ×ˢ Ioo b c, hResidualOld z) =
        ∫ z, hResidualOld z := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      simpa [hResidualOld] using
        (Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
          p v G0 φ.val (fun hm => hz (htsBc hm)))
    have hUtoΩ : (∫ z in Ω, hResidual z) = ∫ z, hResidual z := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      simpa [hResidual] using
        (Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
          p Ureal HW φ.val (fun hm => hz (φ.property.2.2 hm)))
    have hOldtoΩ : (∫ z in Ω, hResidualOld z) = ∫ z, hResidualOld z := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      simpa [hResidualOld] using
        (Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
          p v G0 φ.val (fun hm => hz (φ.property.2.2 hm)))
    have hResidualId :
        (∫ z in Ω, hResidual z) =
          (∫ z in Ω, hResidualOld z) +
            ∫ x, (g x - f x) * φ.val (x,T) ∂μD := by
      calc
        (∫ z in Ω, hResidual z) = ∫ z, hResidual z := hUtoΩ
        _ = (∫ z in D.carrier ×ˢ Ioo b c, hResidual z) := hUtoAll.symm
        _ = (∫ z in D.carrier ×ˢ Ioo b c, hResidualOld z) +
              ∫ x, (g x - f x) * φ.val (x,T) ∂μD := by
          simpa [hResidual, hResidualOld, φc] using hUfinite.2
        _ = (∫ z in Ω, hResidualOld z) +
              ∫ x, (g x - f x) * φ.val (x,T) ∂μD := by rw [hOldtoAll, hOldtoΩ]
    have hJumpEq :
        (∫ x, (g x - f x) * φ.val (x,T) ∂μD) =
          ∫ z : Ω, φ.val z.val ∂atom := by
      calc
        (∫ x, (g x - f x) * φ.val (x,T) ∂μD) =
            ∫ x, (F.indicator (fun x => a - v (x,T)) x) * φ.val (x,T) ∂μD := by
          apply integral_congr_ae
          filter_upwards [hDelta] with x hx
          rw [hx]
        _ = ∫ z : Ω, φ.val z.val ∂atom := (hAtomPair φ).symm
    have hAtomInt := hAtomIntegrable φ
    have hcompactRestr := hCompactRestriction φ
    have hOldMeasureInt : Integrable (fun z : Ω => φ.val z.val) μv := by
      letI : IsLocallyFiniteMeasure μv := hμvLocal
      exact (φ.property.1.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport hcompactRestr
    refine ⟨hIntU, ?_⟩
    calc
      (∫ z in Ω, Equation.LocalEnergy.Weak.weakIntegrand p Ureal HW φ.val z) =
          (∫ z in Ω, hResidualOld z) +
            ∫ x, (g x - f x) * φ.val (x,T) ∂μD := by
          simpa [hResidual, hResidualOld] using hResidualId
      _ = (∫ z : Ω, φ.val z.val ∂μv) +
            ∫ z : Ω, φ.val z.val ∂atom := by
          have hOldTestEq : (∫ z in Ω, hResidualOld z) =
              ∫ z : Ω, φ.val z.val ∂μv := by
            simpa [hResidualOld] using (hOldTestsG0 φ).2
          rw [hOldTestEq, hJumpEq]
      _ = ∫ z : Ω, φ.val z.val ∂(μv + μT v) := by
          simpa [atom, μT, νbase, density] using
            (integral_add_measure hOldMeasureInt hAtomInt).symm

  have hNewRiesz : IsRieszMeasure p Ω Ureal (μv + μT v) :=
    ⟨hTotalLocal, hTotalRegular, HW, hCoherentU, hNewTests⟩
  have hWeakU : IsWeakSupersolutionWith p Ω Ureal HW := by
    refine ⟨hRaw, ?_⟩
    intro φ hφ
    rw [(hNewTests φ).2]
    exact integral_nonneg (fun z => hφ z.val)

  exact ⟨v, f, g, Vg, Kg, G0, q, Ureal, hmatch, hvcont, hweakOld,
    hvbounds, hf, hg, hG0coh, hqV, hq, hqSections, hUdef, hUsuper, hUbounds,
    hCoherentU, hWeakU, hOldRiesz, hNewRiesz, hNewTests⟩

end PParabolic.Internal.TierC.CapacityTimeSlice
