/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.Obstacle.ExistsPenaltyFamilyDegenerate.FiniteHorizonProfileLimit
import PParabolic.Equation.Weak.LocalSobolevCoherence
import PParabolic.Obstacle.Penalty.Sufficiency.ZeroTraceHorizonGluing

/-!
Global profile and weak-gradient coherence for the selected degenerate penalty family.
-/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate

private noncomputable def liftHorizonProfile {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {b T : ℝ}
    (f : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.ZeroTraceClass p hD) :
    ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD :=
  Function.extend Subtype.val f (fun _ => 0)

private theorem lift_horizon_profile_comp {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {b T : ℝ}
    (f : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.ZeroTraceClass p hD) :
    liftHorizonProfile p hD f ∘ Subtype.val = f := by
  funext t
  change Function.extend Subtype.val f (fun _ => 0) (Subtype.val t) = f t
  exact Subtype.val_injective.extend_apply _ _ _

private theorem lift_horizon_profile_memLp {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {b T : ℝ}
    (f : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.ZeroTraceClass p hD)
    (hf : MemLp f p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    MemLp (liftHorizonProfile p hD f) p.q (volume.restrict (Ioo b T)) := by
  have hmap : Measure.map Subtype.val (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      volume.restrict (Ioo b T) := by
    rw [PParabolic.FunctionSpaces.Evolution.timeMeasure,
      map_comap_subtype_coe measurableSet_Ioo]
  rw [← hmap]
  apply (MeasurableEmbedding.subtype_coe (s := Ioo b T) measurableSet_Ioo).memLp_map_measure_iff.mpr
  change MemLp (liftHorizonProfile p hD f ∘ Subtype.val) p.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  rw [lift_horizon_profile_comp]
  exact hf

private theorem lift_horizon_profile_e_Lp_norm_le {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {b T : ℝ}
    (f : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.ZeroTraceClass p hD)
    (B : ℝ) (hB : eLpNorm f p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ ENNReal.ofReal B) :
    eLpNorm (liftHorizonProfile p hD f) p.q (volume.restrict (Ioo b T)) ≤
      ENNReal.ofReal B := by
  have hmap : Measure.map Subtype.val (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      volume.restrict (Ioo b T) := by
    rw [PParabolic.FunctionSpaces.Evolution.timeMeasure,
      map_comap_subtype_coe measurableSet_Ioo]
  rw [← hmap]
  calc
    _ = eLpNorm (liftHorizonProfile p hD f ∘ Subtype.val) p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
      (MeasurableEmbedding.subtype_coe (s := Ioo b T) measurableSet_Ioo).eLpNorm_map_measure
    _ = eLpNorm f p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
      rw [lift_horizon_profile_comp]
    _ ≤ _ := hB

private theorem lift_horizon_limit_value {n : ℕ} (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b a E C T : ℝ)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (U : PParabolic.Space n × ℝ → ℝ)
    (d : FiniteHorizonProfileLimitData p D b T a E C u G U) :
    ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((liftHorizonProfile p D.geometry.1 d.limit t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => U (x,t) := by
  rw [← map_comap_subtype_coe measurableSet_Ioo (volume : Measure ℝ),
    (MeasurableEmbedding.subtype_coe (s := Ioo b T) measurableSet_Ioo).ae_map_iff]
  filter_upwards [d.limit_value] with t ht
  have heq : liftHorizonProfile p D.geometry.1 d.limit t.val = d.limit t := by
    change Function.extend Subtype.val d.limit (fun _ => 0) (Subtype.val t) = d.limit t
    exact Subtype.val_injective.extend_apply _ _ _
  rw [heq]
  exact ht

private theorem global_profile_matches_horizon {n : ℕ} (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b a E C : ℝ)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (U : PParabolic.Space n × ℝ → ℝ)
    (w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1)
    (hwValue : ∀ᵐ t ∂volume.restrict (Ioi b),
      ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => U (x,t))
    (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hHcoh : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (D.carrier ×ˢ Ioi b) U H)
    (T : ℝ) (d : FiniteHorizonProfileLimitData p D b T a E C u G U) :
    ((fun t : PParabolic.FunctionSpaces.Evolution.Time b T => w t.val) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure b T] d.limit) ∧
    H =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T]
      d.gradient := by
  have htimeSubset : Ioo b T ⊆ Ioi b := fun _ ht => ht.1
  have hwValueT : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => U (x,t) :=
    hwValue.filter_mono (ae_mono (Measure.restrict_mono htimeSubset le_rfl))
  have hwValueTime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((w t.val).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => U (x,t.val) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hwValueT
  have hprofile : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => w t.val) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure b T] d.limit := by
    filter_upwards [hwValueTime, d.limit_value] with t hw hd
    apply PParabolic.FunctionSpaces.ZeroTraceClass.value_injective p D.geometry.1
    apply Lp.ext
    exact hw.trans hd.symm
  have hΩTsubset : PParabolic.spaceTimeCylinder D.carrier b T ⊆ D.carrier ×ˢ Ioi b := by
    intro z hz
    rw [PParabolic.spaceTimeCylinder] at hz
    exact ⟨hz.1, hz.2.1⟩
  have hHmeasT : AEStronglyMeasurable H
      (volume.restrict (PParabolic.spaceTimeCylinder D.carrier b T)) :=
    hHcoh.1.mono_measure (Measure.restrict_mono hΩTsubset le_rfl)
  have hHenergyT : ∀ (D' : Set (PParabolic.Space n)) (hD' : IsOpen D')
      (a' T' : ℝ), a' < T' → IsCompact (closure (PParabolic.spaceTimeCylinder D' a' T')) →
      closure (PParabolic.spaceTimeCylinder D' a' T') ⊆
        PParabolic.spaceTimeCylinder D.carrier b T →
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D' a' T' U H := by
    intro D' hD' a' T' haT' hc hs
    exact hHcoh.2 D' hD' a' T' haT' hc (hs.trans hΩTsubset)
  have hdLocal :=
    (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toLocalEnergy
      (h := d.gradient_energy)).open_carriers
  have hΩTopen : IsOpen (PParabolic.spaceTimeCylinder D.carrier b T) := by
    rw [PParabolic.spaceTimeCylinder]
    exact D.geometry.1.prod isOpen_Ioo
  obtain ⟨K, _hKm, _hKE, _hPair, hUnique⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient
      p hΩTopen U hdLocal.1
  have hKH := (hUnique H hHmeasT hHenergyT).1
  have hKd := (hUnique d.gradient hdLocal.2.1 hdLocal.2.2).1
  have hgradient : H =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder D.carrier b T)]
      d.gradient := hKH.symm.trans hKd
  have hμT : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T =
      volume.restrict (D.carrier ×ˢ Ioo b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
  rw [PParabolic.spaceTimeCylinder] at hgradient
  rw [← hμT] at hgradient
  exact ⟨hprofile, hgradient⟩

/-- The fixed finite-horizon limits give one future-time zero-trace profile and one
ambient weak gradient, with the profile value and all compactly supported weak
pairings tied to the same limit `U`; both global fields restrict to each supplied
finite-horizon limit package. (manuscript, `lem:penalty`) -/
theorem global_gradient_profile_coherence {n : ℕ} (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b a E C : ℝ)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (U : PParabolic.Space n × ℝ → ℝ)
    (hdata : ∀ T (_hT : b < T),
      Nonempty (FiniteHorizonProfileLimitData p D b T a E C u G U)) :
    ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1,
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      MemLp w p.q (volume.restrict (Ioi b)) ∧
      (∀ᵐ t ∂volume.restrict (Ioi b),
        ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => U (x,t)) ∧
      (∀ T (d : FiniteHorizonProfileLimitData p D b T a E C u G U),
        ((fun t : PParabolic.FunctionSpaces.Evolution.Time b T => w t.val) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure b T] d.limit) ∧
        H =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T]
          d.gradient) ∧
      AEStronglyMeasurable H (volume.restrict (D.carrier ×ˢ Ioi b)) ∧
      (∀ (D' : Set (PParabolic.Space n)) (_hD' : IsOpen D') (a' T' : ℝ), a' < T' →
        IsCompact (closure (PParabolic.spaceTimeCylinder D' a' T')) →
        closure (PParabolic.spaceTimeCylinder D' a' T') ⊆ D.carrier ×ˢ Ioi b →
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D' a' T' U H ∧
        MemLp (fun z => PParabolic.Equation.pFlux p (H z))
          (ENNReal.ofReal p.conjugate)
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D' a' T')) ∧
      (∀ φ : PParabolic.Space n × ℝ → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ D.carrier ×ˢ Ioi b →
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ)
          (volume.restrict (D.carrier ×ˢ Ioi b))) := by
  classical
  let Ω : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioi b
  let B : ℝ := C * (E ^ p.val⁻¹)
  let Btop : ℝ≥0∞ := ENNReal.ofReal B
  have hBtop : Btop < ∞ := ENNReal.ofReal_lt_top
  let d (T : ℝ) (hT : b < T) := Classical.choice (hdata T hT)
  have hprofiles : ∀ T : ℝ, b < T →
      ∃ f : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1,
        MemLp f p.q (volume.restrict (Ioo b T)) ∧
        eLpNorm f p.q (volume.restrict (Ioo b T)) ≤ Btop ∧
        ∀ᵐ t ∂volume.restrict (Ioo b T),
          ((f t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => U (x,t) := by
    intro T hT
    let dT := d T hT
    let f : PParabolic.FunctionSpaces.Evolution.Time b T →
        PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1 := dT.limit
    let w := liftHorizonProfile p D.geometry.1 f
    have hfMem : MemLp f p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
      Lp.memLp dT.limit
    have hnorm : eLpNorm f p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
        ENNReal.ofReal B := by
      calc
        _ = ENNReal.ofReal (ENNReal.toReal (eLpNorm dT.limit p.q
            (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) := by
          simpa only [f] using
            (ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top dT.limit)).symm
        _ = ENNReal.ofReal ‖dT.limit‖ := by rw [Lp.norm_def]
        _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal dT.limit_norm
    refine ⟨w, lift_horizon_profile_memLp p D.geometry.1 f hfMem, ?_, ?_⟩
    · exact lift_horizon_profile_e_Lp_norm_le p D.geometry.1 f B hnorm
    · exact lift_horizon_limit_value p D b a E C T u G U dT
  obtain ⟨w, hwMem, hwValue⟩ :=
    PParabolic.Obstacle.Internal.Sufficiency.Penalization.zeroTrace_global_of_uniform_horizon_profiles
      p D.carrier D.geometry.1 b U Btop hBtop hprofiles

  let Q : ℕ → Set (PParabolic.Space n × ℝ) :=
    fun k => D.carrier ×ˢ Ioo b (b + (k : ℝ) + 1)
  have hTnat (k : ℕ) : b < b + (k : ℝ) + 1 := by
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hμQ (k : ℕ) :
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b
        (b + (k : ℝ) + 1) = volume.restrict (Q k) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hcover : (⋃ k, Q k) = Ω := by
    ext y
    rcases y with ⟨x,t⟩
    simp only [mem_iUnion, Q, Ω, mem_prod, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨k, hx, hb, _⟩
      exact ⟨hx,hb⟩
    · rintro ⟨hx,hb⟩
      obtain ⟨k,hk⟩ := exists_nat_gt (t-b)
      have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      refine ⟨k,hx,hb,?_⟩
      linarith
  have hUmeas : AEStronglyMeasurable U (volume.restrict Ω) := by
    rw [← hcover]
    apply aestronglyMeasurable_iUnion_iff.mpr
    intro k
    rw [← hμQ k]
    exact (d (b + (k : ℝ) + 1) (hTnat k)).value_memLp.aestronglyMeasurable
  have hΩ : IsOpen Ω := D.geometry.1.prod isOpen_Ioi
  have hlocal :
      PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Ω U := by
    refine ⟨hUmeas, ?_⟩
    intro D' hD' a' T' haT' hc hs
    by_cases hDempty : D' = ∅
    · refine ⟨fun _ => 0, MemLp.zero, ?_⟩
      filter_upwards [] with t
      apply (ae_restrict_iff' hD'.measurableSet).2
      filter_upwards [] with x hx
      have hfalse : x ∈ (∅ : Set (PParabolic.Space n)) := by
        simpa only [hDempty] using hx
      exact False.elim ((Set.notMem_empty x) hfalse)
    · have hDne : D'.Nonempty := Set.nonempty_iff_ne_empty.mpr hDempty
      obtain ⟨x,hx⟩ := hDne
      obtain ⟨k,hk⟩ := exists_nat_gt (T' - b)
      have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      let T := b + (k : ℝ) + 1
      have hT : b < T := by dsimp [T]; linarith
      have hTupper : T' < T := by dsimp [T]; linarith
      have hDsubset : D' ⊆ D.carrier := by
        intro x' hx'
        let t := (a' + T') / 2
        have ht : t ∈ Ioo a' T' := by dsimp [t]; constructor <;> linarith
        have hz : (x',t) ∈ PParabolic.spaceTimeCylinder D' a' T' := by
          rw [PParabolic.spaceTimeCylinder]
          exact ⟨hx',ht⟩
        exact (hs (subset_closure hz)).1
      have htime : Ioo a' T' ⊆ Ioo b T := by
        intro t ht
        have hz : (x,t) ∈ PParabolic.spaceTimeCylinder D' a' T' := by
          rw [PParabolic.spaceTimeCylinder]
          exact ⟨hx,ht⟩
        have hΩt := hs (subset_closure hz)
        exact ⟨hΩt.2, ht.2.trans hTupper⟩
      let dT := d T hT
      have hsmall :
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D' a' T' U dT.gradient :=
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict
          dT.gradient_energy hDsubset htime
      exact (PParabolic.Equation.Internal.SobolevFoundations.local_profile_iff_energy
        p hD' (D.geometry.2.2.1.subset hDsubset) a' T' U
        hsmall.value_memLp.aestronglyMeasurable).mpr ⟨dT.gradient,hsmall⟩
  obtain ⟨H,hHm,hHE,hPairInt,_hUnique⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient
      p hΩ U hlocal
  have hHcoh : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω U H :=
    ⟨hHm, fun D' hD' a' T' haT' hc hs => (hHE D' hD' a' T' haT' hc hs).1⟩
  refine ⟨w,H,hwMem,hwValue,?_,hHm,?_,hPairInt⟩
  · intro T d
    exact global_profile_matches_horizon p D b a E C u G U w hwValue H hHcoh T d
  · intro D' hD' a' T' haT' hc hs
    exact hHE D' hD' a' T' haT' hc hs


end PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate
