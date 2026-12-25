/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Existence.Evolution.HomogeneousSemigroup
import PParabolic.Equation.Weak.OpenDomain.Locality
public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityTimeSlice.ContractionCoherence
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityTimeSlice.JumpDatum
import PParabolic.Supersolutions.Continuation.ZeroPastPasting
import PParabolic.Supersolutions.Continuation.HomogeneousRay
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageLateralLimit.Proof
public import PParabolic.GeneralReference.ObstaclePotential
public import PParabolic.GeneralReference.HasZeroReferenceValues
import PParabolic.Supersolutions.Comparison.TimePasting
import PParabolic.Existence.CauchyDirichlet.HomogeneousOrder
import PParabolic.Supersolutions.Capacity.WeakToSuperparabolicLsc
import PParabolic.Supersolutions.ConstantFutureExtension
import PParabolic.GeneralReference.Continuation.ZeroReferenceValues
import PParabolic.Supersolutions.Comparison.Locality

/-! Proof-specific canonical time pasting for the capacity added-time-slice argument. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.CapacityAddedTimeSlice

/-- The fixed homogeneous ray has one global raw energy representative and zero-trace profile; pasting it to the old profile preserves zero reference values. (arXiv:2610.26466v1, `lem:capacity-time-slice`) -/
theorem canonical_glue_global_tail {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n) {b T a : ℝ}
    (hbT : b < T) (ha : 0 ≤ a)
    (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ g x ∧ g x ≤ a)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hzero : PParabolic.GeneralReference.HasZeroReferenceValues p D b v) :
    ∃ (S : Set.Ici T → PParabolic.FunctionSpaces.ValueLp D.carrier)
      (V : PParabolic.Space n × ℝ → ℝ)
      (K : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (Q : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1),
      S (⟨T, Set.mem_Ici.mpr le_rfl⟩ : Set.Ici T) = g ∧
      Continuous S ∧
      (∀ t : Set.Ici T,
        S t = PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T
          ⟨t.val - T, Set.mem_Ici.mpr (sub_nonneg.mpr t.property)⟩ g) ∧
      AEStronglyMeasurable V
        (volume.restrict (D.carrier ×ˢ Set.Ioi T)) ∧
      PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev
        p (D.carrier ×ˢ Set.Ioi T) V ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient
        p (D.carrier ×ˢ Set.Ioi T) V K ∧
      MemLp Q p.q (volume.restrict (Set.Ioi T)) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioi T),
        ((Q t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          fun x => V (x, t)) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioi T),
        ((Q t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          fun x => K (x, t)) ∧
      (∀ c (hTc : T < c),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier T c V K ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure T c,
          (fun x => V (x, t.val)) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure D.carrier]
            (PParabolic.Equation.Evolution.homogeneousPath hn p hp D T g c hTc).interior t) ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule
            (PParabolic.spaceTimeCylinder D.carrier T c),
          Integrable
            (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V K φ.val)
            (volume.restrict (PParabolic.spaceTimeCylinder D.carrier T c)) ∧
          (∫ y in PParabolic.spaceTimeCylinder D.carrier T c,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V K φ.val y) = 0) ∧
      (∀ᵐ y ∂volume.restrict (D.carrier ×ˢ Set.Ioi T),
        0 ≤ V y ∧ V y ≤ a) ∧
      MemLp K p.q (volume.restrict (D.carrier ×ˢ Set.Ioi T)) ∧
      (∫⁻ y, ‖K y‖ₑ ^ p.val ∂volume.restrict (D.carrier ×ˢ Set.Ioi T)) ≤
        ENNReal.ofReal (‖g‖ ^ 2 / 2) ∧
      PParabolic.GeneralReference.HasZeroReferenceValues p D b
        (fun z => if T < z.2 then V z else v z) := by
  obtain ⟨S, hST, hScont, hSray, hSenergy, V, K, hVmeas, hVlocal,
      hVcoherent, Q, hQmem, hQvalue, hQgradient, hfinite, hVbounds,
      hKmem, hKenergy⟩ :=
    PParabolic.Supersolutions.Internal.Continuation.exists_bounded_homogeneous_ray
      hn p hp D T a ha g hg
  let C := PParabolic.GeneralReference.continuation D b
  let A : Set (PParabolic.Space n × ℝ) := {z | T < z.2}
  let W : PParabolic.Space n × ℝ → ℝ := fun z =>
    if T < z.2 then V z else v z
  have hA : MeasurableSet A := measurableSet_lt measurable_const measurable_snd
  have hCA : (volume.restrict C).restrict A =
      volume.restrict (D.carrier ×ˢ Set.Ioi T) := by
    rw [Measure.restrict_restrict hA]
    congr 1
    ext ⟨x, t⟩
    simp only [A, C, PParabolic.GeneralReference.continuation,
      Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioi]
    constructor
    · rintro ⟨hTt, hx, hbt⟩
      exact ⟨hx, hTt⟩
    · rintro ⟨hx, hTt⟩
      exact ⟨hTt, hx, hbT.trans hTt⟩
  have hVrestricted : AEStronglyMeasurable V
      ((volume.restrict C).restrict A) := by
    rw [hCA]
    exact hVmeas
  have hpiece : A.piecewise V v = W := by
    funext z
    by_cases hzt : T < z.2 <;> simp [A, W, hzt]
  have hWmeas : AEStronglyMeasurable W (volume.restrict C) := by
    rw [← hpiece]
    exact
      (AEStronglyMeasurable.piecewise hA.nullMeasurableSet hVrestricted
        (hzero.1.mono_measure Measure.restrict_le_self))
  have hWzero := PParabolic.GeneralReference.HasZeroReferenceValues.paste_at_time
    p D hbT v V hzero Q hQmem hQvalue hWmeas
  exact ⟨S, V, K, Q, hST, hScont, hSray, hVmeas, hVlocal, hVcoherent,
    hQmem, hQvalue, hQgradient, hfinite, hVbounds, hKmem, hKenergy, hWzero⟩

/-- Recover the zero-reference profile attached to the canonical obstacle representative, matching the continuous representative used by the jump datum. (arXiv:2610.26466v1, `lem:capacity-time-slice`) -/
theorem canonical_glue_obstacle_zero_reference {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b T a : ℝ)
    (hbT : b < T) (ha : 0 ≤ a)
    (ψ : PParabolic.GeneralReference.ObstacleDatum D b)
    (hψcont : Continuous ψ.function)
    (hψa : ∀ z, ψ.function z ≤ a)
    (hψT : ∀ z ∈ tsupport ψ.function, z.2 < T)
    (x₀ : PParabolic.Space n) (ρ : ℝ)
    (hF : PParabolic.HilbertVec.toVec ''
      Metric.closedBall (PParabolic.HilbertVec.ofVec x₀) ρ ⊆ D.carrier) :
    ∃ v : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn v (PParabolic.GeneralReference.continuation D b) ∧
      (∀ z hz, v z = PParabolic.GeneralReference.obstaclePotential hn p hp D b ψ
        ⟨z, hz⟩) ∧
      PParabolic.GeneralReference.HasZeroReferenceValues p D b v ∧
      PParabolic.IsWeakSupersolution p
        (PParabolic.GeneralReference.continuation D b) v ∧
      (∀ z ∈ PParabolic.GeneralReference.continuation D b,
        0 ≤ v z ∧ v z ≤ a) ∧
      PParabolic.IsSuperparabolic p
        (PParabolic.GeneralReference.continuation D b)
        (fun z => (v z : EReal)) ∧
      PParabolic.IsPParabolic p
        (PParabolic.GeneralReference.continuation D b \ tsupport ψ.function) v := by
  classical
  obtain ⟨u₀, hu₀, hsuper₀, hweak₀, hnonneg₀, hbound₀, hzero, _, hP₀⟩ :=
    PParabolic.Internal.TierC.balayage_properties hn p hp D b ψ
  obtain ⟨u, hu, hcont⟩ :=
    PParabolic.Internal.TierC.balayage_continuousOn hn p hp D b ψ hψcont
  have hselected : (fun z : PParabolic.GeneralReference.continuation D b => u z.val) =
      PParabolic.GeneralReference.obstaclePotential hn p hp D b ψ :=
    (PParabolic.GeneralReference.obstaclePotential_characterization hn p hp D b ψ
      (fun z => u z.val)).mp hu
  obtain ⟨v, hvcont, hv, _⟩ :=
    _root_.PParabolic.Internal.TierC.CapacityTimeSlice.jump_datum hn p hp D b T a hbT ha ψ
      hψcont hψa hψT x₀ ρ hF
  have hvu (z : PParabolic.Space n × ℝ) (hz : z ∈
      PParabolic.GeneralReference.continuation D b) : v z = u z := by
    rw [hv z hz]
    exact (congrFun hselected ⟨z, hz⟩).symm
  have huEq (z : PParabolic.GeneralReference.continuation D b) :
      u z.val = u₀ z.val := by
    apply EReal.coe_injective
    exact (hu z).trans (hu₀ z).symm
  have hvu₀ (z : PParabolic.Space n × ℝ) (hz : z ∈
      PParabolic.GeneralReference.continuation D b) : v z = u₀ z :=
    (hvu z hz).trans (huEq ⟨z, hz⟩)
  let C := PParabolic.GeneralReference.continuation D b
  let μ := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  have hvEq : v =ᵐ[volume.restrict C] u₀ := by
    filter_upwards [ae_restrict_mem (by
      change MeasurableSet (D.carrier ×ˢ Set.Ioi b)
      exact D.geometry.1.measurableSet.prod measurableSet_Ioi)] with z hz
    exact hvu₀ z hz
  rcases hzero with ⟨hzeroMeas, ⟨Q, hQmem, hQvalue⟩, hzeroLimit⟩
  have hvMeas : AEStronglyMeasurable v (volume.restrict C) :=
    hzeroMeas.congr hvEq.symm
  have hCopen : IsOpen C := by
    change IsOpen (D.carrier ×ˢ Set.Ioi b)
    exact D.geometry.1.prod isOpen_Ioi
  have hweakV := PParabolic.IsWeakSupersolution.congr_ae_open
    p C hCopen u₀ v hweak₀ hvEq.symm
  have hboundsV (z : PParabolic.Space n × ℝ) (hz : z ∈ C) :
      0 ≤ v z ∧ v z ≤ a := by
    rw [hvu₀ z hz]
    exact ⟨hnonneg₀ z hz, hbound₀ a hψa z hz⟩
  let W : Set (PParabolic.Space n × ℝ) := C \ tsupport ψ.function
  have hWopen : IsOpen W := hCopen.sdiff (isClosed_tsupport ψ.function)
  have hP₀W : PParabolic.IsPParabolic p W u₀ := by
    simpa only [W, C, PParabolic.GeneralReference.continuation] using hP₀
  have hPW : PParabolic.IsPParabolic p W v := by
    apply PParabolic.IsPParabolic.congr_on hWopen u₀ v hP₀W
    intro z hz
    exact (hvu₀ z hz.1).symm
  have hsuperV : PParabolic.IsSuperparabolic p C (fun z => (v z : EReal)) := by
    apply PParabolic.IsSuperparabolic.of_eq_on hsuper₀
    intro z hz
    exact congrArg (fun x : ℝ => (x : EReal)) (hvu₀ z hz).symm
  have hQv : ∀ᵐ t ∂volume.restrict (Set.Ioi b),
      ((Q t).val.fst : PParabolic.Space n → ℝ) =ᵐ[μ] fun x => v (x, t) := by
    filter_upwards [hQvalue, ae_restrict_mem measurableSet_Ioi] with t hQt htb
    filter_upwards [hQt, ae_restrict_mem D.geometry.1.measurableSet] with x hxQ hx
    exact hxQ.trans (hvu₀ (x, t) ⟨hx, htb⟩).symm
  let A (w : PParabolic.Space n × ℝ → ℝ) (δ : ℝ) : ℝ≥0∞ :=
    (ENNReal.ofReal δ)⁻¹ *
      ∫⁻ t in Set.Ioo b (b + δ), ∫⁻ x in D.carrier,
        ENNReal.ofReal ((w (x, t)) ^ 2)
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < T - b := by
    exact eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (sub_pos.mpr hbT))
  have hEqA : ∀ᶠ δ in 𝓝[>] (0 : ℝ), A v δ = A u₀ δ := by
    filter_upwards [hsmall] with δ hδ
    have hbδT : b + δ < T := by linarith
    have htime : ∀ᵐ t ∂volume.restrict (Set.Ioo b (b + δ)), t < T := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact ht.2.trans hbδT
    have hinner : ∀ᵐ t ∂volume.restrict (Set.Ioo b (b + δ)),
        (∫⁻ x in D.carrier, ENNReal.ofReal ((v (x, t)) ^ 2)) =
          ∫⁻ x in D.carrier, ENNReal.ofReal ((u₀ (x, t)) ^ 2) := by
      filter_upwards [htime, ae_restrict_mem measurableSet_Ioo] with t ht htin
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem D.geometry.1.measurableSet] with x hx
      rw [hvu₀ (x, t) ⟨hx, htin.1⟩]
    have houter :
        (∫⁻ t in Set.Ioo b (b + δ), ∫⁻ x in D.carrier,
          ENNReal.ofReal ((v (x, t)) ^ 2)) =
        ∫⁻ t in Set.Ioo b (b + δ), ∫⁻ x in D.carrier,
          ENNReal.ofReal ((u₀ (x, t)) ^ 2) := by
      apply lintegral_congr_ae
      exact hinner
    simp only [A]
    rw [houter]
  have hzeroLimitV := hzeroLimit.congr' (hEqA.mono fun _ h => h.symm)
  have hzeroV : PParabolic.GeneralReference.HasZeroReferenceValues p D b v := by
    refine ⟨hvMeas, ⟨Q, hQmem, hQv⟩, ?_⟩
    simpa only [A] using hzeroLimitV
  exact ⟨v, hvcont, hv, hzeroV, hweakV, hboundsV, hsuperV, hPW⟩

end PParabolic.Internal.TierC.CapacityAddedTimeSlice
