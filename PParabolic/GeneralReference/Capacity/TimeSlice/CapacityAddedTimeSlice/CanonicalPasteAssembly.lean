/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Existence.Evolution.HomogeneousSemigroup
public import PParabolic.GeneralReference.ObstaclePotential
public import PParabolic.GeneralReference.HasZeroReferenceValues
public import PParabolic.Equation.Weak.OpenDomain

import PParabolic.Equation.Weak.OpenDomain.Locality
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityTimeSlice.JumpDatum
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityTimeSlice.ContractionCoherence
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.CanonicalTimePasting
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.OldBoundaryPairing
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.OldOrbit
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.OldEnergy
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.FutureComparison
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.TailBoundaryPairing
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.SignedBoundaryPasting
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.FutureRepresentative
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.PastedRepresentative

/-! Proof-specific canonical old-potential and homogeneous-future assembly for the capacity added-time-slice argument. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.CapacityAddedTimeSlice

local instance instCanonicalPasteAssemblyDecidableCarrierMem {n : ℕ} (D : GeneralReference.ReferenceDomain n) :
    DecidablePred (fun x : Space n => x ∈ D.carrier) :=
  fun x => Classical.propDecidable (x ∈ D.carrier)

private theorem c10s_assembly_weakSolution_restrict {n : ℕ} {p : Exponent}
    {U V : Set (Space n × ℝ)} (hVU : V ⊆ U)
    (u : Space n × ℝ → ℝ) (hu : IsWeakSolution p U u) :
    IsWeakSolution p V u := by
  obtain ⟨hlocal, G, hG, heq⟩ := hu
  refine ⟨⟨hlocal.1.mono_measure (Measure.restrict_mono hVU le_rfl), ?_⟩,
    G, ⟨hG.1.mono_measure (Measure.restrict_mono hVU le_rfl), ?_⟩, ?_⟩
  · intro D hD b T hbT hc hs
    exact hlocal.2 D hD b T hbT hc (hs.trans hVU)
  · intro D hD b T hbT hc hs
    exact hG.2 D hD b T hbT hc (hs.trans hVU)
  · intro φ
    let Φ : Analysis.smoothTestSubmodule U :=
      ⟨φ.val, φ.property.1, φ.property.2.1, φ.property.2.2.trans hVU⟩
    have hzeroV (z) (hz : z ∉ V) :
        Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z = 0 :=
      Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
        p u G φ.val (fun hm => hz (φ.property.2.2 hm))
    have hzeroU (z) (hz : z ∉ U) :
        Equation.LocalEnergy.Weak.weakIntegrand p u G Φ.val z = 0 :=
      Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
        p u G Φ.val (fun hm => hz (Φ.property.2.2 hm))
    have hV :
        (∫ z in V, Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
          ∫ z, Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero hzeroV
    have hU :
        (∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p u G Φ.val z) =
          ∫ z, Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      exact Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
        p u G φ.val (fun hm => hz (hVU (φ.property.2.2 hm)))
    rw [hV, ← hU]
    exact heq Φ

private theorem c10s_assembly_coherent_congr_value_ae {n : ℕ} {p : Exponent}
    {U : Set (Space n × ℝ)} {u v : Space n × ℝ → ℝ}
    {G : Space n × ℝ → HilbertVec n}
    (hG : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G)
    (huv : u =ᵐ[volume.restrict U] v) :
    Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U v G :=
  Equation.LocalEnergy.Weak.HasCoherentSpatialGradient.congr_value_ae hG huv

/-- Assembly of the exact source clauses
(arXiv:2610.26466v1, `lem:capacity-time-slice`) and

The selected old obstacle, its actual terminal class, the raised class,
and one homogeneous future ray are kept fixed through the canonical paste. -/
theorem canonical_glue {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (b T a : ℝ)
    (hbT : b < T) (ha : 0 ≤ a)
    (ψ : GeneralReference.ObstacleDatum D b)
    (hψcont : Continuous ψ.function)
    (hψa : ∀ z, ψ.function z ≤ a)
    (hψT : ∀ z ∈ tsupport ψ.function, z.2 < T)
    (x₀ : Space n) (ρ : ℝ)
    (hF : HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x₀) ρ ⊆ D.carrier) :
    let F : Set (Space n) := HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x₀) ρ
    let μ : Measure (Space n) := FunctionSpaces.spatialMeasure D.carrier
    ∃ v : Space n × ℝ → ℝ,
      ∃ f g : FunctionSpaces.ValueLp D.carrier,
        (∀ z : GeneralReference.continuation D b,
          v z.val = GeneralReference.obstaclePotential hn p hp D b ψ z) ∧
        ContinuousOn v (GeneralReference.continuation D b) ∧
        GeneralReference.HasZeroReferenceValues p D b v ∧
        IsWeakSupersolution p (GeneralReference.continuation D b) v ∧
        (∀ z ∈ GeneralReference.continuation D b, 0 ≤ v z ∧ v z ≤ a) ∧
        IsSuperparabolic p (D.carrier ×ˢ Ioi b) (fun z => (v z : EReal)) ∧
        IsPParabolic p (GeneralReference.continuation D b \ tsupport ψ.function) v ∧
        ((f : Space n → ℝ) =ᵐ[μ] (fun x => v (x,T))) ∧
        ((g : Space n → ℝ) =ᵐ[μ] (fun x =>
          if _hx : x ∈ D.carrier then
            let vT := v (x,T)
            vT + (a - vT) * F.indicator (fun _ => (1 : ℝ)) x
          else 0)) ∧
        (∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ g x ∧ g x ≤ a) ∧
        (∀ c (_hc : T < c),
          let e : Space n × ℝ → ℝ := fun z =>
            if z.1 ∈ D.carrier then v z else 0
          ContinuousOn e (closure D.carrier ×ˢ Icc T c) ∧
          (∀ x ∈ frontier D.carrier, ∀ t ∈ Icc T c, e (x,t) = 0) ∧
          (∀ x, 0 ≤ e (x,T) ∧ e (x,T) ≤ a) ∧
          ∀ ε : ℝ, 0 < ε → ∃ dε : Space n → ℝ,
            ContDiff ℝ (⊤ : ℕ∞) dε ∧ HasCompactSupport dε ∧ tsupport dε ⊆ D.carrier ∧
            (∀ x, 0 ≤ dε x ∧ dε x ≤ a + ε ∧ |dε x - e (x,T)| ≤ ε)) ∧
        (∀ g0 : FunctionSpaces.ValueLp D.carrier,
          PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T ⟨0, by norm_num⟩ g0 = g0) ∧
        (∀ g0 : FunctionSpaces.ValueLp D.carrier,
          Continuous (fun τ => PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ g0)) ∧
        (∀ (τ : Ici (0 : ℝ)) (f0 g0 : FunctionSpaces.ValueLp D.carrier),
          ‖PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ f0 - PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ g0‖ ≤
            ‖f0 - g0‖) ∧
        (∀ (s t : Ici (0 : ℝ)) (g0 : FunctionSpaces.ValueLp D.carrier),
          PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T
            ⟨s.val + t.val, Set.mem_Ici.mpr
              (add_nonneg (Set.mem_Ici.mp s.property) (Set.mem_Ici.mp t.property))⟩ g0 =
          PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D (T + s.val) t
            (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T s g0)) ∧
        ∃ (Sg : Ici T → FunctionSpaces.ValueLp D.carrier)
          (Vg : Space n × ℝ → ℝ) (Kg : Space n × ℝ → HilbertVec n)
          (Qg : ℝ → FunctionSpaces.ZeroTraceClass p D.geometry.1),
          Sg ⟨T, Set.mem_Ici.mpr le_rfl⟩ = g ∧
          Continuous Sg ∧
          (∀ t : Ici T,
            Sg t = PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T
              ⟨t.val - T, Set.mem_Ici.mpr
                (sub_nonneg.mpr (Set.mem_Ici.mp t.property))⟩ g) ∧
          AEStronglyMeasurable Vg (volume.restrict (D.carrier ×ˢ Ioi T)) ∧
          Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
            (D.carrier ×ˢ Ioi T) Vg ∧
          Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
            (D.carrier ×ˢ Ioi T) Vg Kg ∧
          MemLp Qg p.q (volume.restrict (Ioi T)) ∧
          (∀ᵐ t ∂volume.restrict (Ioi T),
            ((Qg t).val.fst : Space n → ℝ) =ᵐ[μ] fun x => Vg (x,t)) ∧
          (∀ᵐ t ∂volume.restrict (Ioi T),
            ((Qg t).val.snd : Space n → HilbertVec n) =ᵐ[μ] fun x => Kg (x,t)) ∧
          (∀ c (hc : T < c),
            Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier T c Vg Kg ∧
            (∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure T c,
              (fun x => Vg (x,t.val)) =ᵐ[μ]
                (PParabolic.Equation.Evolution.homogeneousPath hn p hp D T g c hc).interior t) ∧
            ∀ φ : Analysis.smoothTestSubmodule (D.carrier ×ˢ Ioo T c),
              Integrable (Equation.LocalEnergy.Weak.weakIntegrand p Vg Kg φ.val)
                (volume.restrict (D.carrier ×ˢ Ioo T c)) ∧
              (∫ z in D.carrier ×ˢ Ioo T c,
                Equation.LocalEnergy.Weak.weakIntegrand p Vg Kg φ.val z) = 0) ∧
          (∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioi T), 0 ≤ Vg z ∧ Vg z ≤ a) ∧
          MemLp Kg p.q (volume.restrict (D.carrier ×ˢ Ioi T)) ∧
          (∫⁻ z, ‖Kg z‖ₑ ^ p.val ∂volume.restrict (D.carrier ×ˢ Ioi T)) ≤
            ENNReal.ofReal (‖g‖ ^ 2 / 2) ∧
          GeneralReference.HasZeroReferenceValues p D b
            (fun z => if T < z.2 then Vg z else v z) ∧
          ∃ q : Space n × ℝ → ℝ,
            IsPParabolic p (D.carrier ×ˢ Ioi T) q ∧
            q =ᵐ[volume.restrict (D.carrier ×ˢ Ioi T)] Vg ∧
            (∀ z ∈ D.carrier ×ˢ Ioi T, 0 ≤ q z ∧ q z ≤ a) ∧
            (∀ t (ht : T < t),
              (fun x => q (x,t)) =ᵐ[μ]
                PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T ⟨t - T, sub_nonneg.mpr ht.le⟩ g) ∧
            ∃ G0 : Space n × ℝ → HilbertVec n,
              Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
                (GeneralReference.continuation D b) v G0 ∧
              (∀ c (_hc : b < c),
                Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b c v G0 ∧
                (∀ φ : Analysis.smoothTestSubmodule (D.carrier ×ˢ Ioo b c),
                  Integrable (Equation.LocalEnergy.Weak.weakIntegrand p v G0 φ.val)
                    (volume.restrict (D.carrier ×ˢ Ioo b c)) ∧
                  ((∀ z, 0 ≤ φ.val z) →
                    0 ≤ ∫ z in D.carrier ×ˢ Ioo b c,
                      Equation.LocalEnergy.Weak.weakIntegrand p v G0 φ.val z))) ∧
              ∃ Ureal : Space n × ℝ → ℝ,
                (Ureal = fun z => if T < z.2 then q z else v z) ∧
                let U : Space n × ℝ → EReal := fun z => (Ureal z : EReal)
                IsSuperparabolic p (D.carrier ×ˢ Ioi b) U ∧
                Ureal =ᵐ[volume.restrict (D.carrier ×ˢ Ioi b)]
                  (fun z => if T < z.2 then Vg z else v z) ∧
                GeneralReference.HasZeroReferenceValues p D b Ureal ∧
                (∀ z ∈ D.carrier ×ˢ Ioi b,
                  0 ≤ v z ∧ v z ≤ Ureal z ∧ Ureal z ≤ a) ∧
                (∀ c (_hc : T < c) (z : D.carrier ×ˢ Ioo b c),
                  (Ureal z.val : EReal) = essLiminf (D.carrier ×ˢ Ioo b c)
                    (fun y => if T < y.2 then Vg y else v y) z) ∧
                ∀ c (_hc : T < c),
                  let Bc : Set (Space n × ℝ) := D.carrier ×ˢ Ioo b c
                  let W : Space n × ℝ → ℝ := fun z => if T < z.2 then Vg z else v z
                  let HW : Space n × ℝ → HilbertVec n :=
                    fun z => if T < z.2 then Kg z else G0 z
                  Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b c W HW ∧
                  Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Bc W HW ∧
                  IsWeakSupersolution p Bc W ∧
                  (∀ φ : Analysis.smoothTestSubmodule Bc,
                    Integrable (Equation.LocalEnergy.Weak.weakIntegrand p W HW φ.val)
                      (volume.restrict Bc) ∧
                    (∫ z in Bc,
                      Equation.LocalEnergy.Weak.weakIntegrand p W HW φ.val z) =
                      (∫ z in Bc,
                        Equation.LocalEnergy.Weak.weakIntegrand p v G0 φ.val z) +
                      ∫ x, (g x - f x) * φ.val (x,T) ∂μ) ∧
                  Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b c Ureal HW ∧
                  Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Bc Ureal HW ∧
                  IsWeakSupersolution p Bc Ureal ∧
                  ∀ φ : Analysis.smoothTestSubmodule Bc,
                    Integrable (Equation.LocalEnergy.Weak.weakIntegrand p Ureal HW φ.val)
                      (volume.restrict Bc) ∧
                    (∫ z in Bc,
                      Equation.LocalEnergy.Weak.weakIntegrand p Ureal HW φ.val z) =
                      (∫ z in Bc,
                        Equation.LocalEnergy.Weak.weakIntegrand p v G0 φ.val z) +
                      ∫ x, (g x - f x) * φ.val (x,T) ∂μ := by
  classical
  let F : Set (Space n) := HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x₀) ρ
  let μ : Measure (Space n) := FunctionSpaces.spatialMeasure D.carrier
  obtain ⟨vJump, hJumpCont, hJumpMatch, hJumpBounds, hJumpData⟩ :=
    PParabolic.Internal.TierC.CapacityTimeSlice.jump_datum hn p hp D b T a hbT ha ψ hψcont hψa hψT x₀ ρ hF
  rcases hJumpData with ⟨hmemT, hTbounds, hRaiseData⟩
  rcases hRaiseData with
    ⟨hmemRaise, g, hgEq, hgFormulaJump, hgBounds, hgOffF, hStrip⟩
  obtain ⟨v, hvcont, hmatch, hzero, hweakOld, hvbounds, hsuperOld, hOff⟩ :=
    canonical_glue_obstacle_zero_reference hn p hp D b T a hbT ha ψ
      hψcont hψa hψT x₀ ρ hF
  have hsame (z : GeneralReference.continuation D b) : vJump z.val = v z.val := by
    exact (hJumpMatch z.val z.property).trans (hmatch z.val z.property).symm
  have hmatchSub (z : GeneralReference.continuation D b) :
      v z.val = GeneralReference.obstaclePotential hn p hp D b ψ z :=
    hmatch z.val z.property
  let vTJump : Space n → ℝ := fun x =>
    if _hx : x ∈ D.carrier then vJump (x,T) else 0
  let raisedJump : Space n → ℝ := fun x =>
    if _hx : x ∈ D.carrier then
      let vT := vJump (x,T)
      vT + (a - vT) * F.indicator (fun _ => (1 : ℝ)) x
    else 0
  let raisedOld : Space n → ℝ := fun x =>
    if _hx : x ∈ D.carrier then
      let vT := v (x,T)
      vT + (a - vT) * F.indicator (fun _ => (1 : ℝ)) x
    else 0
  let f : FunctionSpaces.ValueLp D.carrier := hmemT.toLp vTJump
  have hvTae : vTJump =ᵐ[μ] fun x => v (x,T) := by
    filter_upwards [ae_restrict_mem D.geometry.1.measurableSet] with x hx
    simp only [vTJump, dif_pos hx]
    exact hsame ⟨(x,T), hx, hbT⟩
  have hf : (f : Space n → ℝ) =ᵐ[μ] fun x => v (x,T) := by
    exact hmemT.coeFn_toLp.trans hvTae
  have hgJump : (g : Space n → ℝ) =ᵐ[μ] raisedJump := by
    rw [hgEq]
    exact hmemRaise.coeFn_toLp
  have hraisedEq : raisedJump =ᵐ[μ] raisedOld := by
    filter_upwards [ae_restrict_mem D.geometry.1.measurableSet] with x hx
    have hslice := hsame ⟨(x,T), hx, hbT⟩
    simp only [raisedJump, raisedOld, dif_pos hx]
    rw [hslice]
  have hgFormula : (g : Space n → ℝ) =ᵐ[μ] raisedOld := hgJump.trans hraisedEq
  have hfBounds : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ a := by
    filter_upwards [hf, hTbounds, ae_restrict_mem D.geometry.1.measurableSet]
      with x hfx hbx hx
    rw [hfx]
    have hslice := hsame ⟨(x,T), hx, hbT⟩
    have hbx' : 0 ≤ vJump (x,T) ∧ vJump (x,T) ≤ a := by
      simpa [vTJump, hx] using hbx
    rw [← hslice]
    exact hbx'
  have hfg : ∀ᵐ x ∂μ, f x ≤ g x := by
    filter_upwards [hf, hgFormula, ae_restrict_mem D.geometry.1.measurableSet]
      with x hfx hgx hxD
    have hb := hvbounds (x,T) ⟨hxD, hbT⟩
    rw [hfx, hgx]
    by_cases hxF : x ∈ F
    · simp [raisedOld, hxD, hxF]
      exact hb.2
    · simp [raisedOld, hxD, hxF]
  have hfgBounds : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ g x ∧ g x ≤ a := by
    filter_upwards [hfBounds, hfg, hgBounds] with x hfb hfgx hgb
    exact ⟨hfb.1, hfgx, hgb.2⟩

  have hboundary : ∀ c (hc : T < c),
      let e : Space n × ℝ → ℝ := fun z =>
        if z.1 ∈ D.carrier then v z else 0
      ContinuousOn e (closure D.carrier ×ˢ Icc T c) ∧
      (∀ x ∈ frontier D.carrier, ∀ t ∈ Icc T c, e (x,t) = 0) ∧
      (∀ x, 0 ≤ e (x,T) ∧ e (x,T) ≤ a) ∧
      ∀ ε : ℝ, 0 < ε → ∃ dε : Space n → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) dε ∧ HasCompactSupport dε ∧ tsupport dε ⊆ D.carrier ∧
        (∀ x, 0 ≤ dε x ∧ dε x ≤ a + ε ∧ |dε x - e (x,T)| ≤ ε) := by
    intro c hc
    exact canonical_glue_old_boundary hn p hp D hbT hc ha ψ v
      hmatchSub hvcont hvbounds
  have hcoherence := PParabolic.Internal.TierC.CapacityTimeSlice.contraction_coherence hn p hp D T

  have hfutureSubset (c : ℝ) (hc : T < c) :
      D.carrier ×ˢ Ioo T c ⊆ GeneralReference.continuation D b \ tsupport ψ.function := by
    rintro ⟨x,t⟩ ⟨hx,hTt,ht⟩
    refine ⟨⟨hx, hbT.trans hTt⟩, ?_⟩
    intro hsupport
    have hsupportTime := hψT (x,t) hsupport
    linarith
  have hweakFuture (c : ℝ) (hc : T < c) :
      IsWeakSolution p (D.carrier ×ˢ Ioo T c) v :=
    c10s_assembly_weakSolution_restrict (hfutureSubset c hc) v hOff.2
  have hold (c : ℝ) (hc : T < c) :
      ∀ t : FunctionSpaces.Evolution.ClosedTime T c,
        (fun x => v (x,t.val)) =ᵐ[μ]
          PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T
            ⟨t.val - T, sub_nonneg.mpr t.property.1⟩ f :=
    canonical_glue_old_orbit hn p hp D hbT hc ha ψ v hmatchSub hvcont
      hvbounds (hweakFuture c hc) f hf

  obtain ⟨Sg, Vg, Kg, Qg, hSgT, hSgcont, hSgray, hVgmeas, hVgloc,
      hVgcoh, hQgmem, hQgval, hQggrad, hVgfinite, hVgbounds, hKgmem,
      hKgenergy, hWzero⟩ :=
    canonical_glue_global_tail hn p hp D hbT ha g hgBounds v hzero
  obtain ⟨Sf, Vf, Kf, Qf, _hSfT, _hSfcont, _hSfray, hVfmeas, _hVfloc,
      _hVfcoh, _hQfmem, _hQfval, hQfgrad, hVffinite, hVfbounds, _hKfmem,
      _hKfenergy, _hWfzero⟩ :=
    canonical_glue_global_tail hn p hp D hbT ha f hfBounds v hzero
  have hAcSubset (c : ℝ) (hc : T < c) :
      D.carrier ×ˢ Ioo T c ⊆ D.carrier ×ˢ Ioi T := by
    rintro ⟨x,t⟩ ⟨hx,hTt,ht⟩
    exact ⟨hx,hTt⟩
  have hcomp (c : ℝ) (hc : T < c) := by
    let Ac : Set (Space n × ℝ) := D.carrier ×ˢ Ioo T c
    have hAcOpen : IsOpen Ac := D.geometry.1.prod isOpen_Ioo
    have hvAcMeas : AEStronglyMeasurable v (volume.restrict Ac) := by
      apply (hvcont.mono (by
        rintro ⟨x,t⟩ ⟨hx,hTt,ht⟩
        exact ⟨hx, hbT.trans hTt⟩)).aestronglyMeasurable hAcOpen.measurableSet
    have hVfAc : AEStronglyMeasurable Vf (volume.restrict Ac) :=
      hVfmeas.mono_measure (Measure.restrict_mono (hAcSubset c hc) le_rfl)
    have hVgAc : AEStronglyMeasurable Vg (volume.restrict Ac) :=
      hVgmeas.mono_measure (Measure.restrict_mono (hAcSubset c hc) le_rfl)
    exact canonical_glue_future_comparison hn p hp D hc v Vf Vg f g hfg
      hvAcMeas hVfAc hVgAc (hold c hc)
      (hVffinite c hc).2.1 (hVgfinite c hc).2.1

  have htailF (c : ℝ) (hc : T < c) := by
    have hAcVfbounds : ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioo T c),
        0 ≤ Vf z ∧ Vf z ≤ a :=
      ae_mono (Measure.restrict_mono (hAcSubset c hc) le_rfl) hVfbounds
    exact canonical_glue_tail_boundary hn p hp D hbT hc f
      (hfBounds.mono fun _ hx => hx.1)
      Vf Kf Qf hQfgrad (hVffinite c hc).1 (hVffinite c hc).2.1
      (fun φ => ((hVffinite c hc).2.2 φ).2) hAcVfbounds
  have htailG (c : ℝ) (hc : T < c) := by
    have hAcVgbounds : ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioo T c),
        0 ≤ Vg z ∧ Vg z ≤ a :=
      ae_mono (Measure.restrict_mono (hAcSubset c hc) le_rfl) hVgbounds
    exact canonical_glue_tail_boundary hn p hp D hbT hc g
      (hgBounds.mono fun _ hx => hx.1)
      Vg Kg Qg hQggrad (hVgfinite c hc).1 (hVgfinite c hc).2.1
      (fun φ => ((hVgfinite c hc).2.2 φ).2) hAcVgbounds

  obtain ⟨G0, hG0coh, hG0finite⟩ :=
    canonical_glue_old_energy p D b v hweakOld hzero
  have hOldTest (c : ℝ) (hc : b < c) :
      ∀ φ : Analysis.smoothTestSubmodule (D.carrier ×ˢ Ioo b c),
        Integrable (Equation.LocalEnergy.Weak.weakIntegrand p v G0 φ.val)
          (volume.restrict (D.carrier ×ˢ Ioo b c)) ∧
        ((∀ z, 0 ≤ φ.val z) →
          0 ≤ ∫ z in D.carrier ×ˢ Ioo b c,
            Equation.LocalEnergy.Weak.weakIntegrand p v G0 φ.val z) := by
    intro φ
    exact ⟨(hG0finite c hc).2.1 φ,
      fun hφ => (hG0finite c hc).2.2 φ hφ⟩
  have hpaste (c : ℝ) (hc : T < c) := by
    exact canonical_glue_signed_paste p D hbT hc v Vf Vg G0 Kf Kg f g hfg
      (hG0finite c (hbT.trans hc)).1 (hVffinite c hc).1 (hcomp c hc).1
      (hOldTest c (hbT.trans hc)) (htailF c hc) (htailG c hc)
  have hfiniteForQ : ∀ c (hc : T < c),
      (∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure T c,
        (fun x => Vg (x,t.val)) =ᵐ[μ]
          (PParabolic.Equation.Evolution.homogeneousPath hn p hp D T g c hc).interior t) ∧
      ∀ φ : Analysis.smoothTestSubmodule (D.carrier ×ˢ Ioo T c),
        (∫ z in D.carrier ×ˢ Ioo T c,
          Equation.LocalEnergy.Weak.weakIntegrand p Vg Kg φ.val z) = 0 := by
    intro c hc
    refine ⟨(hVgfinite c hc).2.1, ?_⟩
    intro φ
    exact ((hVgfinite c hc).2.2 φ).2
  have hqdata := canonical_glue_future_representative hn p hp D T a ha
    g Vg Kg hVgloc hVgcoh hVgbounds hfiniteForQ
  obtain ⟨q, hq, hqV, hqBounds, hqSections⟩ := hqdata
  have horder : ∀ c : ℝ, T < c →
      ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioo T c), v z ≤ Vg z := by
    intro c hc
    exact (hcomp c hc).2
  have hw : ∀ c : ℝ, T < c →
      IsWeakSupersolution p (D.carrier ×ˢ Ioo b c)
        (fun z => if T < z.2 then Vg z else v z) := by
    intro c hc
    exact (hpaste c hc).2.2.1
  have hrep := canonical_glue_representative hn p D hbT
    v Vg q hvcont hvbounds hq hqV hVgbounds horder hw hWzero
  let Ureal : Space n × ℝ → ℝ := fun z => if T < z.2 then q z else v z
  refine ⟨v, f, g, hmatchSub, hvcont, hzero, hweakOld, hvbounds, hsuperOld,
    hOff, hf, hgFormula, hfgBounds, hboundary, hcoherence.1, hcoherence.2.1,
    hcoherence.2.2.1, hcoherence.2.2.2, ?_⟩
  refine ⟨Sg, Vg, Kg, Qg, hSgT, hSgcont, hSgray, hVgmeas, hVgloc, hVgcoh,
    hQgmem, hQgval, hQggrad, hVgfinite, hVgbounds, hKgmem, hKgenergy,
    hWzero, ?_⟩
  refine ⟨q, hq, hqV, hqBounds, hqSections, ?_⟩
  refine ⟨G0, hG0coh, ?_, ?_⟩
  · intro c hc
    refine ⟨(hG0finite c hc).1, ?_⟩
    intro φ
    exact ⟨(hG0finite c hc).2.1 φ, (hG0finite c hc).2.2 φ⟩
  refine ⟨Ureal, rfl, ?_⟩
  refine ⟨hrep.1, hrep.2.1, hrep.2.2.1, hrep.2.2.2.1, ?_, ?_⟩
  · intro c hc z
    exact hrep.2.2.2.2 c hc z
  · intro c hc
    let Bc : Set (Space n × ℝ) := D.carrier ×ˢ Ioo b c
    let W : Space n × ℝ → ℝ := fun z => if T < z.2 then Vg z else v z
    let HW : Space n × ℝ → HilbertVec n := fun z => if T < z.2 then Kg z else G0 z
    have hBcOpen : IsOpen Bc := D.geometry.1.prod isOpen_Ioo
    have hBcΩ : Bc ⊆ D.carrier ×ˢ Ioi b := by
      rintro ⟨x,t⟩ ⟨hx,hbt,htc⟩
      exact ⟨hx,hbt⟩
    have hAEc : Ureal =ᵐ[volume.restrict Bc] W := by
      exact ae_mono (Measure.restrict_mono hBcΩ le_rfl) hrep.2.1
    have hWweak := (hpaste c hc).2.2.1
    have hUweak := IsWeakSupersolution.congr_ae_open p Bc hBcOpen W Ureal
      hWweak hAEc.symm
    have hμ : Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b c =
        (volume : Measure (Space n × ℝ)).restrict Bc := by
      change (volume.restrict D.carrier).prod (volume.restrict (Ioo b c)) = _
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hAEcCylinder : W =ᵐ[
        Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b c] Ureal := by
      rw [hμ]
      exact hAEc.symm
    have hEnergyU := Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae
      (h := (hpaste c hc).1) hAEcCylinder EventuallyEq.rfl
    have hCoherentU := c10s_assembly_coherent_congr_value_ae
      (hG := (hpaste c hc).2.1) hAEc.symm
    have hresW (φ : Analysis.smoothTestSubmodule Bc) :=
      (hpaste c hc).2.2.2 φ
    have hIntegrandAE (φ : Analysis.smoothTestSubmodule Bc) :
        Equation.LocalEnergy.Weak.weakIntegrand p W HW φ.val =ᵐ[
          volume.restrict Bc]
        Equation.LocalEnergy.Weak.weakIntegrand p Ureal HW φ.val := by
      filter_upwards [hAEc.symm] with z hz
      simp [Equation.LocalEnergy.Weak.weakIntegrand, hz]
    refine ⟨(hpaste c hc).1, (hpaste c hc).2.1, hWweak, ?_,
      hEnergyU, hCoherentU, hUweak, ?_⟩
    · intro φ
      exact hresW φ
    · intro φ
      refine ⟨(hresW φ).1.congr (hIntegrandAE φ), ?_⟩
      calc
        (∫ z in Bc,
            Equation.LocalEnergy.Weak.weakIntegrand p Ureal HW φ.val z) =
            ∫ z in Bc,
              Equation.LocalEnergy.Weak.weakIntegrand p W HW φ.val z :=
          integral_congr_ae (hIntegrandAE φ).symm
        _ = (∫ z in Bc,
              Equation.LocalEnergy.Weak.weakIntegrand p v G0 φ.val z) +
              ∫ x, (g x - f x) * φ.val (x,T) ∂μ := (hresW φ).2

end PParabolic.Internal.TierC.CapacityAddedTimeSlice
