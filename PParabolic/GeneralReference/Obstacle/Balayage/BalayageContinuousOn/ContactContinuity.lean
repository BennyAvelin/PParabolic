/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.Balayage
public import PParabolic.GeneralReference.ObstacleDatum
public import PParabolic.Supersolutions.Classes
public import PParabolic.GeneralReference.Obstacle.ExistsPenaltyFamilyDegenerate.FiniteHorizonProfileLimit
import PParabolic.Obstacle.Reduction.ContinuousEnvelope
import PParabolic.GeneralReference.Obstacle.ExistsPenaltyFamilyDegenerate.IdentifyEnvelope
import PParabolic.GeneralReference.Obstacle.ExistsPenaltyFamilyDegenerate.GlobalGradientCoherence
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageContinuousOn.ContactLimit
import Mathlib.Tactic

/-! Continuous contact and limit steps for the balayage proof. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.BalayageContinuousOn

private theorem degenerate_inactive_open {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b : ℝ)
    (ψ : PParabolic.GeneralReference.ObstacleDatum D b)
    (hψcont : Continuous ψ.function) (U : PParabolic.Space n × ℝ → ℝ)
    (hUlsc : LowerSemicontinuousOn (fun z => (U z : EReal))
      (PParabolic.GeneralReference.continuation D b)) :
    IsOpen {z | z ∈ PParabolic.GeneralReference.continuation D b ∧
      ψ.function z < U z} := by
  let Ω := PParabolic.GeneralReference.continuation D b
  let inactive : Set (PParabolic.Space n × ℝ) :=
    {z | z ∈ Ω ∧ ψ.function z < U z}
  have hΩopen : IsOpen Ω := by
    change IsOpen (D.carrier ×ˢ Set.Ioi b)
    exact D.geometry.1.prod isOpen_Ioi
  have hinactiveOpen : IsOpen inactive := by
    rw [isOpen_iff_eventually]
    intro z hz
    obtain ⟨c, hψc, hcU⟩ := exists_between hz.2
    have hcU' : (c : EReal) < (U z : EReal) := EReal.coe_lt_coe_iff.mpr hcU
    have hUevent : ∀ᶠ y in 𝓝[Ω] z, (c : EReal) < (U y : EReal) :=
      hUlsc z hz.1 (c : EReal) hcU'
    have hΩevent : ∀ᶠ y in 𝓝 z, y ∈ Ω := hΩopen.mem_nhds hz.1
    have hψevent : ∀ᶠ y in 𝓝 z, ψ.function y < c :=
      hψcont.continuousAt.eventually (Iio_mem_nhds hψc)
    rw [nhdsWithin_eq_nhds.2 (hΩopen.mem_nhds hz.1)] at hUevent
    filter_upwards [hΩevent, hψevent, hUevent] with y hyΩ hyψ hyU
    refine ⟨hyΩ, lt_trans hyψ ?_⟩
    exact EReal.coe_lt_coe_iff.mp hyU
  simpa [inactive, Ω] using hinactiveOpen

/-- The one
bounded weak realization of the continuous-obstacle balayage agrees pointwise
with the canonical limit from the fixed penalty family. The identification
and its global profile package are retained for that same limit. (manuscript, `lem:penalty`) -/
theorem continuous_obstacle_degenerate_limit {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b a E C : ℝ)
    (ha : 0 ≤ a) (ψ : PParabolic.GeneralReference.ObstacleDatum D b)
    (hψcont : Continuous ψ.function)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (V : ℕ → PParabolic.Space n × ℝ → ℝ)
    (U : PParabolic.Space n × ℝ → ℝ)
    (hVae : ∀ j, V j =ᵐ[volume.restrict
      (PParabolic.GeneralReference.continuation D b)] u j)
    (hVcont : ∀ j, ContinuousOn (V j)
      (PParabolic.GeneralReference.continuation D b))
    (hVbounds : ∀ j z, z ∈ PParabolic.GeneralReference.continuation D b →
      0 ≤ V j z ∧ V j z ≤ a)
    (hbelow : ∀ j (z : PParabolic.GeneralReference.continuation D b),
      (V j z.val : EReal) ≤ PParabolic.GeneralReference.balayage p D b ψ z)
    (M : ℕ → ℝ) (B : ℝ)
    (hMdef : ∀ j, M j = ∫ z,
      ((j + 1 : ℕ) : ℝ) * max (ψ.function z - u j z) 0
        ∂volume.restrict (PParabolic.GeneralReference.continuation D b))
    (hMbound : 0 ≤ B ∧ ∀ j, M j ≤ B)
    (hmonotone :
      (∀ z, U z = sSup (range (fun j => V j z))) ∧
      LowerSemicontinuousOn (fun z => (U z : EReal))
        (PParabolic.GeneralReference.continuation D b) ∧
      PParabolic.IsSuperparabolic p
        (PParabolic.GeneralReference.continuation D b) (fun z => (U z : EReal)) ∧
      PParabolic.IsWeakSupersolution p
        (PParabolic.GeneralReference.continuation D b) U ∧
      (∀ z ∈ PParabolic.GeneralReference.continuation D b,
        0 ≤ U z ∧ U z ≤ a) ∧
      (∀ z ∈ PParabolic.GeneralReference.continuation D b,
        Tendsto (fun j => V j z) atTop (𝓝 (U z))))
    (hdata : ∀ T (_hT : b < T),
      Nonempty (PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate.FiniteHorizonProfileLimitData p D b T a E C u G U)) :
    ∃ u₀ : PParabolic.Space n × ℝ → ℝ,
      (∀ z : PParabolic.GeneralReference.continuation D b,
        (u₀ z.val : EReal) = PParabolic.GeneralReference.balayage p D b ψ z) ∧
      PParabolic.IsSuperparabolic p
        (PParabolic.GeneralReference.continuation D b) (fun z => (u₀ z : EReal)) ∧
      PParabolic.IsWeakSupersolution p
        (PParabolic.GeneralReference.continuation D b) u₀ ∧
      (∀ z : PParabolic.GeneralReference.continuation D b, 0 ≤ u₀ z.val) ∧
      (∀ c : ℝ, (∀ y : PParabolic.Space n × ℝ, ψ.function y ≤ c) →
        ∀ z : PParabolic.GeneralReference.continuation D b, u₀ z.val ≤ c) ∧
      (∀ z : PParabolic.GeneralReference.continuation D b, u₀ z.val = U z.val) ∧
      (∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1,
        ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          MemLp w p.q (volume.restrict (Ioi b)) ∧
          (∀ᵐ t ∂volume.restrict (Ioi b),
            ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
              PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => U (x, t)) ∧
          (∀ T (d : PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate.FiniteHorizonProfileLimitData p D b T a E C u G U),
            ((fun t : PParabolic.FunctionSpaces.Evolution.Time b T => w t.val) =ᵐ[
              PParabolic.FunctionSpaces.Evolution.timeMeasure b T] d.limit) ∧
            H =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T]
              d.gradient) ∧
          AEStronglyMeasurable H (volume.restrict (D.carrier ×ˢ Ioi b)) ∧
          (∀ (D' : Set (PParabolic.Space n)) (_hD' : IsOpen D') (a' T' : ℝ),
            a' < T' → IsCompact (closure (PParabolic.spaceTimeCylinder D' a' T')) →
            closure (PParabolic.spaceTimeCylinder D' a' T') ⊆
              D.carrier ×ˢ Ioi b →
            PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D' a' T' U H ∧
            MemLp (fun z => PParabolic.Equation.pFlux p (H z))
              (ENNReal.ofReal p.conjugate)
              (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D' a' T')) ∧
          (∀ φ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
            HasCompactSupport φ → tsupport φ ⊆ D.carrier ×ˢ Ioi b →
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ)
              (volume.restrict (D.carrier ×ˢ Ioi b)))) := by
  obtain ⟨u₀, huBal, huSuper, huWeak, huNonneg, huBound⟩ :=
    PParabolic.GeneralReference.exists_bounded_weakSupersolution_eq_balayage hn p (Or.inr hp2) D b ψ
  have hIdentify :=
    PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate.identify_limit hn p hp2 D b a E C ha ψ hψcont u G V U
      hVae hVcont hVbounds hbelow M B hMdef hMbound hmonotone hdata
  have hGlobal := PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate.global_gradient_profile_coherence p D b a E C u G U hdata
  have hSame : ∀ z : PParabolic.GeneralReference.continuation D b,
      u₀ z.val = U z.val := by
    intro z
    apply EReal.coe_injective
    calc
      (u₀ z.val : EReal) = PParabolic.GeneralReference.balayage p D b ψ z :=
        huBal z
      _ = (U z.val : EReal) := (hIdentify.2.2.2.2.2.1 z).symm
  exact ⟨u₀, huBal, huSuper, huWeak, huNonneg, huBound, hSame, hGlobal⟩

/-- For the same continuous-obstacle limit, the
contact-point continuity and inactive-set homogeneous continuity combine to
give one continuous representative on the whole continuation. (manuscript, `lem:penalty`) -/
theorem eq_balayage_and_continuousOn_of_inactive_isPParabolic
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b a E C : ℝ)
    (ha : 0 ≤ a) (ψ : PParabolic.GeneralReference.ObstacleDatum D b)
    (hψcont : Continuous ψ.function) (hψbound : ∀ z, ψ.function z ≤ a)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (V : ℕ → PParabolic.Space n × ℝ → ℝ)
    (U : PParabolic.Space n × ℝ → ℝ)
    (hVae : ∀ j, V j =ᵐ[volume.restrict
      (PParabolic.GeneralReference.continuation D b)] (u j))
    (hVcont : ∀ j, ContinuousOn (V j)
      (PParabolic.GeneralReference.continuation D b))
    (hVbounds : ∀ j z, z ∈ PParabolic.GeneralReference.continuation D b →
      0 ≤ V j z ∧ V j z ≤ a)
    (hbelow : ∀ j (z : PParabolic.GeneralReference.continuation D b),
      (V j z.val : EReal) ≤ PParabolic.GeneralReference.balayage p D b ψ z)
    (M : ℕ → ℝ) (B : ℝ)
    (hMdef : ∀ j, M j = ∫ z,
      ((j + 1 : ℕ) : ℝ) * max (ψ.function z - u j z) 0
        ∂volume.restrict (PParabolic.GeneralReference.continuation D b))
    (hMbound : 0 ≤ B ∧ ∀ j, M j ≤ B)
    (hmonotone :
      (∀ z, U z = sSup (range (fun j => V j z))) ∧
      LowerSemicontinuousOn (fun z => (U z : EReal))
        (PParabolic.GeneralReference.continuation D b) ∧
      PParabolic.IsSuperparabolic p
        (PParabolic.GeneralReference.continuation D b) (fun z => (U z : EReal)) ∧
      PParabolic.IsWeakSupersolution p
        (PParabolic.GeneralReference.continuation D b) U ∧
      (∀ z ∈ PParabolic.GeneralReference.continuation D b,
        0 ≤ U z ∧ U z ≤ a) ∧
      (∀ z ∈ PParabolic.GeneralReference.continuation D b,
        Tendsto (fun j => V j z) atTop (𝓝 (U z))))
    (hdata : ∀ T (_hT : b < T),
      Nonempty (PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate.FiniteHorizonProfileLimitData p D b T a E C u G U))
    (hInactive : PParabolic.IsPParabolic p
      {z | z ∈ PParabolic.GeneralReference.continuation D b ∧
        ψ.function z < U z} U) :
    (∀ z : PParabolic.GeneralReference.continuation D b,
      (U z.val : EReal) = PParabolic.GeneralReference.balayage p D b ψ z) ∧
    ContinuousOn U (PParabolic.GeneralReference.continuation D b) := by
  obtain ⟨u₀, huBal, _huSuper, _huWeak, _huNonneg, _huBound, hSame, _hProfiles⟩ :=
    continuous_obstacle_degenerate_limit hn p hp2 D b a E C ha ψ hψcont
      u G V U hVae hVcont hVbounds hbelow M B hMdef hMbound hmonotone hdata
  let Ω := PParabolic.GeneralReference.continuation D b
  have hUbal : ∀ z : Ω,
      (U z.val : EReal) = PParabolic.GeneralReference.balayage p D b ψ z := by
    intro z
    rw [← hSame z]
    exact huBal z
  have hUbound : ∀ z ∈ Ω, 0 ≤ U z ∧ U z ≤ a := hmonotone.2.2.2.2.1
  have hContactAt : ∀ z ∈ Ω, U z = ψ.function z →
      ContinuousWithinAt U Ω z := by
    intro z hz hcontact
    have hKcompact : IsCompact ({z} : Set (PParabolic.Space n × ℝ)) :=
      isCompact_singleton
    have hKΩ : ({z} : Set (PParabolic.Space n × ℝ)) ⊆ Ω := by
      intro y hy
      simpa only [Set.mem_singleton_iff.mp hy] using hz
    have hTransfer := PParabolic.Internal.TierC.BalayageContinuousOn.degenerate_contact_uniform_transfer hn p hp2 D b a ha
      ψ hψcont hψbound U hUbal hmonotone.2.2.1 hUbound {z} hKcompact hKΩ
    exact hTransfer z (by simp) hcontact
  have hOpenInactive := degenerate_inactive_open D b ψ hψcont U hmonotone.2.1
  have hUge : ∀ z ∈ Ω, ψ.function z ≤ U z := by
    intro z hz
    have hΩopen : IsOpen Ω := by
      change IsOpen (D.carrier ×ˢ Set.Ioi b)
      exact D.geometry.1.prod isOpen_Ioi
    have hRaw : ∀ y ∈ Ω,
        (ψ.function y : EReal) ≤
          PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ.function y := by
      intro y hy
      apply le_iInf
      intro v
      exact (v.property.2 y hy).2
    have hψlsc : LowerSemicontinuousOn (fun y => (ψ.function y : EReal)) Ω :=
      (continuous_coe_real_ereal.comp_continuousOn hψcont.continuousOn).lowerSemicontinuousOn
    have hEnv := PParabolic.Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope
      Ω hΩopen (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ.function)
    have hψbal : (ψ.function z : EReal) ≤
        PParabolic.GeneralReference.balayage p D b ψ ⟨z, hz⟩ := by
      rw [PParabolic.GeneralReference.balayage]
      exact hEnv.2.2 (fun y => (ψ.function y : EReal)) hψlsc hRaw z hz
    have hψU : (ψ.function z : EReal) ≤ (U z : EReal) := by
      calc
        (ψ.function z : EReal) ≤
            PParabolic.GeneralReference.balayage p D b ψ ⟨z, hz⟩ := hψbal
        _ = (U z : EReal) := (hUbal ⟨z, hz⟩).symm
    exact EReal.coe_le_coe_iff.mp hψU
  have hUcont : ContinuousOn U Ω := by
    intro z hz
    by_cases hstrict : ψ.function z < U z
    · have hzInactive : z ∈
          {y | y ∈ Ω ∧ ψ.function y < U y} := ⟨hz, hstrict⟩
      exact (hInactive.1.continuousAt (hOpenInactive.mem_nhds hzInactive)).continuousWithinAt
    · have hcontact : U z = ψ.function z :=
        le_antisymm (le_of_not_gt hstrict) (hUge z hz)
      exact hContactAt z hz hcontact
  exact ⟨hUbal, hUcont⟩

end PParabolic.Internal.TierC.BalayageContinuousOn
