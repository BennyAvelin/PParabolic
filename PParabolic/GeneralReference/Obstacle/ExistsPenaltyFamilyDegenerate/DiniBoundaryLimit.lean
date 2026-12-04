/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.Balayage
public import PParabolic.GeneralReference.ObstacleDatum
public import PParabolic.Supersolutions.Classes
public import PParabolic.GeneralReference.Obstacle.ExistsPenaltyFamilyDegenerate.FiniteHorizonProfileLimit
import PParabolic.GeneralReference.Obstacle.ExistsPenaltyFamilyDegenerate.IdentifyEnvelope
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageContinuousOn.ContactContinuity
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageLateralLimit.Proof
import Mathlib.Tactic
import Mathlib.Topology.UniformSpace.Dini

/-! Dini boundary continuity and compact-uniform convergence for the selected
clipped penalty family. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate

local instance instDiniBoundaryLimitDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

private theorem dini_rep_zero_initial_strip {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b b₀ : ℝ)
    (u V : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hVcont : ∀ j, ContinuousOn (V j) (D.carrier ×ˢ Ioi b))
    (hVae : ∀ j, V j =ᵐ[volume.restrict (D.carrier ×ˢ Ioi b)] (u j))
    (hstrip : ∀ j,
      ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioo b b₀), u j z = 0) :
    ∀ j z, z ∈ D.carrier ×ˢ Ioo b b₀ → V j z = 0 := by
  intro j z hz
  let C : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioo b b₀
  have hCopen : IsOpen C := D.geometry.1.prod isOpen_Ioo
  have hCsubset : C ⊆ D.carrier ×ˢ Ioi b := by
    intro y hy
    exact ⟨hy.1, hy.2.1⟩
  have hVaeC : V j =ᵐ[volume.restrict C] u j :=
    ae_restrict_of_ae_restrict_of_subset hCsubset (hVae j)
  have hVzero : V j =ᵐ[volume.restrict C] fun _ => 0 := by
    filter_upwards [hVaeC, hstrip j] with y hy hu
    rw [hy, hu]
  have hzero := Measure.eqOn_open_of_ae_eq hVzero hCopen
    ((hVcont j).mono hCsubset) continuousOn_const
  exact hzero hz

/-- For the same fixed penalty representatives and their identified limit, the
zero extension of the literal balayage is continuous through the lateral and
initial boundary, and Dini's theorem gives uniform convergence on every
compact subset of the continuation. (manuscript, `lem:penalty`) -/
theorem dini_and_boundary_limit {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpW : PParabolic.IsWienerExponent n p)
    (hp2 : 2 < p.val)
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
    (hVorder : ∀ j z, z ∈ PParabolic.GeneralReference.continuation D b →
      V j z ≤ V (j + 1) z)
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
      Nonempty (FiniteHorizonProfileLimitData p D b T a E C u G U))
    (hInactive : PParabolic.IsPParabolic p
      {z | z ∈ PParabolic.GeneralReference.continuation D b ∧
        ψ.function z < U z} U)
    (W : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hWvalue : ∀ j z, W j z = if z ∈ D.carrier ×ˢ Ioi b then V j z else 0)
    (hWcont : ∀ j, ContinuousOn (W j) (closure D.carrier ×ˢ Ici b))
    (b₀ : ℝ) (hb₀ : b < b₀)
    (hstrip : ∀ j,
      ∀ᵐ z ∂volume.restrict (D.carrier ×ˢ Ioo b b₀), u j z = 0) :
    ContinuousOn (fun z =>
        if z ∈ D.carrier ×ˢ Ioi b then U z else 0)
      (closure D.carrier ×ˢ Ici b) ∧
    ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K →
      K ⊆ D.carrier ×ˢ Ioi b →
        TendstoUniformlyOn W
          (fun z => if z ∈ D.carrier ×ˢ Ioi b then U z else 0) atTop K := by
  classical
  let Ω : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioi b
  let Kbar : Set (PParabolic.Space n × ℝ) := closure D.carrier ×ˢ Ici b
  let Ubar : PParabolic.Space n × ℝ → ℝ := fun z => if z ∈ Ω then U z else 0
  have hΩopen : IsOpen Ω := D.geometry.1.prod isOpen_Ioi
  have hΩeq : Ω = PParabolic.GeneralReference.continuation D b := rfl
  have hidentify := identify_limit hn p hp2 D b a E C ha ψ hψcont
    u G V U hVae hVcont hVbounds hbelow M B hMdef hMbound hmonotone hdata
  obtain ⟨_, _, _, _, _, hUbal, _, _⟩ := hidentify
  obtain ⟨_, hUcont⟩ :=
    PParabolic.Internal.TierC.BalayageContinuousOn.eq_balayage_and_continuousOn_of_inactive_isPParabolic hn p hp2 D b a E C ha
      ψ hψcont hψbound u G V U hVae hVcont hVbounds hbelow M B hMdef hMbound
      hmonotone hdata hInactive
  obtain ⟨uBal, hBalEq, hBalLateral⟩ :=
    balayage_lateral_limit hn p hpW D b ψ
  have hUbalReal (z : PParabolic.GeneralReference.continuation D b) :
      U z.val = uBal z.val := by
    apply EReal.coe_injective
    exact (hUbal z).trans (hBalEq z).symm
  have hUlateral : ∀ x ∈ frontier D.carrier, ∀ t : ℝ, b < t →
      Tendsto U (𝓝[Ω] (x, t)) (𝓝 0) := by
    intro x hx t hbt
    have heq : (fun y => U y) =ᶠ[𝓝[Ω] (x, t)] (fun y => uBal y) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy' : y ∈ PParabolic.GeneralReference.continuation D b := by
        rw [← hΩeq]
        exact hy
      exact hUbalReal ⟨y, hy'⟩
    exact Filter.Tendsto.congr' heq.symm (hBalLateral x hx t hbt)
  have hVzero := dini_rep_zero_initial_strip D b b₀ u V hVcont hVae hstrip
  have hUzero : ∀ z, z ∈ Ω → z.2 < b₀ → U z = 0 := by
    intro z hzΩ hztop
    have hzstrip : z ∈ D.carrier ×ˢ Ioo b b₀ := by
      exact ⟨hzΩ.1, hzΩ.2, hztop⟩
    have hVall : ∀ j, V j z = 0 := fun j => hVzero j z hzstrip
    have hrange : Set.range (fun j : ℕ => V j z) = {0} := by
      ext r
      constructor
      · rintro ⟨j, rfl⟩
        exact hVall j
      · intro hr
        subst r
        exact ⟨0, hVall 0⟩
    rw [hmonotone.1 z, hrange]
    simp
  have hUbarcont : ContinuousOn Ubar Kbar := by
    change ∀ z ∈ Kbar, ContinuousWithinAt Ubar Kbar z
    intro z hzK
    by_cases hzΩ : z ∈ Ω
    · have hUAt : ContinuousAt U z :=
        (hUcont.continuousAt (hΩopen.mem_nhds hzΩ))
      have hEq : Ubar =ᶠ[𝓝[Kbar] z] U := by
        filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
          (hΩopen.mem_nhds hzΩ)] with y hy
        have hyΩ : y ∈ Ω := by
          change y.1 ∈ D.carrier ∧ b < y.2 at hy
          exact hy
        simp [Ubar, hyΩ]
      have hUbarz : Ubar z = U z := by simp [Ubar, hzΩ]
      exact hUAt.continuousWithinAt.congr_of_eventuallyEq hEq hUbarz
    · by_cases hzb : z.2 = b
      · have hzTime : z.2 < b₀ := by rw [hzb]; exact hb₀
        have htimeOpen : IsOpen {y : PParabolic.Space n × ℝ | y.2 < b₀} :=
          isOpen_Iio.preimage continuous_snd
        have hEq : Ubar =ᶠ[𝓝[Kbar] z] fun _ => (0 : ℝ) := by
          filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
            (htimeOpen.mem_nhds hzTime)] with y hytime
          by_cases hyΩ : y ∈ Ω
          · have hystrip : y ∈ D.carrier ×ˢ Ioo b b₀ :=
              ⟨hyΩ.1, hyΩ.2, hytime⟩
            have hUy : U y = 0 := hUzero y hyΩ hytime
            simp only [Ubar, if_pos hyΩ, hUy]
          · simp [Ubar, hyΩ]
        have hUbarz : Ubar z = 0 := by simp [Ubar, hzΩ]
        exact continuousWithinAt_const.congr_of_eventuallyEq hEq hUbarz
      · have hbt : b < z.2 := lt_of_le_of_ne hzK.2 (Ne.symm hzb)
        have hxnot : z.1 ∉ D.carrier := by
          intro hx
          exact hzΩ (by simpa [Ω] using (show z ∈ D.carrier ×ˢ Ioi b from ⟨hx, hbt⟩))
        have hfrontier : z.1 ∈ frontier D.carrier := by
          rw [D.geometry.1.frontier_eq]
          exact ⟨hzK.1, hxnot⟩
        have hUlim := hUlateral z.1 hfrontier z.2 hbt
        have hUbarz : Ubar z = 0 := by simp [Ubar, hzΩ]
        apply Metric.continuousWithinAt_iff.mpr
        intro ε hε
        have hnearε : {y | dist (U y) 0 < ε} ∈ 𝓝[Ω] z := by
          exact Metric.tendsto_nhds.mp hUlim ε hε
        obtain ⟨δ', hδ', hδ'ball⟩ := Metric.mem_nhdsWithin_iff.mp hnearε
        refine ⟨δ', hδ', ?_⟩
        intro y hyK hydist
        by_cases hyΩ : y ∈ Ω
        · have hyΩ' : y ∈ D.carrier ×ˢ Ioi b := by simpa [Ω] using hyΩ
          have hUy := hδ'ball ⟨Metric.mem_ball.mpr hydist, hyΩ'⟩
          simpa [Ubar, hyΩ, hUbarz] using hUy
        · simpa [Ubar, hyΩ, hUbarz] using hε
  have hDini : ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K →
      K ⊆ Ω → TendstoUniformlyOn W Ubar atTop K := by
    intro K hK hKΩ
    have hKbar : K ⊆ Kbar := by
      intro z hz
      refine ⟨subset_closure (hKΩ hz).1, ?_⟩
      change b ≤ z.2
      exact (hKΩ hz).2.le
    have hWcontinuous (j : ℕ) : ContinuousOn (W j) K :=
      (hWcont j).mono hKbar
    have hWmono : ∀ z ∈ K, Monotone (fun j => W j z) := by
      intro z hz
      have hzΩ : z ∈ Ω := hKΩ hz
      have hVmono : Monotone (fun j => V j z) :=
        monotone_nat_of_le_succ (fun j => hVorder j z (by
          rw [← hΩeq]
          exact hzΩ))
      have hWstep : ∀ j, W j z = V j z := by
        intro j
        rw [hWvalue j z]
        have hzΩ' : z ∈ D.carrier ×ˢ Ioi b := by simpa [Ω] using hzΩ
        simp [hzΩ']
      intro i j hij
      change W i z ≤ W j z
      rw [hWstep i, hWstep j]
      exact hVmono hij
    have hpoint : ∀ z ∈ K, Tendsto (fun j => W j z) atTop (𝓝 (Ubar z)) := by
      intro z hz
      have hzΩ : z ∈ Ω := hKΩ hz
      have hWstep : ∀ j, W j z = V j z := by
        intro j
        rw [hWvalue j z]
        have hzΩ' : z ∈ D.carrier ×ˢ Ioi b := by simpa [Ω] using hzΩ
        simp [hzΩ']
      have hseqEq : (fun j => W j z) =ᶠ[atTop] fun j => V j z :=
        Eventually.of_forall fun j => hWstep j
      have hlim := Filter.Tendsto.congr' hseqEq.symm (hmonotone.2.2.2.2.2 z hzΩ)
      simpa [Ubar, hzΩ] using hlim
    exact Monotone.tendstoUniformlyOn_of_forall_tendsto hK hWcontinuous
      hWmono (hUbarcont.mono hKbar) hpoint
  exact ⟨by simpa [Ubar, Ω, Kbar] using hUbarcont,
    fun K hK hKΩ => by simpa [Ubar, Ω] using hDini K hK hKΩ⟩

end PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate
