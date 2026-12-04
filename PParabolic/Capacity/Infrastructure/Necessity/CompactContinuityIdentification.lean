/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialSequenceLimitUse
public import PParabolic.Supersolutions.CompactPotentialOrder
public import PParabolic.Capacity.Infrastructure.Necessity.CompactContinuityOfReduction
import PParabolic.Supersolutions.ConstantFutureExtension
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem compact_sequence_eventually_subset_open {n : ℕ}
    (Kj : ℕ → Set (PParabolic.Space n × ℝ)) (hKj : ∀ j, IsCompact (Kj j))
    (hdec : Antitone Kj) (S : Set (PParabolic.Space n × ℝ)) (hS : IsCompact S)
    (hsub : ∀ j, Kj j ⊆ S) (O : Set (PParabolic.Space n × ℝ)) (hO : IsOpen O)
    (hKO : (⋂ j, Kj j) ⊆ O) :
    ∃ N : ℕ, ∀ j, N ≤ j → Kj j ⊆ O := by
  classical
  let T : Set (PParabolic.Space n × ℝ) := S \ O
  have hTclosed : IsClosed T := by
    dsimp [T]
    exact hS.isClosed.inter hO.isClosed_compl
  have hTcompact : IsCompact T := hS.of_isClosed_subset hTclosed Set.sdiff_subset
  have hcover : T ⊆ ⋃ i, (Kj i)ᶜ := by
    intro z hz
    have hznot : z ∉ ⋂ j, Kj j := by
      intro hzK
      exact hz.2 (hKO hzK)
    obtain ⟨i, hi⟩ := not_forall.mp (by simpa only [Set.mem_iInter] using hznot)
    exact Set.mem_iUnion.mpr ⟨i, by simpa using hi⟩
  obtain ⟨I, hI⟩ := hTcompact.elim_finite_subcover
    (fun i => (Kj i)ᶜ) (fun i => (hKj i).isClosed.isOpen_compl) hcover
  refine ⟨I.sup id, ?_⟩
  intro j hNj z hzj
  by_cases hzO : z ∈ O
  · exact hzO
  · have hzT : z ∈ T := ⟨hsub j hzj, hzO⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hI hzT)
    obtain ⟨hiI, hiz⟩ := Set.mem_iUnion.mp hi
    have hnoti : z ∉ Kj i := by simpa using hiz
    have hij : i ≤ j := (Finset.le_sup (f := id) hiI).trans hNj
    exact False.elim (hnoti (hdec hij hzj))


private theorem shift_super {n : ℕ} (p : PParabolic.Exponent) (Ω : Set (PParabolic.Space n × ℝ))
  (v : PParabolic.Space n × ℝ → EReal)
  (hv : PParabolic.IsSuperparabolic p Ω v) (c : ℝ) :
    PParabolic.IsSuperparabolic p Ω (fun z => v z + (c : EReal)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hv.1.add' continuousOn_const.lowerSemicontinuousOn fun z hz =>
      EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot c)) (Or.inl (hv.2.1 z hz))
  · intro z hz hbot
    have hiff := EReal.add_eq_bot_iff.mp hbot
    rcases hiff with h | h
    · exact hv.2.1 z hz h
    · exact EReal.coe_ne_bot c h
  · apply hv.2.2.1.trans
    apply closure_mono
    rintro z ⟨hz,hfinite⟩
    refine ⟨hz,?_⟩
    intro htop
    have hcoe : ((v z).toReal : EReal) = v z := EReal.coe_toReal hfinite (hv.2.1 z hz)
    have heq : v z + (c : EReal) = ((v z).toReal + c : ℝ) := by
      rw [EReal.coe_add,hcoe]
    change v z + (c : EReal) = ⊤ at htop
    rw [heq] at htop
    exact (EReal.coe_ne_top _) htop
  · intro a b s t hab hst hcl q hcont hpar hbd z hz
    let Q := PParabolic.Analysis.Comparison.comparisonBox a b s t
    have hpar' : PParabolic.IsPParabolic p
        (PParabolic.spaceTimeCylinder (PParabolic.Analysis.Comparison.spatialBox a b) s t)
        (fun y => q y - c) := by
      change PParabolic.IsPParabolic p Q q at hpar
      refine ⟨(hcont.sub continuousOn_const).mono subset_closure, ?_⟩
      simpa only [Q, sub_eq_add_neg] using
        PParabolic.Obstacle.Internal.Comparison.weak_solution_add_constant_source hpar.2 (-c)
    have hbd' : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary a b s t,
        ((q y - c : ℝ) : EReal) ≤ v y := by
      intro y hy
      have hyU := hcl
        (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box a b s t hst hy)
      by_cases hyTop : v y = ⊤
      · simp [hyTop]
      · have hyBot := hv.2.1 y hyU
        have hcoe : ((v y).toReal : EReal) = v y := EReal.coe_toReal hyTop hyBot
        have hsum : v y + (c : EReal) = ((v y).toReal + c : ℝ) := by
          rw [EReal.coe_add,hcoe]
        have hbdCast : (q y : EReal) ≤ ((v y).toReal + c : ℝ) := by
          rw [EReal.coe_add,hcoe]
          exact hbd y hy
        have hreal : q y ≤ (v y).toReal + c := EReal.coe_le_coe_iff.mp hbdCast
        have hsub : q y - c ≤ (v y).toReal := by linarith
        have hcast : ((q y - c : ℝ) : EReal) ≤ (((v y).toReal : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.mpr hsub
        rw [hcoe] at hcast
        exact hcast
    have hinside := hv.2.2.2 a b s t hab hst hcl (fun y => q y-c)
      (hcont.sub continuousOn_const) hpar' hbd' z hz
    by_cases hzTop : v z = ⊤
    · simp [hzTop]
    · have hzBot := hv.2.1 z (hcl (subset_closure hz))
      have hcoe : ((v z).toReal : EReal) = v z := EReal.coe_toReal hzTop hzBot
      have hsum : v z + (c : EReal) = ((v z).toReal + c : ℝ) := by
        rw [EReal.coe_add,hcoe]
      have hinsideCast : ((q z-c : ℝ) : EReal) ≤ (((v z).toReal : ℝ) : EReal) := by
        rw [hcoe]
        exact hinside
      have hsub : q z-c ≤ (v z).toReal := EReal.coe_le_coe_iff.mp hinsideCast
      change (q z : EReal) ≤ v z + (c : EReal)
      rw [hsum]
      exact EReal.coe_le_coe_iff.mpr (by linarith)

/-- The decreasing-compact paragraph, including the shifted majorant and
pointwise sandwich on the original continuation cylinder. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compact_continuity_identification_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b a : ℝ) (hR : 0 < R) (ha : 0 < a)
    (Kj : ℕ → Set (PParabolic.Space n × ℝ)) (hKj : ∀ j, IsCompact (Kj j))
    (hdec : Antitone Kj) (hKjΩ : ∀ j, Kj j ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b) :
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    let K := ⋂ j, Kj j
    let Pj := fun j => PParabolic.balayage p R b ((Kj j).indicator (fun _ => a))
    let P := PParabolic.balayage p R b (K.indicator (fun _ => a))
    let W := fun z => ⨅ j, Pj j z
    (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (K.indicator (fun _ => a)),
      ∀ ε : ℝ, 0 < ε →
        IsOpen (Ω ∩ {z | ((a - ε : ℝ) : EReal) < v z}) ∧
        K ⊆ Ω ∩ {z | ((a - ε : ℝ) : EReal) < v z} ∧
        ∀ᶠ j in atTop,
          Kj j ⊆ Ω ∩ {z | ((a - ε : ℝ) : EReal) < v z} ∧
          (fun z => v z + (ε : EReal)) ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω
            ((Kj j).indicator (fun _ => a)) ∧
          ∀ z ∈ Ω, Pj j z ≤ v z + (ε : EReal)) ∧
    (∀ z ∈ Ω, P z ≤ W z ∧ W z ≤ PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω
      (K.indicator (fun _ => a)) z) ∧
    (∀ᵐ z ∂volume.restrict Ω, W z = P z) ∧
    (∀ᵐ z ∂volume.restrict Ω, PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω
      (K.indicator (fun _ => a)) z = P z) := by
  classical
  dsimp only
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  let K : Set (PParabolic.Space n × ℝ) := ⋂ j, Kj j
  let Pj := fun j => PParabolic.balayage p R b ((Kj j).indicator (fun _ => a))
  let W := fun z => ⨅ j, Pj j z
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hKΩ : K ⊆ Ω := (Set.iInter_subset Kj 0).trans (hKjΩ 0)
  have hclaim (v : PParabolic.Space n × ℝ → EReal)
      (hv : v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (K.indicator (fun _ => a)))
      (ε : ℝ) (hε : 0 < ε) :
      IsOpen (Ω ∩ {z | ((a - ε : ℝ) : EReal) < v z}) ∧
      K ⊆ Ω ∩ {z | ((a - ε : ℝ) : EReal) < v z} ∧
      ∀ᶠ j in atTop, Kj j ⊆ Ω ∩ {z | ((a - ε : ℝ) : EReal) < v z} ∧
        (fun z => v z + (ε : EReal)) ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω
          ((Kj j).indicator (fun _ => a)) ∧
        ∀ z ∈ Ω, Pj j z ≤ v z + (ε : EReal) := by
    let O : Set (PParabolic.Space n × ℝ) := Ω ∩ {z | ((a - ε : ℝ) : EReal) < v z}
    have hO : IsOpen O := by
      apply isOpen_iff_mem_nhds.mpr
      intro y hy
      have hsc := (lowerSemicontinuousWithinAt_iff.mp (hv.1.1 y hy.1))
        ((a - ε : ℝ) : EReal) hy.2
      have hsc' : ∀ᶠ w in 𝓝 y, ((a - ε : ℝ) : EReal) < v w := by
        simpa only [hΩ.nhdsWithin_eq hy.1] using hsc
      filter_upwards [hΩ.mem_nhds hy.1, hsc'] with w hwΩ hwv
      exact ⟨hwΩ, hwv⟩
    have hKO : K ⊆ O := by
      intro y hy
      have hm := (hv.2 y (hKΩ hy)).2
      have he : K.indicator (fun _ => a) y = a := by simp [hy]
      rw [he] at hm
      exact ⟨hKΩ hy, (EReal.coe_lt_coe_iff.mpr (sub_lt_self a hε)).trans_le hm⟩
    obtain ⟨N, hN⟩ := Wiener.Necessity.compact_sequence_eventually_subset_open Kj hKj hdec
      (Kj 0) (hKj 0) (fun j => hdec (Nat.zero_le j)) O hO hKO
    refine ⟨hO, hKO, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop N] with j hj
    have hsub := hN j hj
    have hshift : (fun z => v z + (ε : EReal)) ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω
        ((Kj j).indicator (fun _ => a)) := by
      refine ⟨Wiener.Necessity.shift_super p Ω v hv.1 ε, ?_⟩
      intro y hy
      have hnonneg : (0 : EReal) ≤ v y + (ε : EReal) :=
        add_nonneg (hv.2 y hy).1 (EReal.coe_le_coe_iff.mpr hε.le)
      refine ⟨hnonneg, ?_⟩
      by_cases hyK : y ∈ Kj j
      · have hthreshold := (hsub hyK).2
        by_cases htop : v y = ⊤
        · simp [hyK, htop]
        · have hbot := hv.1.2.1 y hy
          have hc : ((v y).toReal : EReal) = v y := EReal.coe_toReal htop hbot
          have ht : a - ε < (v y).toReal := by
            apply EReal.coe_lt_coe_iff.mp
            rw [hc]
            exact hthreshold
          have hsum : v y + (ε : EReal) = ((v y).toReal + ε : ℝ) := by
            rw [EReal.coe_add, hc]
          simp only [Set.indicator_of_mem hyK, hsum, EReal.coe_le_coe_iff]
          linarith
      · simpa only [Set.indicator_of_notMem hyK, EReal.coe_zero] using hnonneg
    refine ⟨hsub, hshift, ?_⟩
    intro z hz
    have hred : PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ((Kj j).indicator (fun _ => a)) z ≤
        v z + (ε : EReal) := by
      change (⨅ w : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ((Kj j).indicator (fun _ => a)), w.val z) ≤ _
      exact iInf_le_of_le ⟨_, hshift⟩ le_rfl
    exact ((PParabolic.Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope Ω hΩ
      (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ((Kj j).indicator (fun _ => a)))).2.1 z hz).trans hred
  have hWle (v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (K.indicator (fun _ => a)))
      (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : W z ≤ v.val z := by
    apply le_of_not_gt
    intro hgt
    obtain ⟨c, hvc, hcW⟩ := EReal.exists_between_coe_real hgt
    have ht : v.val z ≠ ⊤ := by
      intro he
      rw [he] at hvc
      exact (not_lt_of_ge le_top) hvc
    have hb := v.property.1.2.1 z hz
    have hc : ((v.val z).toReal : EReal) = v.val z := EReal.coe_toReal ht hb
    have hreal : (v.val z).toReal < c := by
      apply EReal.coe_lt_coe_iff.mp
      rw [hc]
      exact hvc
    let ε : ℝ := (c - (v.val z).toReal) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hclaim v.val v.property ε hε).2.2
    have hstep : W z ≤ v.val z + (ε : EReal) :=
      (iInf_le (fun j => Pj j z) N).trans ((hN N le_rfl).2.2 z hz)
    have hsmall : v.val z + (ε : EReal) < (c : EReal) := by
      rw [← hc, ← EReal.coe_add]
      apply EReal.coe_lt_coe_iff.mpr
      dsimp [ε]
      linarith
    exact (not_lt_of_ge (hstep.trans hsmall.le)) hcW
  have horder := PParabolic.Supersolutions.Internal.Comparison.compact_potential_order p R b a ha.le Kj hdec
  have hAE := (PParabolic.Capacity.Internal.Necessity.compactPotentialSequence_bounded_limit_use hn p hp R b a hR ha Kj hKj hdec hKjΩ).1
  have hraw := PParabolic.Capacity.Internal.Necessity.compactContinuity_necCanonical_use hn p hp R b a hR ha Kj hKj
    (Kj 0) (hKj 0) (hKjΩ 0) (fun j => hdec (Nat.zero_le j))
  refine ⟨hclaim, ?_, hAE, hraw⟩
  intro z hz
  refine ⟨horder.2.2.1 z, ?_⟩
  change W z ≤ ⨅ v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (K.indicator (fun _ => a)), v.val z
  exact le_iInf (fun v => hWle v z hz)

end Wiener.Necessity
