/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.CompactReduction
public import PParabolic.Capacity.DecreasingCompactCutoffs
public import PParabolic.Supersolutions.ConstantFutureExtension
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialCanonicalLimit
public import PParabolic.Obstacle.Capacity.SuperToWeak
public import PParabolic.Capacity.Capacity.BoundedReductionEnvelope
public import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
public import PParabolic.Obstacle.Penalty.ContinuationObstacle
public import PParabolic.Capacity.Capacity.ReductionRieszSupport
public import PParabolic.Dirichlet.Comparison.OpenSetComparison
import PParabolic.Regularity.Continuity.LocalSourceBounds
import PParabolic.Obstacle.Capacity.SuperToWeak
import PParabolic.Supersolutions.Capacity.WeakToSuperparabolic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section

namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal ContDiff

theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_smooth_cutoff_family {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    ∃ (h : ℕ → PParabolic.Space n × ℝ → ℝ) (S : Set (PParabolic.Space n × ℝ))
      (U : ℕ → PParabolic.Space n × ℝ → ℝ),
      IsCompact S ∧ S ⊆ PParabolic.Capacity.continuation d ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (h j) ∧ HasCompactSupport (h j) ∧
        tsupport (h j) ⊆ S ∧
        d.compactSet ⊆ interior {z | h j z = 1} ∧
        ∀ z, 0 ≤ h j z ∧ h j z ≤ 1) ∧
      (∀ z, Antitone (fun j => h j z)) ∧
      (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → d.compactSet ⊆ O →
        ∀ᶠ j in atTop, tsupport (h j) ⊆ O) ∧
      (∀ j, ContinuousOn (U j)
          (closure (PParabolic.euclideanBall d.radius) ×ˢ Ici d.bottom) ∧
        PParabolic.IsWeakSupersolution p (PParabolic.Capacity.continuation d) (U j) ∧
        (∀ z ∈ PParabolic.Capacity.continuation d,
          0 ≤ U j z ∧ U j z ≤ d.height ∧
            d.height * h j z ≤ U j z) ∧
        PParabolic.IsSuperparabolic p (PParabolic.Capacity.continuation d)
          (fun z => (U j z : EReal)) ∧
        (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.Capacity.continuation d)
            (fun z => d.height * h j z),
          ∀ z ∈ PParabolic.Capacity.continuation d, (U j z : EReal) ≤ v z) ∧
        (∀ z ∈ PParabolic.Capacity.continuation d,
          PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation d)
            (fun z => d.height * h j z) z = (U j z : EReal)) ∧
        PParabolic.IsWeakSolution p
          (PParabolic.Capacity.continuation d \ tsupport (fun z => d.height * h j z)) (U j) ∧
        (∀ T : ℝ, d.bottom < T →
          ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall d.radius),
            MemLp w p.q (volume.restrict (Ioo d.bottom T)) ∧
            ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
              ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall d.radius)]
                fun x => U j (x,t)) ∧
        (∃ ε : ℝ, 0 < ε ∧
          ∀ x ∈ PParabolic.euclideanBall d.radius, ∀ t ∈ Ioo d.bottom (d.bottom + ε),
            U j (x,t) = 0) ∧
        (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ x ∈ PParabolic.euclideanBall d.radius,
            d.radius - δ < PParabolic.spatialLength x →
              ∀ t : ℝ, d.bottom < t → |U j (x,t)| < ε)) ∧
      (∀ j z, z ∈ PParabolic.Capacity.continuation d → U (j+1) z ≤ U j z) ∧
      (∀ j z, z ∈ PParabolic.Capacity.continuation d →
        PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z ≤
          (U j z : EReal)) := by
  classical
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.continuation d
  have hΩ : IsOpen Ω := by
    change IsOpen (PParabolic.euclideanBall d.radius ×ˢ Ioi d.bottom)
    exact (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hKΩ : d.compactSet ⊆ Ω := by
    intro z hz
    have hzQ := d.subset hz
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ z.2 ∈ Ioo d.bottom d.top at hzQ
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ d.bottom < z.2
    exact ⟨hzQ.1, hzQ.2.1⟩
  obtain ⟨h, S, hScompact, hSΩ, hh, hanti, hevent⟩ :=
    PParabolic.Capacity.Internal.Comparison.exists_decreasing_compact_obstacle_cutoffs Ω hΩ d.compactSet
      d.isCompact hKΩ
  let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => d.height * h j z
  have hconst : ContDiff ℝ (⊤ : ℕ∞) (fun _ : PParabolic.Space n × ℝ => d.height) := contDiff_const
  have hψsmooth (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ψ j) := by
    simpa only [ψ, Pi.mul_apply] using hconst.mul (hh j).1
  have hψcont (j : ℕ) : Continuous (ψ j) := (hψsmooth j).continuous
  have hψsupport (j : ℕ) : tsupport (ψ j) ⊆ S := by
    intro z hz
    exact (hh j).2.2.1 (tsupport_mul_subset_right hz)
  have hψcompact (j : ℕ) : HasCompactSupport (ψ j) := by
    apply HasCompactSupport.of_support_subset_isCompact hScompact
    intro z hz
    exact hψsupport j (subset_tsupport (f := ψ j) hz)
  have hψΩ (j : ℕ) : tsupport (ψ j) ⊆ Ω := (hψsupport j).trans hSΩ
  have hψrange (j : ℕ) (z : PParabolic.Space n × ℝ) :
      0 ≤ ψ j z ∧ ψ j z ≤ d.height := by
    constructor
    · exact mul_nonneg d.height_pos.le ((hh j).2.2.2.2 z).1
    · calc
        d.height * h j z ≤ d.height * 1 :=
          mul_le_mul_of_nonneg_left ((hh j).2.2.2.2 z).2 d.height_pos.le
        _ = d.height := by ring
  have hResult (j : ℕ) :
      ∃ V : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn V (closure (PParabolic.euclideanBall d.radius) ×ˢ Ici d.bottom) ∧
        PParabolic.IsWeakSupersolution p Ω V ∧
        (∀ z ∈ Ω, 0 ≤ V z ∧ V z ≤ d.height ∧ ψ j z ≤ V z) ∧
        PParabolic.IsSuperparabolic p Ω (fun z => (V z : EReal)) ∧
        (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (ψ j),
          ∀ z ∈ Ω, (V z : EReal) ≤ v z) ∧
        (∀ z ∈ Ω,
          PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (ψ j) z = (V z : EReal)) ∧
        PParabolic.IsWeakSolution p (Ω \ tsupport (ψ j)) V ∧
        (∀ T : ℝ, d.bottom < T →
          ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall d.radius),
            MemLp w p.q (volume.restrict (Ioo d.bottom T)) ∧
            ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
              ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall d.radius)]
                fun x => V (x,t)) ∧
        (∃ ε : ℝ, 0 < ε ∧
          ∀ x ∈ PParabolic.euclideanBall d.radius, ∀ t ∈ Ioo d.bottom (d.bottom + ε),
            V (x,t) = 0) ∧
        (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ x ∈ PParabolic.euclideanBall d.radius,
            d.radius - δ < PParabolic.spatialLength x →
              ∀ t : ℝ, d.bottom < t → |V (x,t)| < ε) := by
    obtain ⟨V, hcont, hweak, hbounds, _hbottom, _hlateral, htrace,
      _hcontact, hoff, hsuper, hleast, hred, hstrip, hdecay⟩ :=
      PParabolic.Obstacle.Internal.Comparison.continuous_continuation_obstacle_source (n := n) hn p hp
        d.radius d.bottom d.height d.radius_pos d.height_pos.le
        (ψ j) (hψcont j) (hψcompact j) (hψΩ j) (hψrange j)
    exact ⟨V, hcont, hweak, hbounds, hsuper, hleast,
      fun z hz => (hred z hz).1, hoff, htrace, hstrip, hdecay⟩
  choose U hUcont hUweak hUbounds hUsp hUleast hUreduce hUoff hUtrace
    hUstrip hUdecay using hResult
  have hObs (j : ℕ) (z : PParabolic.Space n × ℝ) : PParabolic.Capacity.obstacle d z ≤ ψ j z := by
    by_cases hz : z ∈ d.compactSet
    · have hOne : h j z = 1 := by
        have hmem := interior_subset ((hh j).2.2.2.1 hz)
        simpa only [Set.mem_ofPred_eq] using hmem
      simp [PParabolic.Capacity.obstacle, hz, ψ, hOne]
    · simp [PParabolic.Capacity.obstacle, hz, ψ]
      exact (hψrange j z).1
  have hMajor (j : ℕ) :
      (fun z => (U j z : EReal)) ∈
        PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (PParabolic.Capacity.obstacle d) := by
    refine ⟨hUsp j, ?_⟩
    intro z hz
    refine ⟨EReal.coe_le_coe_iff.mpr (hUbounds j z hz).1, ?_⟩
    exact EReal.coe_le_coe_iff.mpr ((hObs j z).trans (hUbounds j z hz).2.2)
  have hMono (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : U (j+1) z ≤ U j z := by
    have hStepObs (y : PParabolic.Space n × ℝ) : ψ (j+1) y ≤ ψ j y := by
      dsimp [ψ]
      exact mul_le_mul_of_nonneg_left (hanti y (Nat.le_succ j)) d.height_pos.le
    have hStepMajor : (fun y => (U j y : EReal)) ∈
        PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (ψ (j+1)) := by
      refine ⟨hUsp j, ?_⟩
      intro y hy
      refine ⟨EReal.coe_le_coe_iff.mpr (hUbounds j y hy).1, ?_⟩
      exact EReal.coe_le_coe_iff.mpr ((hStepObs y).trans (hUbounds j y hy).2.2)
    exact EReal.coe_le_coe_iff.mp (hUleast (j+1) _ hStepMajor z hz)
  have hRawLe (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d) z ≤ (U j z : EReal) := by
    change (⨅ v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (PParabolic.Capacity.obstacle d), v.val z) ≤ _
    exact iInf_le_of_le ⟨fun y => (U j y : EReal), hMajor j⟩ le_rfl
  have hBalLe (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z ≤
        (U j z : EReal) := by
    change PParabolic.Analysis.Comparison.lowerRegularization Ω
      (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d)) z ≤ _
    apply iSup_le
    intro r
    unfold PParabolic.Analysis.Internal.Comparison.ballInfimum
    exact (iInf_le_of_le ⟨z, PParabolic.Analysis.Internal.Comparison.mem_spaceTimeBall_self z r.property.1⟩ le_rfl)
      |>.trans (hRawLe j z hz)
  refine ⟨h, S, U, hScompact, hSΩ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact ⟨(hh j).1, (hh j).2.1, (hh j).2.2.1, (hh j).2.2.2.1,
      fun z => ⟨(hh j).2.2.2.2 z |>.1, (hh j).2.2.2.2 z |>.2⟩⟩
  · exact hanti
  · exact hevent
  · intro j
    exact ⟨hUcont j, hUweak j, hUbounds j, hUsp j, hUleast j,
      hUreduce j, hUoff j, hUtrace j, hUstrip j, hUdecay j⟩
  · exact hMono
  · exact hBalLe

theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_initial_and_lateral_boundary {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    (∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ PParabolic.euclideanBall d.radius, ∀ t ∈ Ioo d.bottom (d.bottom + ε),
        PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,t) = 0) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ PParabolic.euclideanBall d.radius, d.radius - δ < PParabolic.spatialLength x →
        ∀ t : ℝ, d.bottom < t →
          |(PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d)
              (x,t)).toReal| < ε) := by
  classical
  obtain ⟨h,S,U,hS,hSΩ,hh,hanti,hevent,hUdata,hmono,hBalLe⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_smooth_cutoff_family hn p hp d
  rcases hUdata 0 with
    ⟨_hcont,_hweak,_hbounds,_hsuper,_hleast,_hred,_hoff,_htrace,hstrip,hdecay⟩
  have hPotential := PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p hp d
  have hRange (z : PParabolic.Space n × ℝ) (hz : z ∈ PParabolic.Capacity.continuation d) :
      0 ≤ (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal ∧
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal ≤ d.height :=
    hPotential.2.2.1 ⟨z,hz⟩
  have hERange (z : PParabolic.Space n × ℝ) (hz : z ∈ PParabolic.Capacity.continuation d) :
      0 ≤ PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z ∧
      PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z ≤ (d.height : EReal) := by
    simpa only [PParabolic.Capacity.reducedContinuation] using
      (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).2.2.2.1 ⟨z,hz⟩
  have hcoe (z : PParabolic.Space n × ℝ) (hz : z ∈ PParabolic.Capacity.continuation d) :
      ((PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal : EReal) =
        PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z := by
    apply EReal.coe_toReal
    · exact ne_top_of_le_ne_top (EReal.coe_ne_top d.height)
        (hERange z hz).2
    · exact ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hERange z hz).1)
  refine ⟨?_, ?_⟩
  · obtain ⟨ε,hε,hzero⟩ := hstrip
    refine ⟨ε,hε,?_⟩
    intro x hx t ht
    have hz : (x,t) ∈ PParabolic.Capacity.continuation d := ⟨hx,ht.1⟩
    have hle := hBalLe 0 (x,t) hz
    rw [hzero x hx t ht] at hle
    apply le_antisymm hle
    rw [← hcoe (x,t) hz]
    exact EReal.coe_le_coe_iff.mpr (hRange (x,t) hz).1
  · intro ε hε
    obtain ⟨δ,hδ,hbound⟩ := hdecay ε hε
    refine ⟨δ,hδ,?_⟩
    intro x hx hnear t ht
    have hz : (x,t) ∈ PParabolic.Capacity.continuation d := ⟨hx,ht⟩
    have hleE := hBalLe 0 (x,t) hz
    have hle : (PParabolic.balayage p d.radius d.bottom
        (PParabolic.Capacity.obstacle d) (x,t)).toReal ≤ U 0 (x,t) := by
      apply EReal.coe_le_coe_iff.mp
      rw [hcoe (x,t) hz]
      exact hleE
    have hPnonneg := (hRange (x,t) hz).1
    rw [abs_of_nonneg hPnonneg]
    exact (hle.trans (le_abs_self (U 0 (x,t)))).trans_lt
      (hbound x hx hnear t ht)

private theorem compactPotential_decreasing_limit_is_raw_reduction {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    ∃ (h : ℕ → PParabolic.Space n × ℝ → ℝ) (U : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j, PParabolic.IsSuperparabolic p (PParabolic.Capacity.continuation d)
        (fun z => (U j z : EReal)) ∧
        PParabolic.IsWeakSupersolution p (PParabolic.Capacity.continuation d) (U j) ∧
        (∀ z ∈ PParabolic.Capacity.continuation d,
          0 ≤ U j z ∧ U j z ≤ d.height ∧ PParabolic.Capacity.obstacle d z ≤ U j z) ∧
        PParabolic.IsWeakSolution p
          (PParabolic.Capacity.continuation d \ tsupport (fun z => d.height * h j z)) (U j)) ∧
      (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → d.compactSet ⊆ O →
        ∀ᶠ j in atTop, tsupport (h j) ⊆ O) ∧
      (∀ j z, z ∈ PParabolic.Capacity.continuation d → U (j+1) z ≤ U j z) ∧
      (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.Capacity.continuation d)
          (PParabolic.Capacity.obstacle d),
        ∀ ε : ℝ, 0 < ε →
          ∀ᶠ j in atTop, ∀ z ∈ PParabolic.Capacity.continuation d,
            (U j z : EReal) ≤ v z + (ε : EReal)) ∧
      ∀ z ∈ PParabolic.Capacity.continuation d,
        (⨅ j, (U j z : EReal)) =
          PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation d)
            (PParabolic.Capacity.obstacle d) z := by
  classical
  obtain ⟨h,S,U,hS,hSΩ,hh,hanti,hevent,hUdata,hmono,hBalLe⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_smooth_cutoff_family hn p hp d
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.continuation d
  let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => d.height * h j z
  have hΩ : IsOpen Ω := by
    change IsOpen (PParabolic.euclideanBall d.radius ×ˢ Ioi d.bottom)
    exact (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hKΩ : d.compactSet ⊆ Ω := by
    intro z hz
    have hzQ := d.subset hz
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ z.2 ∈ Ioo d.bottom d.top at hzQ
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ d.bottom < z.2
    exact ⟨hzQ.1,hzQ.2.1⟩
  have hUsp (j : ℕ) := (hUdata j).2.2.2.1
  have hUweak (j : ℕ) := (hUdata j).2.1
  have hUoff (j : ℕ) := (hUdata j).2.2.2.2.2.2.1
  have hUleast (j : ℕ) := (hUdata j).2.2.2.2.1
  have hUrange (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) := (hUdata j).2.2.1 z hz
  have hMajor (j : ℕ) :
      (fun z => (U j z : EReal)) ∈
        PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (PParabolic.Capacity.obstacle d) := by
    refine ⟨hUsp j, ?_⟩
    intro z hz
    have hcut : PParabolic.Capacity.obstacle d z ≤ d.height * h j z := by
      by_cases hK : z ∈ d.compactSet
      · have hOne : h j z = 1 := by
          have hm := interior_subset ((hh j).2.2.2.1 hK)
          simpa only [Set.mem_ofPred_eq] using hm
        simp [PParabolic.Capacity.obstacle, hK, hOne]
      · simp [PParabolic.Capacity.obstacle, hK]
        exact mul_nonneg d.height_pos.le ((hh j).2.2.2.2 z).1
    refine ⟨EReal.coe_le_coe_iff.mpr (hUrange j z hz).1, ?_⟩
    exact EReal.coe_le_coe_iff.mpr (hcut.trans (hUrange j z hz).2.2)
  have hShiftSuper (v : PParabolic.Space n × ℝ → EReal)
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
  have hShiftMajor (v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (PParabolic.Capacity.obstacle d))
      (ε : ℝ) (hε : 0 < ε) (O : Set (PParabolic.Space n × ℝ)) (j : ℕ)
      (hSupport : tsupport (ψ j) ⊆ O)
      (hLower : ∀ y, y ∈ O → (d.height - ε : EReal) < v.val y) :
      (fun y => v.val y + (ε : EReal)) ∈
        PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (ψ j) := by
    refine ⟨hShiftSuper v.val v.property.1 ε, ?_⟩
    intro y hy
    have hv := v.property.2 y hy
    have hnonneg : (0 : EReal) ≤ v.val y + (ε : EReal) :=
      add_nonneg hv.1 (EReal.coe_le_coe_iff.mpr hε.le)
    refine ⟨hnonneg,?_⟩
    by_cases hymem : y ∈ tsupport (ψ j)
    · have hyO := hSupport hymem
      by_cases hyTop : v.val y = ⊤
      · simp [hyTop]
      · have hyBot := v.property.1.2.1 y hy
        have hcoe : ((v.val y).toReal : EReal) = v.val y :=
          EReal.coe_toReal hyTop hyBot
        have hstrict : d.height - ε < (v.val y).toReal := by
          apply EReal.coe_lt_coe_iff.mp
          rw [hcoe]
          exact hLower y hyO
        have hψupper : ψ j y ≤ d.height := by
          dsimp [ψ]
          calc
            d.height * h j y ≤ d.height * 1 :=
              mul_le_mul_of_nonneg_left ((hh j).2.2.2.2 y).2 d.height_pos.le
            _ = d.height := by ring
        have hreal : ψ j y ≤ (v.val y).toReal + ε := by linarith [hψupper,hstrict]
        have hsum : v.val y + (ε : EReal) = ((v.val y).toReal + ε : ℝ) := by
          rw [EReal.coe_add,hcoe]
        have hcast : (ψ j y : EReal) ≤ ((v.val y).toReal + ε : ℝ) :=
          EReal.coe_le_coe_iff.mpr hreal
        rw [← hsum] at hcast
        exact hcast
    · have hzero : ψ j y = 0 := by
        by_contra hne
        have hySupport : y ∈ Function.support (ψ j) := (Function.mem_support).mpr hne
        exact hymem (subset_tsupport (f := ψ j) hySupport)
      simpa only [hzero,EReal.coe_zero] using hnonneg
  have hEventually (v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (PParabolic.Capacity.obstacle d))
      (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ j in atTop, ∀ z ∈ Ω, (U j z : EReal) ≤ v.val z + (ε : EReal) := by
    let O : Set (PParabolic.Space n × ℝ) := Ω ∩ {y | (d.height - ε : EReal) < v.val y}
    have hLower : ∀ y, y ∈ O → (d.height - ε : EReal) < v.val y := fun y hy => hy.2
    have hOopen : IsOpen O := by
      apply isOpen_iff_mem_nhds.mpr
      intro y hy
      have hsc := (lowerSemicontinuousWithinAt_iff.mp (v.property.1.1 y hy.1))
        (d.height - ε : EReal) hy.2
      have hsc' : ∀ᶠ w in 𝓝 y, (d.height - ε : EReal) < v.val w := by
        simpa only [hΩ.nhdsWithin_eq hy.1] using hsc
      filter_upwards [hΩ.mem_nhds hy.1,hsc'] with w hwΩ hwv
      exact ⟨hwΩ,hwv⟩
    have hKO : d.compactSet ⊆ O := by
      intro y hy
      have hyΩ := hKΩ hy
      have hv := v.property.2 y hyΩ
      have hobs : PParabolic.Capacity.obstacle d y = d.height := by simp [PParabolic.Capacity.obstacle,hy]
      rw [hobs] at hv
      exact ⟨hyΩ,(EReal.coe_lt_coe_iff.mpr (sub_lt_self _ hε)).trans_le hv.2⟩
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hevent O hOopen hKO)
    refine Filter.eventually_atTop.2 ⟨N,?_⟩
    intro j hNj
    have hSupport : tsupport (ψ j) ⊆ O := by
      intro y hy
      exact hN j hNj (tsupport_mul_subset_right hy)
    intro z hz
    exact hUleast j _ (hShiftMajor v ε hε O j hSupport hLower) z hz
  have hLimitLe (v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (PParabolic.Capacity.obstacle d))
      (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      (⨅ j, (U j z : EReal)) ≤ v.val z := by
    apply le_of_not_gt
    intro hgt
    obtain ⟨c,hvc,hcW⟩ := EReal.exists_between_coe_real hgt
    have hvTop : v.val z ≠ ⊤ := by
      intro htop
      rw [htop] at hvc
      exact (not_lt_of_ge le_top) hvc
    have hvBot := v.property.1.2.1 z hz
    have hvcoe : ((v.val z).toReal : EReal) = v.val z := EReal.coe_toReal hvTop hvBot
    have hvcReal : (v.val z).toReal < c := by
      apply EReal.coe_lt_coe_iff.mp
      rw [hvcoe]
      exact hvc
    let ε : ℝ := (c - (v.val z).toReal) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hEv := hEventually v ε hε
    obtain ⟨j,hj⟩ := Filter.eventually_atTop.mp hEv
    have hsum : v.val z + (ε : EReal) = ((v.val z).toReal + ε : ℝ) := by
      rw [EReal.coe_add,hvcoe]
    have hsmall : v.val z + (ε : EReal) < (c : EReal) := by
      rw [hsum]
      apply EReal.coe_lt_coe_iff.mpr
      dsimp [ε]
      linarith
    have hstep : (⨅ k, (U k z : EReal)) ≤ v.val z + (ε : EReal) :=
      (iInf_le (fun k => (U k z : EReal)) j).trans (hj j le_rfl z hz)
    exact (lt_irrefl (c : EReal)) (lt_trans (lt_of_lt_of_le hcW hstep) hsmall)
  have hRawLe (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d) z ≤
        ⨅ j, (U j z : EReal) := by
    apply le_iInf
    intro j
    exact iInf_le_of_le ⟨fun y => (U j y : EReal), hMajor j⟩ le_rfl
  have hRawGe (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      (⨅ j, (U j z : EReal)) ≤
        PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d) z := by
    change (⨅ j, (U j z : EReal)) ≤
      ⨅ v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (PParabolic.Capacity.obstacle d), v.val z
    apply le_iInf
    intro v
    exact hLimitLe v z hz
  refine ⟨h, U, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact ⟨hUsp j, hUweak j,
      (fun z hz => ⟨(hUrange j z hz).1,(hUrange j z hz).2.1,
        EReal.coe_le_coe_iff.mp ((hMajor j).2 z hz).2⟩), hUoff j⟩
  · exact hevent
  · exact hmono
  · intro v hv ε hε
    exact hEventually ⟨v,hv⟩ ε hε
  · intro z hz
    exact le_antisymm (hRawGe z hz) (hRawLe z hz)


private theorem compactPotential_smooth_limit_flux_convergence {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    ∃ (h : ℕ → PParabolic.Space n × ℝ → ℝ) (U : ℕ → PParabolic.Space n × ℝ → ℝ)
      (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ j, PParabolic.IsWeakSupersolutionWith p
        (PParabolic.Capacity.continuation d) (U j) (G j)) ∧
      (∀ j, PParabolic.IsWeakSolution p
        (PParabolic.Capacity.continuation d \ tsupport (fun z => d.height * h j z)) (U j)) ∧
      (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → d.compactSet ⊆ O →
        ∀ᶠ j in atTop, tsupport (h j) ⊆ O) ∧
      PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d)
        (fun z => (PParabolic.balayage p d.radius d.bottom
          (PParabolic.Capacity.obstacle d) z).toReal) H ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ PParabolic.Capacity.continuation d →
        Tendsto (fun j => eLpNorm
          (fun z => PParabolic.Equation.pFlux p (G j z) - PParabolic.Equation.pFlux p (H z)) 1 (volume.restrict K))
          atTop (𝓝 0)) ∧
      ∃ μ : Measure (PParabolic.Capacity.continuation d),
        ∃ ν : ℕ → Measure (PParabolic.Capacity.continuation d),
          IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
          (∀ j, IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j)) ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (fun z => (PParabolic.balayage p d.radius d.bottom
                (PParabolic.Capacity.obstacle d) z).toReal) H φ.val)
              (volume.restrict (PParabolic.Capacity.continuation d)) ∧
            Integrable (fun z : PParabolic.Capacity.continuation d => φ.val z.val) μ ∧
            (∫ z in PParabolic.Capacity.continuation d,
              PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
                (fun z => (PParabolic.balayage p d.radius d.bottom
                  (PParabolic.Capacity.obstacle d) z).toReal) H φ.val z) =
              ∫ z : PParabolic.Capacity.continuation d, φ.val z.val ∂μ) ∧
          (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) φ.val)
              (volume.restrict (PParabolic.Capacity.continuation d)) ∧
            Integrable (fun z : PParabolic.Capacity.continuation d => φ.val z.val) (ν j) ∧
            (∫ z in PParabolic.Capacity.continuation d,
              PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) φ.val z) =
              ∫ z : PParabolic.Capacity.continuation d, φ.val z.val ∂(ν j)) ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
            Tendsto (fun j => ∫ z : PParabolic.Capacity.continuation d,
              φ.val z.val ∂(ν j)) atTop
              (𝓝 (∫ z : PParabolic.Capacity.continuation d, φ.val z.val ∂μ)) := by
  classical
  obtain ⟨h,U,hdata,hevent,hmono,_hmajor,hraw⟩ :=
    compactPotential_decreasing_limit_is_raw_reduction hn p hp d
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.continuation d
  let PE : PParabolic.Space n × ℝ → EReal :=
    PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d)
  let P : PParabolic.Space n × ℝ → ℝ := fun z => (PE z).toReal
  have hΩ : IsOpen Ω := by
    change IsOpen (PParabolic.euclideanBall d.radius ×ˢ Ioi d.bottom)
    exact (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hObstacleBounds (z : PParabolic.Space n × ℝ) :
      0 ≤ PParabolic.Capacity.obstacle d z ∧ PParabolic.Capacity.obstacle d z ≤ d.height := by
    by_cases hz : z ∈ d.compactSet
    · simp [PParabolic.Capacity.obstacle,hz,d.height_pos.le]
    · simp [PParabolic.Capacity.obstacle,hz,d.height_pos.le]
  have hBoundedRed := PParabolic.Obstacle.Internal.Comparison.bounded_reduction_source p Ω hΩ d.height
    d.height_pos.le (PParabolic.Capacity.obstacle d) (fun z _ => hObstacleBounds z)
  have hBoundedEnv := PParabolic.Capacity.Internal.Legacy.Comparison.bounded_reduction_envelope_source hn p hp Ω hΩ
    d.height d.height_pos.le (PParabolic.Capacity.obstacle d) (fun z _ => hObstacleBounds z)
  have hRegEq (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      PParabolic.Analysis.Comparison.lowerRegularization Ω
          (PParabolic.Obstacle.Comparison.boundedPointwiseReduction p Ω (PParabolic.Capacity.obstacle d) d.height) z =
        PParabolic.Analysis.Comparison.lowerRegularization Ω
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d)) z := by
    unfold PParabolic.Analysis.Comparison.lowerRegularization
    congr 1
    funext r
    unfold PParabolic.Analysis.Internal.Comparison.ballInfimum
    congr 1
    funext y
    exact hBoundedRed.2.2.1 y.val (r.property.2 y.property)
  have hBalEq (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      PParabolic.boundedBalayage p Ω (PParabolic.Capacity.obstacle d) d.height z = PE z := by
    calc
      PParabolic.boundedBalayage p Ω (PParabolic.Capacity.obstacle d) d.height z =
          PParabolic.Obstacle.Internal.Comparison.compactLowerRegularization Ω
            (PParabolic.Obstacle.Comparison.boundedPointwiseReduction p Ω (PParabolic.Capacity.obstacle d) d.height) z := rfl
      _ = PParabolic.Analysis.Comparison.lowerRegularization Ω
          (PParabolic.Obstacle.Comparison.boundedPointwiseReduction p Ω (PParabolic.Capacity.obstacle d) d.height) z :=
        hBoundedRed.2.2.2.1 _ z hz
      _ = PParabolic.Analysis.Comparison.lowerRegularization Ω
          (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d)) z := hRegEq z hz
      _ = PE z := rfl
  have hRawLimitAE : ∀ᵐ z ∂volume.restrict Ω,
      (⨅ j, (U j z : EReal)) = PE z := by
    filter_upwards [hBoundedEnv.2.1, ae_restrict_mem hΩ.measurableSet] with z hEnv hz
    calc
      (⨅ j, (U j z : EReal)) =
          PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (PParabolic.Capacity.obstacle d) z := hraw z hz
      _ = PParabolic.Obstacle.Comparison.boundedPointwiseReduction p Ω (PParabolic.Capacity.obstacle d) d.height z :=
        (hBoundedRed.2.2.1 z hz).symm
      _ = PParabolic.boundedBalayage p Ω (PParabolic.Capacity.obstacle d) d.height z := hEnv.symm
      _ = PE z := hBalEq z hz
  have hERange (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      0 ≤ PE z ∧ PE z ≤ (d.height : EReal) := by
    simpa only [PE,PParabolic.Capacity.reducedContinuation] using
      (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).2.2.2.1 ⟨z,hz⟩
  have hPcast (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      ((P z : ℝ) : EReal) = PE z := by
    dsimp [P]
    apply EReal.coe_toReal
    · exact ne_top_of_le_ne_top (EReal.coe_ne_top d.height) (hERange z hz).2
    · exact ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hERange z hz).1)
  have hweak (j : ℕ) := (hdata j).2.1
  have hrange (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) := (hdata j).2.2.1 z hz
  have hrawG (j : ℕ) : PParabolic.IsWeakSupersolutionWith p Ω
      (U j) (Classical.choose
        ((PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Ω hΩ (U j)).mp (hweak j))) :=
    Classical.choose_spec
      ((PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Ω hΩ (U j)).mp (hweak j))
  let G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j => Classical.choose
    ((PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Ω hΩ (U j)).mp (hweak j))
  have hRaw (j : ℕ) : PParabolic.IsWeakSupersolutionWith p Ω (U j) (G j) :=
    hrawG j
  have hBounds (j : ℕ) : ∀ᵐ z ∂volume.restrict Ω, 0 ≤ U j z ∧ U j z ≤ d.height := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    exact ⟨(hrange j z hz).1,(hrange j z hz).2.1⟩
  have hAntitone (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : Antitone (fun j => U j z) := by
    apply antitone_nat_of_succ_le
    intro j
    exact hmono j z hz
  have hBdd (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : BddBelow (Set.range fun j => U j z) := by
    refine ⟨0,?_⟩
    rintro y ⟨j,rfl⟩
    exact (hrange j z hz).1
  have hCastInf (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      ((sInf (Set.range fun j => U j z) : ℝ) : EReal) = ⨅ j, (U j z : EReal) := by
    apply le_antisymm
    · exact le_iInf fun j => EReal.coe_le_coe_iff.mpr
        (csInf_le (hBdd z hz) ⟨j,rfl⟩)
    · apply le_of_not_gt
      intro hgt
      obtain ⟨c,hc,hc'⟩ := EReal.exists_between_coe_real hgt
      have hcle : c ≤ sInf (Set.range fun j => U j z) := by
        apply le_csInf (Set.range_nonempty fun j => U j z)
        rintro y ⟨j,rfl⟩
        exact EReal.coe_le_coe_iff.mp (hc'.le.trans (iInf_le _ j))
      exact (not_lt_of_ge hcle) (EReal.coe_lt_coe_iff.mp hc)
  have hLimitAE : ∀ᵐ z ∂volume.restrict Ω,
      Tendsto (fun j => U j z) atTop (𝓝 (P z)) := by
    filter_upwards [hRawLimitAE,ae_restrict_mem hΩ.measurableSet] with z hlim hz
    have hrealEq : sInf (Set.range fun j => U j z) = P z := by
      have hcast : ((sInf (Set.range fun j => U j z) : ℝ) : EReal) = (P z : EReal) := by
        calc
          _ = ⨅ j, (U j z : EReal) := hCastInf z hz
          _ = PE z := hlim
          _ = (P z : EReal) := (hPcast z hz).symm
      exact_mod_cast hcast
    have hseq := tendsto_atTop_ciInf (hAntitone z hz) (hBdd z hz)
    have hrealEq' : (⨅ j, U j z) = P z := by
      change sInf (Set.range fun j => U j z) = P z
      exact hrealEq
    rw [hrealEq'] at hseq
    exact hseq
  obtain ⟨H,hRawLimit,hLimitData⟩ :=
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_supersolution_limit_source hn p Ω hΩ d.height U G P
      hRaw hBounds hLimitAE
  rcases hLimitData.2 with
    ⟨μ,ν,hμloc,hμreg,hνregular,hμrep,hνrep,hTestLimit,_hMass⟩
  refine ⟨h,U,G,H,hRaw,?_,hevent,hRawLimit,?_,?_⟩
  · intro j
    exact (hdata j).2.2.2
  · intro K hK hKΩ
    rcases hLimitData.1 K hK hKΩ with
      ⟨_hMem,_hGradientBound,_hValueConvergence,_hGradientConvergence,_hSubseq,
        _hCoercivity,_hGradientMeasureConvergence,_hFluxMeasureConvergence,hFluxConvergence,
        _hFluxBound,_hFluxLimitMem,_hFluxSequenceMem,_hPairing⟩
    exact hFluxConvergence
  · refine ⟨μ,ν,hμloc,hμreg,hνregular,?_,?_,hTestLimit⟩
    · intro φ
      exact hμrep φ
    · intro j φ
      exact hνrep j φ


theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_limit_riesz_measure_supported {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    ∃ μ : Measure (PParabolic.Capacity.continuation d),
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d)
          (fun z => (PParabolic.balayage p d.radius d.bottom
            (PParabolic.Capacity.obstacle d) z).toReal) H ∧
        (∀ z ∈ PParabolic.Capacity.continuation d,
          0 ≤ (PParabolic.balayage p d.radius d.bottom
            (PParabolic.Capacity.obstacle d) z).toReal ∧
          (PParabolic.balayage p d.radius d.bottom
            (PParabolic.Capacity.obstacle d) z).toReal ≤ d.height) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
          tsupport φ.val ⊆ PParabolic.Capacity.continuation d \ tsupport (PParabolic.Capacity.obstacle d) →
          (∫ y in PParabolic.Capacity.continuation d,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (fun z => (PParabolic.balayage p d.radius d.bottom
                (PParabolic.Capacity.obstacle d) z).toReal) H φ.val y) = 0) ∧
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
            (PParabolic.Capacity.continuation d)
            (fun z => (PParabolic.balayage p d.radius d.bottom
              (PParabolic.Capacity.obstacle d) z).toReal) G ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (fun z => (PParabolic.balayage p d.radius d.bottom
                (PParabolic.Capacity.obstacle d) z).toReal) G φ.val)
              (volume.restrict (PParabolic.Capacity.continuation d)) ∧
            (∫ z in PParabolic.Capacity.continuation d,
              PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
                (fun z => (PParabolic.balayage p d.radius d.bottom
                  (PParabolic.Capacity.obstacle d) z).toReal) G φ.val z) =
              ∫ z : PParabolic.Capacity.continuation d, φ.val z.val ∂μ) ∧
        μ.support ⊆ {z : PParabolic.Capacity.continuation d | z.val ∈ d.compactSet} ∧
        ∃ (U : ℕ → PParabolic.Space n × ℝ → ℝ)
          (Gseq : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
          (ν : ℕ → Measure (PParabolic.Capacity.continuation d)),
          (∀ j, PParabolic.IsWeakSupersolutionWith p
            (PParabolic.Capacity.continuation d) (U j) (Gseq j)) ∧
          (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (Gseq j) φ.val)
              (volume.restrict (PParabolic.Capacity.continuation d)) ∧
            Integrable (fun z : PParabolic.Capacity.continuation d => φ.val z.val) (ν j) ∧
            (∫ z in PParabolic.Capacity.continuation d,
              PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (Gseq j) φ.val z) =
              ∫ z : PParabolic.Capacity.continuation d, φ.val z.val ∂(ν j)) ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
            Tendsto (fun j => ∫ z : PParabolic.Capacity.continuation d,
              φ.val z.val ∂(ν j)) atTop
              (𝓝 (∫ z : PParabolic.Capacity.continuation d, φ.val z.val ∂μ)) := by
  classical
  obtain ⟨h,U,Gseq,H,hRaw,hOff,hevent,hRawLimit,_hFlux,μ,ν,hμloc,hμreg,
    hνregular,hμrep,hνrep,hTestLimit⟩ :=
    Wiener.Necessity.compactPotential_smooth_limit_flux_convergence hn p hp d
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.continuation d
  let PE : PParabolic.Space n × ℝ → EReal :=
    PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d)
  let P : PParabolic.Space n × ℝ → ℝ := fun z => (PE z).toReal
  have hΩ : IsOpen Ω := by
    change IsOpen (PParabolic.euclideanBall d.radius ×ˢ Ioi d.bottom)
    exact (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hERange (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      0 ≤ PE z ∧ PE z ≤ (d.height : EReal) := by
    simpa only [PE,PParabolic.Capacity.reducedContinuation] using
      (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).2.2.2.1 ⟨z,hz⟩
  have hPcast (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      ((P z : ℝ) : EReal) = PE z := by
    dsimp [P]
    apply EReal.coe_toReal
    · exact ne_top_of_le_ne_top (EReal.coe_ne_top d.height) (hERange z hz).2
    · exact ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hERange z hz).1)
  have hPbounds (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      0 ≤ P z ∧ P z ≤ d.height := by
    constructor
    · apply EReal.coe_le_coe_iff.mp
      rw [hPcast z hz]
      exact hERange z hz |>.1
    · apply EReal.coe_le_coe_iff.mp
      rw [hPcast z hz]
      exact hERange z hz |>.2
  have hweak : PParabolic.IsWeakSupersolution p Ω P :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Ω hΩ P).mpr ⟨H,hRawLimit⟩
  have hred : ∀ z : PParabolic.Analysis.Comparison.continuationCylinder d.radius d.bottom,
      PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z.val =
        (P z.val : EReal) := by
    intro z
    exact (hPcast z.val z.property).symm
  have hoffEquation : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
      tsupport φ.val ⊆ Ω \ tsupport (PParabolic.Capacity.obstacle d) →
      (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val y) = 0 := by
    intro φ hφ
    let O : Set (PParabolic.Space n × ℝ) := (tsupport φ.val)ᶜ
    have hOopen : IsOpen O := (isClosed_tsupport φ.val).isOpen_compl
    have hKnot : ∀ y ∈ d.compactSet, y ∉ tsupport φ.val := by
      intro y hyK hyφ
      have hySource : y ∈ tsupport (PParabolic.Capacity.obstacle d) := by
        rw [PParabolic.Capacity.Internal.Capacity.tsupport_obstacle_eq_compactSet]
        exact hyK
      exact (hφ hyφ).2 hySource
    have hKO : d.compactSet ⊆ O := by
      intro y hyK
      exact hKnot y hyK
    have hSequenceWeakZero (j : ℕ) (hCutoffSupport : tsupport (h j) ⊆ O) :
        (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (Gseq j) φ.val y) = 0 := by
      let ψ : PParabolic.Space n × ℝ → ℝ := fun y => d.height * h j y
      have hψO : tsupport ψ ⊆ O := by
        intro y hy
        exact hCutoffSupport (tsupport_mul_subset_right hy)
      let V : Set (PParabolic.Space n × ℝ) := Ω \ tsupport ψ
      have hVopen : IsOpen V := hΩ.inter (isClosed_tsupport ψ).isOpen_compl
      have hVΩ : V ⊆ Ω := fun _ hy => hy.1
      have hφV : tsupport φ.val ⊆ V := by
        intro y hy
        refine ⟨φ.property.2.2 hy,?_⟩
        intro hyψ
        exact (hψO hyψ) hy
      let φV : PParabolic.Analysis.smoothTestSubmodule V :=
        ⟨φ.val,φ.property.1,φ.property.2.1,hφV⟩
      obtain ⟨huV,Joff,hJoff,hzero⟩ := hOff j
      have hGΩ := (hRaw j).1.coherent
      have hGV : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V (U j) (Gseq j) := by
        refine ⟨hGΩ.1.mono_measure (Measure.restrict_mono hVΩ le_rfl),?_⟩
        intro D hD a b hab hDc hbox
        exact hGΩ.2 D hD a b hab hDc (hbox.trans hVΩ)
      have hPair := PParabolic.Capacity.Internal.Capacity.weakPairing_eq_of_coherent_spatial_gradients p V
        hVopen (U j) huV (Gseq j) Joff hGV hJoff φV
      have hzeroV (y : PParabolic.Space n × ℝ) (hy : y ∉ V) :
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (Gseq j) φ.val y = 0 :=
        PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p (U j) (Gseq j)
          φ.val (fun hm => hy (hφV hm))
      have hzeroΩ (y : PParabolic.Space n × ℝ) (hy : y ∉ Ω) :
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (Gseq j) φ.val y = 0 :=
        PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p (U j) (Gseq j)
          φ.val (fun hm => hy (φ.property.2.2 hm))
      have hdomain :
          (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (Gseq j) φ.val y) =
            ∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (Gseq j) φ.val y := by
        calc
          _ = ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (Gseq j) φ.val y :=
            setIntegral_eq_integral_of_forall_compl_eq_zero hzeroΩ
          _ = _ :=
            (setIntegral_eq_integral_of_forall_compl_eq_zero hzeroV).symm
      calc
        (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (Gseq j) φ.val y) =
            ∫ y in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (Gseq j) φ.val y := hdomain
        _ = 0 := hPair.trans (hzero φV)
    have hSequenceMeasureEventuallyZero :
        (fun j => ∫ z : Ω, φ.val z.val ∂(ν j)) =ᶠ[atTop] fun _ => 0 := by
      filter_upwards [hevent O hOopen hKO] with j hCutoffSupport
      have hzero := hSequenceWeakZero j hCutoffSupport
      rw [← (hνrep j φ).2.2]
      exact hzero
    have hSequenceMeasureTendstoZero :
        Tendsto (fun j => ∫ z : Ω, φ.val z.val ∂(ν j)) atTop (𝓝 0) :=
      Tendsto.congr' hSequenceMeasureEventuallyZero.symm tendsto_const_nhds
    have hLimitMeasureIntegralZero : (∫ z : Ω, φ.val z.val ∂μ) = 0 :=
      tendsto_nhds_unique (hTestLimit φ) hSequenceMeasureTendstoZero
    have hrep :
        (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val y) =
          ∫ y : Ω, φ.val y.val ∂μ := by
      simpa [Ω,P,PE] using (hμrep φ).2.2
    rw [hLimitMeasureIntegralZero] at hrep
    exact hrep
  have hoff : ∃ J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω P J ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        tsupport φ.val ⊆ Ω \ tsupport (PParabolic.Capacity.obstacle d) →
        (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P J φ.val y) = 0 :=
    ⟨H,hRawLimit.1.coherent,hoffEquation⟩
  obtain ⟨μcanon,hμcanon,hμcanonUnique⟩ :=
    PParabolic.existsUnique_rieszMeasure p Ω hΩ P hweak
  obtain ⟨μsource,hμsource,_hsourceUnique⟩ :=
    PParabolic.Capacity.Internal.Capacity.existsUnique_reduction_rieszMeasure_supported
      (p := p) (hn := hn) d.radius d.bottom (PParabolic.Capacity.obstacle d) P hred hweak hoff
  have hμLimitGood : IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      ∃ J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω P J ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P J φ.val)
            (volume.restrict Ω) ∧
          (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P J φ.val y) =
            ∫ y : Ω, φ.val y.val ∂μ := by
    exact ⟨hμloc,hμreg,H,hRawLimit.1.coherent,
      fun φ => ⟨(hμrep φ).1,(hμrep φ).2.2⟩⟩
  have hμsourceGood : IsLocallyFiniteMeasure μsource ∧ Measure.Regular μsource ∧
      ∃ J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω P J ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P J φ.val)
            (volume.restrict Ω) ∧
          (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P J φ.val y) =
            ∫ y : Ω, φ.val y.val ∂μsource := by
    exact ⟨hμsource.1,hμsource.2.1,hμsource.2.2.1⟩
  have hsourceCanon := hμcanonUnique μsource hμsourceGood
  have hlimitCanon := hμcanonUnique μ hμLimitGood
  have hμEq : μsource = μ := hsourceCanon.trans hlimitCanon.symm
  have hTestLimitSource : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
      Tendsto (fun j => ∫ z : Ω, φ.val z.val ∂(ν j)) atTop
        (𝓝 (∫ z : Ω, φ.val z.val ∂μsource)) := by
    intro φ
    rw [hμEq]
    exact hTestLimit φ
  rcases hμsource.2.2.1 with ⟨Gsource,hGsource,hμsourceRep⟩
  have hsourceSupport : μsource.support ⊆
      {z : Ω | z.val ∈ d.compactSet} := by
    change μsource.support ⊆
      {z : PParabolic.Analysis.Comparison.continuationCylinder d.radius d.bottom | z.val ∈ d.compactSet}
    simpa only [PParabolic.Capacity.Internal.Capacity.tsupport_obstacle_eq_compactSet] using hμsource.2.2.2
  refine ⟨μsource,hμsource.1,hμsource.2.1,H,hRawLimit,
    (fun z hz => hPbounds z hz),hoffEquation,
    ⟨Gsource,hGsource,hμsourceRep⟩,hsourceSupport,
    U,Gseq,ν,hRaw,?_,hTestLimitSource⟩
  intro j φ
  exact hνrep j φ

end Wiener.Necessity
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal ContDiff

/-- A common compact carrier supports uniformly bounded Riesz source mass for
all the actual smooth-cutoff potentials. The measure in the conclusion is the
unique weak Riesz measure of that same potential. -/
private theorem compactPotential_uniform_outer_source_mass {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    ∃ (_h : ℕ → PParabolic.Space n × ℝ → ℝ) (S : Set (PParabolic.Space n × ℝ))
      (U : ℕ → PParabolic.Space n × ℝ → ℝ) (B : ℝ),
      IsCompact S ∧ S ⊆ PParabolic.Capacity.continuation d ∧ 0 ≤ B ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (_h j) ∧ HasCompactSupport (_h j) ∧
        tsupport (_h j) ⊆ S ∧ d.compactSet ⊆ interior {z | _h j z = 1} ∧
        ∀ z, 0 ≤ _h j z ∧ _h j z ≤ 1) ∧
      (∀ j z, z ∈ PParabolic.Capacity.continuation d →
        PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation d)
          (fun y => d.height * _h j y) z = (U j z : EReal)) ∧
      (∀ j, ∃! μ : Measure (PParabolic.Capacity.continuation d),
        IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
            (PParabolic.Capacity.continuation d) (U j) G ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) G φ.val)
              (volume.restrict (PParabolic.Capacity.continuation d)) ∧
            (∫ z in PParabolic.Capacity.continuation d,
              PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) G φ.val z) =
              ∫ z : PParabolic.Capacity.continuation d, φ.val z.val ∂μ) ∧
          (∫⁻ z in S, ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume) ≤ ENNReal.ofReal B) ∧
        μ (Subtype.val ⁻¹' S) ≤ ENNReal.ofReal B) := by
  classical
  obtain ⟨_h,S,U,hS,hSΩ,hh,hanti,hevent,hUdata,hmono,hBalLe⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_smooth_cutoff_family hn p hp d
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.continuation d
  have hΩ : IsOpen Ω := by
    change IsOpen (PParabolic.euclideanBall d.radius ×ˢ Ioi d.bottom)
    exact (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  obtain ⟨B,hB,hMass⟩ :=
    PParabolic.IsWeakSupersolutionWith.Internal.uniform_original_gradient_energy_and_source_mass_compact
      (p := p) hΩ d.height hS hSΩ
  have hOne (j : ℕ) :
      ∃! μ : Measure Ω,
        IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω (U j) G ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) G φ.val)
              (volume.restrict Ω) ∧
            (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) G φ.val z) =
              ∫ z : Ω, φ.val z.val ∂μ) ∧
          (∫⁻ z in S, ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume) ≤ ENNReal.ofReal B) ∧
        μ (Subtype.val ⁻¹' S) ≤ ENNReal.ofReal B := by
    have hWeak := (hUdata j).2.1
    obtain ⟨G,hRaw⟩ :=
      (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Ω hΩ (U j)).mp hWeak
    have h0 : ∀ᵐ z ∂volume.restrict Ω, 0 ≤ U j z := by
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
      exact (hUdata j).2.2.1 z hz |>.1
    have hUpper : ∀ᵐ z ∂volume.restrict Ω, U j z ≤ d.height := by
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
      exact (hUdata j).2.2.1 z hz |>.2.1
    obtain ⟨hEnergy,μ₀,hμloc,hμreg,hrep,hbound⟩ := hMass hRaw h0 hUpper
    obtain ⟨μ,hμprop,hμuniq⟩ :=
      PParabolic.existsUnique_rieszMeasure p Ω hΩ (U j) hWeak
    have hμ₀propBasic : IsLocallyFiniteMeasure μ₀ ∧ Measure.Regular μ₀ ∧
        ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω (U j) H ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) H φ.val)
              (volume.restrict Ω) ∧
            (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) H φ.val z) =
              ∫ z : Ω, φ.val z.val ∂μ₀ := by
      exact ⟨hμloc,hμreg,⟨G,hRaw.1.hasCoherentSpatialGradient,
        fun φ => ⟨((PParabolic.IsWeakSupersolutionWith.Internal.exists_measure_original_gradient (hu := hRaw) hΩ)).1 φ,hrep φ⟩⟩⟩
    have hEq : μ₀ = μ := hμuniq μ₀ hμ₀propBasic
    have hrepCanonical (φ : PParabolic.Analysis.smoothTestSubmodule Ω) :
        (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) G φ.val z) =
          ∫ z : Ω, φ.val z.val ∂μ := by
      rw [← hEq]
      exact hrep φ
    refine ⟨μ, ⟨hμprop.1,hμprop.2.1,
      ⟨⟨G,hRaw.1.hasCoherentSpatialGradient,fun φ =>
        ⟨((PParabolic.IsWeakSupersolutionWith.Internal.exists_measure_original_gradient (hu := hRaw) hΩ)).1 φ,hrepCanonical φ⟩,hEnergy⟩,
        ?_⟩⟩, ?_⟩
    · rw [← hEq]
      exact hbound
    · intro ν hν
      obtain ⟨Gν,hGν,hrepν,_henergyν⟩ := hν.2.2.1
      have hνprop : IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
          ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω (U j) H ∧
            ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
              Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) H φ.val)
                (volume.restrict Ω) ∧
              (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) H φ.val z) =
                ∫ z : Ω, φ.val z.val ∂ν := ⟨hν.1,hν.2.1,⟨Gν,hGν,hrepν⟩⟩
      exact hμuniq ν hνprop
  refine ⟨_h,S,U,B,hS,hSΩ,hB,hh,fun j z hz => (hUdata j).2.2.2.2.2.1 z hz,?_⟩
  intro j
  exact hOne j


private theorem compactPotential_superparabolic_congr_on {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {v w : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v) (he : EqOn v w U) :
    PParabolic.IsSuperparabolic p U w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    apply LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hv.1 z hz) hz
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact he hy
  · intro z hz
    rw [← he hz]
    exact hv.2.1 z hz
  · apply hv.2.2.1.trans
    apply closure_mono
    rintro z ⟨hz,hfinite⟩
    exact ⟨hz,(he hz ▸ hfinite)⟩
  · intro a b s t hab hst hcl h hc hp hbd z hz
    rw [← he (hcl (subset_closure hz))]
    apply hv.2.2.2 a b s t hab hst hcl h hc hp _ z hz
    intro y hy
    rw [he (hcl (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box a b s t hst hy))]
    exact hbd y hy

private theorem compactPotential_superparabolic_restrict_open {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v) (hV : IsOpen V) (hVU : V ⊆ U) :
    PParabolic.IsSuperparabolic p V v := by
  refine ⟨hv.1.mono hVU, fun z hz => hv.2.1 z (hVU hz), ?_, ?_⟩
  · intro z hz
    apply mem_closure_iff.mpr
    intro N hN hzN
    obtain ⟨y,hyNG⟩ := mem_closure_iff.mp (hv.2.2.1 (hVU hz))
      (N ∩ V) (hN.inter hV) ⟨hzN,hz⟩
    exact ⟨y,⟨hyNG.1.1,⟨hyNG.1.2,hyNG.2.2⟩⟩⟩
  · intro a b s t hab hst hbox h hc hp hbd z hz
    exact hv.2.2.2 a b s t hab hst (hbox.trans hVU) h hc hp hbd z hz

/-- The cutoff family is pointwise nonincreasing by open-set comparison for
the actual compact potentials. -/
private theorem compactPotential_cutoff_order_by_ext_comparison {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    ∃ (_h : ℕ → PParabolic.Space n × ℝ → ℝ) (S : Set (PParabolic.Space n × ℝ))
      (U : ℕ → PParabolic.Space n × ℝ → ℝ),
      IsCompact S ∧ S ⊆ PParabolic.Capacity.continuation d ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (_h j) ∧ HasCompactSupport (_h j) ∧
        tsupport (_h j) ⊆ S ∧ d.compactSet ⊆ interior {z | _h j z = 1} ∧
        ∀ z, 0 ≤ _h j z ∧ _h j z ≤ 1) ∧
      (∀ j z, z ∈ PParabolic.Capacity.continuation d →
        PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation d)
          (fun y => d.height * _h j y) z = (U j z : EReal)) ∧
      ∀ j z, z ∈ PParabolic.Capacity.continuation d → U (j+1) z ≤ U j z := by
  classical
  obtain ⟨h,S,U,hS,hSΩ,hh,hanti,hevent,hUdata,_hmono,_hBalLe⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_smooth_cutoff_family hn p hp d
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.continuation d
  let C : Set (PParabolic.Space n × ℝ) := closure (PParabolic.euclideanBall d.radius) ×ˢ Ici d.bottom
  have hΩ : IsOpen Ω := by
    change IsOpen (PParabolic.euclideanBall d.radius ×ˢ Ioi d.bottom)
    exact (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hCclosed : IsClosed C := isClosed_closure.prod isClosed_Ici
  have hClosureΩ : closure Ω = C := by
    change closure (PParabolic.euclideanBall d.radius ×ˢ Ioi d.bottom) = C
    rw [closure_prod_eq, closure_Ioi]
  have hΩsubC : Ω ⊆ C := by
    intro z hz
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ d.bottom < z.2 at hz
    exact ⟨subset_closure hz.1,hz.2.le⟩
  have hψsmooth (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : PParabolic.Space n × ℝ => d.height * h j z) :=
    contDiff_const.mul (hh j).1
  have hψcont (j : ℕ) : Continuous (fun z : PParabolic.Space n × ℝ => d.height * h j z) :=
    (hψsmooth j).continuous
  have hψsupport (j : ℕ) : tsupport (fun z : PParabolic.Space n × ℝ => d.height * h j z) ⊆ S := by
    intro z hz
    exact (hh j).2.2.1 (tsupport_mul_subset_right hz)
  have hψcompact (j : ℕ) : HasCompactSupport
      (fun z : PParabolic.Space n × ℝ => d.height * h j z) := by
    apply HasCompactSupport.of_support_subset_isCompact hS
    intro z hz
    exact hψsupport j (subset_tsupport (f := fun z : PParabolic.Space n × ℝ => d.height * h j z) hz)
  have hψΩ (j : ℕ) : tsupport (fun z : PParabolic.Space n × ℝ => d.height * h j z) ⊆ Ω :=
    (hψsupport j).trans hSΩ
  have hψrange (j : ℕ) (z : PParabolic.Space n × ℝ) :
      0 ≤ d.height * h j z ∧ d.height * h j z ≤ d.height := by
    constructor
    · exact mul_nonneg d.height_pos.le ((hh j).2.2.2.2 z).1
    · calc
        d.height * h j z ≤ d.height * 1 :=
          mul_le_mul_of_nonneg_left ((hh j).2.2.2.2 z).2 d.height_pos.le
        _ = d.height := by ring
  have hCtor (j : ℕ) :
      ∃ V : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn V C ∧
        (∀ x ∈ closure (PParabolic.euclideanBall d.radius), V (x,d.bottom) = 0) ∧
        (∀ x ∈ frontier (PParabolic.euclideanBall d.radius), ∀ t, d.bottom ≤ t → V (x,t) = 0) ∧
        PParabolic.IsWeakSolution p
          (Ω ∩ {z | d.height * h j z < V z}) V ∧
        (∀ z ∈ Ω,
          PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω
            (fun y => d.height * h j y) z = (V z : EReal)) := by
    obtain ⟨V,hCont,_hWeak,hBounds,hBottom,hLateral,_hTrace,_hContact,_hOff,
      _hSuper,_hLeast,hReduce,_hStrip,_hDecay⟩ :=
      PParabolic.Obstacle.Internal.Comparison.continuous_continuation_obstacle_source (n := n) hn p hp
        d.radius d.bottom d.height d.radius_pos d.height_pos.le
        (fun z => d.height * h j z) (hψcont j) (hψcompact j) (hψΩ j)
        (hψrange j)
    exact ⟨V,hCont,hBottom,hLateral,_hContact,
      fun z hz => (hReduce z hz).1⟩
  choose V hVcont hVbottom hVlateral hVcontact hVreduce using hCtor
  have hId (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) : U j z = V j z := by
    have hUred := (hUdata j).2.2.2.2.2.1 z hz
    have hVred := hVreduce j z hz
    exact EReal.coe_injective (hUred.symm.trans hVred)
  have hIdClosure (j : ℕ) (ζ : PParabolic.Space n × ℝ) (hζC : ζ ∈ C)
      (hζcl : ζ ∈ closure Ω) : U j ζ = V j ζ := by
    have hUcontAt : ContinuousWithinAt (U j) C ζ := (hUdata j).1.continuousWithinAt hζC
    have hVcontAt : ContinuousWithinAt (V j) C ζ := (hVcont j).continuousWithinAt hζC
    have hUΩ : ContinuousWithinAt (U j) Ω ζ := hUcontAt.mono hΩsubC
    have hVΩ : ContinuousWithinAt (V j) Ω ζ := hVcontAt.mono hΩsubC
    have hEq : (fun y => U j y) =ᶠ[𝓝[Ω] ζ] fun y => V j y := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hId j y hy
    have hne : NeBot (𝓝[Ω] ζ) := mem_closure_iff_nhdsWithin_neBot.mp hζcl
    exact tendsto_nhds_unique hUΩ (hVΩ.congr' hEq.symm)
  have hBoundaries (j : ℕ) :
      (∀ x ∈ closure (PParabolic.euclideanBall d.radius), U j (x,d.bottom) = 0) ∧
      (∀ x ∈ frontier (PParabolic.euclideanBall d.radius), ∀ t, d.bottom ≤ t → U j (x,t) = 0) := by
    refine ⟨?_,?_⟩
    · intro x hx
      have hp : (x,d.bottom) ∈ C := ⟨hx,show d.bottom ≤ d.bottom from le_rfl⟩
      have hcl : (x,d.bottom) ∈ closure Ω := by rw [hClosureΩ]; exact hp
      rw [hIdClosure j (x,d.bottom) hp hcl]
      exact hVbottom j x hx
    · intro x hx t ht
      have hp : (x,t) ∈ C := ⟨frontier_subset_closure hx,ht⟩
      have hcl : (x,t) ∈ closure Ω := by rw [hClosureΩ]; exact hp
      rw [hIdClosure j (x,t) hp hcl]
      exact hVlateral j x hx t ht
  have hPairStep (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      U (j+1) z ≤ U j z := by
    let T : ℝ := z.2 + 1
    let G : Set (PParabolic.Space n × ℝ) :=
      Ω ∩ {y | U j y < U (j+1) y} ∩ {y | y.2 < T}
    have hGΩ : G ⊆ Ω := fun y hy => hy.1.1
    have hGopen : IsOpen G := by
      have hcontj : ContinuousOn (fun y => U (j+1) y - U j y) Ω :=
        ((hUdata (j+1)).1.sub (hUdata j).1).mono hΩsubC
      have hstrict : IsOpen (Ω ∩ {y | 0 < U (j+1) y - U j y}) :=
        hcontj.isOpen_inter_preimage hΩ isOpen_Ioi
      have htime : IsOpen ({y | y.2 < T} : Set (PParabolic.Space n × ℝ)) := by
        exact isOpen_lt continuous_snd continuous_const
      change IsOpen (Ω ∩ {y | U j y < U (j+1) y} ∩ {y | y.2 < T})
      simpa only [sub_pos] using hstrict.inter htime
    have hGbounded : Bornology.IsBounded G := by
      apply ((PParabolic.Analysis.isBounded_euclideanBall d.radius).prod (Metric.isBounded_Ioo d.bottom T)).subset
      intro y hy
      rcases hy with ⟨⟨hyΩ, _hstrict⟩, htime⟩
      change y.1 ∈ PParabolic.euclideanBall d.radius ∧ d.bottom < y.2 at hyΩ
      exact ⟨hyΩ.1,hyΩ.2,by dsimp [T] at htime; linarith⟩
    have hGsubsetC : G ⊆ C := hGΩ.trans hΩsubC
    have hGcontact : G ⊆ Ω ∩ {y | d.height * h (j+1) y < V (j+1) y} := by
      intro y hy
      have hstrict : U j y < U (j+1) y := hy.1.2
      have hOldObs : d.height * h j y ≤ U j y :=
        (hUdata j).2.2.1 y hy.1.1 |>.2.2
      have hStepObs : d.height * h (j+1) y ≤ d.height * h j y :=
        mul_le_mul_of_nonneg_left (hanti y (Nat.le_succ j)) d.height_pos.le
      have hUeq := hId (j+1) y hy.1.1
      refine ⟨hy.1.1,?_⟩
      change d.height * h (j+1) y < V (j+1) y
      calc
        d.height * h (j+1) y ≤ d.height * h j y := hStepObs
        _ ≤ U j y := hOldObs
        _ < U (j+1) y := hstrict
        _ = V (j+1) y := hUeq
    have hContactP (k : ℕ) : PParabolic.IsPParabolic p
        (Ω ∩ {y | d.height * h k y < V k y}) (V k) := by
      refine ⟨(hVcont k).mono ((inter_subset_left : Ω ∩ _ ⊆ Ω).trans hΩsubC), hVcontact k⟩
    have hVparaG : PParabolic.IsPParabolic p G (V (j+1)) :=
      PParabolic.Supersolutions.Internal.Comparison.pParabolic_restrict_open p _ G hGcontact (V (j+1))
        (hContactP (j+1))
    have hNegWeak : PParabolic.IsWeakSupersolution p G (fun y => -V (j+1) y) := by
      obtain ⟨g,hg⟩ := PParabolic.Equation.Internal.Comparison.openSolution_neg_exists_raw hVparaG.2
      exact (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p G hGopen
        (fun y => -V (j+1) y)).mpr ⟨g,hg⟩
    have hLowerNeg : ∀ y ∈ G, ∃ N : Set (PParabolic.Space n × ℝ), N ∈ 𝓝 y ∧
        ∃ m : ℝ, ∀ᵐ q ∂(volume.restrict G).restrict N, m ≤ -V (j+1) q := by
      intro y hy
      refine ⟨univ,univ_mem,-d.height,?_⟩
      have hAEG : ∀ᵐ q ∂volume.restrict G, q ∈ G :=
        ae_restrict_mem hGopen.measurableSet
      have hAE : ∀ᵐ q ∂(volume.restrict G).restrict univ, q ∈ G := by
        simpa only [Measure.restrict_univ] using hAEG
      filter_upwards [hAE] with q hq
      have hupper := (hUdata (j+1)).2.2.1 q (hGΩ hq) |>.2.1
      have hupperV : V (j+1) q ≤ d.height := by
        rw [← hId (j+1) q (hGΩ hq)]
        exact hupper
      exact neg_le_neg hupperV
    obtain ⟨NegVcan,hNegVcan,hNegVsuper⟩ :=
      PParabolic.IsWeakSupersolution.isSuperparabolic_essLiminf hn p G hGopen
        (fun y => -V (j+1) y) hNegWeak hLowerNeg
    have hNegEq : EqOn NegVcan (fun y => -(U (j+1) y : EReal)) G := by
      intro y hy
      have hyΩ := hGΩ hy
      have hAt : ContinuousAt (fun q => -V (j+1) q) y := by
        exact (hVcont (j+1) y (hGsubsetC hy)).neg.continuousAt
          (mem_of_superset (hGopen.mem_nhds hy) hGsubsetC)
      calc
        NegVcan y = PParabolic.essLiminf G
            (fun q => -V (j+1) q) ⟨y,hy⟩ := hNegVcan ⟨y,hy⟩
        _ = -(V (j+1) y : EReal) :=
          PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt
            G hGopen (fun q => -V (j+1) q) ⟨y,hy⟩ hAt
        _ = -(U (j+1) y : EReal) := by rw [← hId (j+1) y hyΩ]
    have hSub : PParabolic.IsSubparabolic p G
        (fun y => (U (j+1) y : EReal)) := by
      change PParabolic.IsSuperparabolic p G (fun y => -(U (j+1) y : EReal))
      apply compactPotential_superparabolic_congr_on hNegVsuper
      intro y hy
      exact hNegEq hy
    have hSuper : PParabolic.IsSuperparabolic p G (fun y => (U j y : EReal)) :=
      compactPotential_superparabolic_restrict_open (hUdata j).2.2.2.1
        hGopen hGΩ
    have hBoundary (ζ : PParabolic.Space n × ℝ) (hζ : ζ ∈ frontier G) (hζT : ζ.2 < T) :
        ⊥ < Filter.liminf (fun y => (U j y : EReal)) (𝓝[G] ζ) ∧
        Filter.limsup (fun y => (U (j+1) y : EReal)) (𝓝[G] ζ) < ⊤ ∧
        Filter.limsup (fun y => (U (j+1) y : EReal)) (𝓝[G] ζ) ≤
          Filter.liminf (fun y => (U j y : EReal)) (𝓝[G] ζ) := by
      have hζC : ζ ∈ C := closure_minimal hGsubsetC hCclosed hζ.1
      have hWupper : UpperSemicontinuousOn (fun y => (U (j+1) y : EReal)) C :=
        (continuous_coe_real_ereal.comp_continuousOn (hUdata (j+1)).1).upperSemicontinuousOn
      have hVlower : LowerSemicontinuousOn (fun y => (U j y : EReal)) C :=
        (continuous_coe_real_ereal.comp_continuousOn (hUdata j).1).lowerSemicontinuousOn
      have hWlim : Filter.limsup (fun y => (U (j+1) y : EReal)) (𝓝[G] ζ) ≤
          (U (j+1) ζ : EReal) :=
        upperSemicontinuousWithinAt_iff_limsup_le.mp
          ((hWupper ζ hζC).mono hGsubsetC)
      have hVlim : (U j ζ : EReal) ≤
          Filter.liminf (fun y => (U j y : EReal)) (𝓝[G] ζ) :=
        lowerSemicontinuousWithinAt_iff_le_liminf.mp
          ((hVlower ζ hζC).mono hGsubsetC)
      have hNonneg : (0 : EReal) ≤
          Filter.liminf (fun y => (U j y : EReal)) (𝓝[G] ζ) := by
        apply Filter.le_liminf_of_le (by isBoundedDefault)
        filter_upwards [eventually_mem_nhdsWithin] with y hy
        exact EReal.coe_le_coe_iff.mpr ((hUdata j).2.2.1 y (hGΩ hy)).1
      have hFinite : Filter.limsup (fun y => (U (j+1) y : EReal)) (𝓝[G] ζ) < ⊤ :=
        hWlim.trans_lt (EReal.coe_lt_top _)
      have hOrder : Filter.limsup (fun y => (U (j+1) y : EReal)) (𝓝[G] ζ) ≤
          Filter.liminf (fun y => (U j y : EReal)) (𝓝[G] ζ) := by
        by_cases hζΩ : ζ ∈ Ω
        · have hζnotG : ζ ∉ G := by
            have hfront := hζ
            rw [hGopen.frontier_eq] at hfront
            exact hfront.2
          have hnotStrict : ¬ U j ζ < U (j+1) ζ := by
            intro hstrict
            apply hζnotG
            refine ⟨⟨hζΩ,hstrict⟩,?_⟩
            exact hζT
          exact hWlim.trans (EReal.coe_le_coe_iff.mpr (le_of_not_gt hnotStrict) |>.trans hVlim)
        · have htime : ζ.2 = d.bottom ∨ d.bottom < ζ.2 := by
            rcases hζC with ⟨hx,ht⟩
            by_cases hEq : ζ.2 = d.bottom
            · exact Or.inl hEq
            · exact Or.inr (lt_of_le_of_ne ht (Ne.symm hEq))
          have hBothZero : U (j+1) ζ = 0 ∧ U j ζ = 0 := by
            rcases htime with hEq | ht
            · have hpair : ζ = (ζ.1,d.bottom) := Prod.ext rfl hEq
              rw [hpair]
              exact ⟨(hBoundaries (j+1)).1 _ hζC.1,(hBoundaries j).1 _ hζC.1⟩
            · have hxball : ζ.1 ∉ PParabolic.euclideanBall d.radius := by
                intro hx
                exact hζΩ ⟨hx,ht⟩
              have hxfront : ζ.1 ∈ frontier (PParabolic.euclideanBall d.radius) := by
                rw [(PParabolic.Analysis.isOpen_euclideanBall (n := n) d.radius).frontier_eq]
                exact ⟨hζC.1,hxball⟩
              exact ⟨(hBoundaries (j+1)).2 ζ.1 hxfront ζ.2 hζC.2,
                (hBoundaries j).2 ζ.1 hxfront ζ.2 hζC.2⟩
          rw [hBothZero.1] at hWlim
          rw [hBothZero.2] at hVlim
          exact hWlim.trans hVlim
      exact ⟨(EReal.bot_lt_coe 0).trans_le hNonneg,hFinite,hOrder⟩
    have hCompared := PParabolic.Dirichlet.Internal.Comparison.open_set_superparabolic_comparison_source hn p hp
      G hGopen hGbounded (fun y => (U j y : EReal))
      (fun y => (U (j+1) y : EReal)) hSuper hSub T hBoundary
    by_cases hstrict : U j z < U (j+1) z
    · have hzG : z ∈ G := ⟨⟨hz,hstrict⟩,by dsimp [T]; linarith⟩
      exact EReal.coe_le_coe_iff.mp (hCompared z hzG (by dsimp [T]; linarith))
    · exact le_of_not_gt hstrict
  exact ⟨h,S,U,hS,hSΩ,hh,fun j z hz => (hUdata j).2.2.2.2.2.1 z hz,hPairStep⟩

end Wiener.Necessity
