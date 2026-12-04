/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Limits.CapacityDomainNeighborhoods
public import PParabolic.Capacity.Infrastructure.Necessity.OuterObstacleLimitParent
import PParabolic.Boundary.Necessity.CapacityMonotonicityUse
public import PParabolic.Boundary.Necessity.RemovalBallPenaltyBoundsIdentified
public import PParabolic.Obstacle.Penalty.Necessity.ContinuousPenaltyRepresentativeUniqueness
import PParabolic.Capacity.Necessity.RemovalBallCompactOrderHeight
import PParabolic.Boundary.Necessity.PastRepresentativeOrder
import PParabolic.Boundary.Necessity.CanonicalRepresentativeUse
import PParabolic.Supersolutions.LocalRestriction
import PParabolic.Obstacle.Reduction.Necessity.RemovalSmoothingTimeEtaLimit
public import PParabolic.Capacity.WholeSpace.WholeSpacePenaltyLimit
import PParabolic.Boundary.Necessity.RemovalPenaltyLimitsUse
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.Capacity
open scoped Topology ENNReal ContDiff

/-- The added compact obstacle has decreasing compact neighborhoods whose
capacities and associated continuous potentials converge in the source ball. -/
private theorem removal_ball_added_capacity_outer_limit {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (d : PParabolic.CapacityDatum n)
    (tstar eta : ℝ) (heta : 0 < eta)
    (hFtime : ∀ z ∈ d.compactSet, z.2 ≤ tstar) :
    ∃ (Kj : ℕ → Set (PParabolic.Space n × ℝ)) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hKj : ∀ j, IsCompact (Kj j)) (hKjQ : ∀ j, Kj j ⊆ PParabolic.Capacity.cylinder d),
      (∀ j, d.compactSet ⊆ interior (Kj j)) ∧ Antitone Kj ∧
      (⋂ j, Kj j) = d.compactSet ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ tsupport (ψ j) ⊆ Kj j ∧
        (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ d.height) ∧ ∀ z ∈ d.compactSet, ψ j z = d.height) ∧
      IsCompact (Kj 0) ∧ Kj 0 ⊆ PParabolic.Capacity.continuation d ∧
      (∀ j, tsupport (ψ j) ⊆ Kj 0) ∧
      (∀ z, Antitone (fun j => ψ j z)) ∧
      (∀ O, IsOpen O → d.compactSet ⊆ O → ∀ᶠ j in atTop, tsupport (ψ j) ⊆ O) ∧
      (∀ᶠ j in atTop, ∀ z ∈ tsupport (ψ j), z.2 < tstar+eta) ∧
      (let dj : ℕ → PParabolic.CapacityDatum n := fun j =>
        {d with compactSet := Kj j, isCompact := hKj j, subset := hKjQ j}
       Tendsto (fun j => PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) (dj j)) atTop
        (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) d)) ∧
       Tendsto (fun j => (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) (dj j)).toReal) atTop
        (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) d).toReal)) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Capacity.continuation d),
        Tendsto (fun j => PParabolic.balayage p d.radius d.bottom (ψ j) z) atTop
          (𝓝 (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z))) ∧
      let Ω := PParabolic.Capacity.continuation d
      ∃ (U : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (ν : ℕ → Measure Ω) (μ : Measure Ω),
        (∀ j z, z ∈ Ω → PParabolic.balayage p d.radius d.bottom (ψ j) z = (U j z : EReal)) ∧
        (∀ j, PParabolic.IsWeakSupersolutionWith p Ω (U j) (G j)) ∧
        PParabolic.IsWeakSupersolutionWith p Ω
          (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) H ∧
        (∀ j, ∀ test : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) test.val) (volume.restrict Ω) ∧
          Integrable (fun z : Ω => test.val z.val) (ν j) ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) test.val z ∂volume.restrict Ω) =
            ∫ z : Ω, test.val z.val ∂ν j) ∧
        (∀ test : PParabolic.Analysis.smoothTestSubmodule Ω,
          Tendsto (fun j => ∫ z : Ω, test.val z.val ∂ν j) atTop
            (𝓝 (∫ z : Ω, test.val z.val ∂μ))) ∧
        IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∀ test : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) H test.val)
            (volume.restrict Ω) ∧
          Integrable (fun z : Ω => test.val z.val) μ ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) H test.val z
              ∂volume.restrict Ω) = ∫ z : Ω, test.val z.val ∂μ) ∧
        μ.support ⊆ {z : Ω | z.val ∈ d.compactSet} := by
  obtain ⟨Kj,ψ,hcompact,hint,hanti,hinter,hQ,hsmooth,hsupp,hbounds,hnear,
    hstep,hevent,hmeasure,hcapacity⟩ := PParabolic.Capacity.Internal.Necessity.compactCapacity_neighborhood_obstacles_limit hn p (Or.inr hp) d
  have hdec (z : PParabolic.Space n × ℝ) : Antitone (fun j => ψ j z) :=
    antitone_nat_of_succ_le (fun j => hstep j z)
  have hF (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ d.compactSet) : ψ j z = d.height := by
    obtain ⟨V,hV,hFV,hVone⟩ := hnear j
    exact hVone z (hFV hz)
  have hnear' (O : Set (PParabolic.Space n × ℝ)) (hO : IsOpen O) (hFO : d.compactSet ⊆ O) :
      ∀ᶠ j in atTop, tsupport (ψ j) ⊆ O := by
    obtain ⟨N,hN⟩ := hevent O hO hFO
    exact eventually_atTop.mpr ⟨N,hN⟩
  let O : Set (PParabolic.Space n × ℝ) := {z | z.2 < tstar+eta}
  have hO : IsOpen O := isOpen_lt continuous_snd continuous_const
  have hFO : d.compactSet ⊆ O := by
    intro z hz
    exact lt_of_le_of_lt (hFtime z hz) (by linarith)
  have htime : ∀ᶠ j in atTop, ∀ z ∈ tsupport (ψ j), z.2 < tstar+eta := by
    filter_upwards [hnear' O hO hFO] with j hj
    exact fun z hz => hj hz
  have hΩ : d.compactSet ⊆ PParabolic.Capacity.continuation d := by
    intro z hz
    have h := d.subset hz
    exact ⟨h.1,h.2.1⟩
  have hψ (j : ℕ) : Continuous (ψ j) ∧ HasCompactSupport (ψ j) ∧
      tsupport (ψ j) ⊆ PParabolic.Analysis.Comparison.continuationCylinder d.radius d.bottom ∧
      (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ d.height) ∧ ∀ z ∈ d.compactSet, ψ j z = d.height := by
    refine ⟨(hsmooth j).continuous, (hcompact j).of_isClosed_subset (isClosed_tsupport (ψ j)) (hsupp j), ?_, hbounds j, hF j⟩
    intro z hz
    have h := hQ j (hsupp j hz)
    exact ⟨h.1,h.2.1⟩
  have houter := PParabolic.Capacity.Internal.Necessity.outer_obstacle_limit_parent_source hn p (Or.inr hp) d.radius d.bottom d.height
    d.radius_pos d.height_pos d.compactSet d.isCompact hΩ ψ hψ hdec hnear'
  have hSΩ : Kj 0 ⊆ PParabolic.Capacity.continuation d := by
    intro z hz
    have h := hQ 0 hz
    exact ⟨h.1,h.2.1⟩
  have hψS (j : ℕ) : tsupport (ψ j) ⊆ Kj 0 :=
    (hsupp j).trans (hanti (Nat.zero_le j))
  obtain ⟨U,G,H,μ₀,ν,uSource,μ,hUbound,hU,hUweak,hrep,hweak,hsupport,
    hsource,hPweak,hμloc,hμreg,hμrep,hμsupp,hμeq,hmass,hmassK,hW,hWb,hid⟩ :=
    PParabolic.Capacity.Internal.Necessity.bounded_reduction_envelope_identifies_outer_limit_source hn p (Or.inr hp)
      d.radius d.bottom d.height d.radius_pos d.height_pos d.compactSet d.isCompact hΩ
      (Kj 0) (hcompact 0) hSΩ ψ (fun j => (hsmooth j).continuous) hψS hbounds hF hdec hnear'
  refine ⟨Kj,ψ,hcompact,hQ,hint,hanti,hinter,?_,hcompact 0,hSΩ,hψS,hdec,hnear',htime,hcapacity hcompact hQ,
    houter.2.2.1,U,G,H,ν,μ,hU,hUweak,hPweak,hrep,hweak,hμloc,hμreg,hμrep,hμsupp⟩
  intro j
  exact ⟨hsmooth j,hsupp j,hbounds j,hF j⟩
/-- Compatible outer approximations for the retained and added sets. -/
private theorem removal_ball_paired_capacity_outer_limit {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (d : PParabolic.CapacityDatum n)
    (F : Set (PParabolic.Space n × ℝ)) (hF : IsCompact F) (hFQ : F ⊆ PParabolic.Capacity.cylinder d)
    (tstar eta : ℝ) (heta : 0 < eta) (hFtime : ∀ z ∈ F, z.2 ≤ tstar) :
    ∃ (K : ℕ → Set (PParabolic.Space n × ℝ)) (ψ φ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hK : ∀ j, IsCompact (K j)) (hKQ : ∀ j, K j ⊆ PParabolic.Capacity.cylinder d),
      (∀ j, F ⊆ interior (K j)) ∧ Antitone K ∧ (⋂ j, K j) = F ∧
      (∃ S, IsCompact S ∧ S ⊆ PParabolic.Capacity.cylinder d ∧
        ∀ j, tsupport (ψ j) ⊆ S ∧ tsupport (φ j) ⊆ S) ∧
      (∀ z, Antitone (fun j => ψ j z)) ∧ (∀ z, Antitone (fun j => φ j z)) ∧
      (∀ j, ∀ z ∈ d.compactSet, ψ j z = d.height) ∧
      (∀ j, ∀ z ∈ F, φ j z = d.height) ∧
      (∀ j, Continuous (ψ j) ∧ HasCompactSupport (ψ j) ∧
        tsupport (ψ j) ⊆ PParabolic.Capacity.cylinder d ∧ (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ d.height)) ∧
      (∀ j, Continuous (φ j) ∧ tsupport (φ j) ⊆ K j ∧
        (∀ z, 0 ≤ φ j z ∧ φ j z ≤ d.height)) ∧
      (∀ᶠ j in atTop, ∀ z ∈ tsupport (φ j), z.2 < tstar+eta) ∧
      (let dF : PParabolic.CapacityDatum n := {d with compactSet := F, isCompact := hF, subset := hFQ}
       Tendsto (fun j => PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp)
        {d with compactSet := K j, isCompact := hK j, subset := hKQ j}) atTop
        (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dF)) ∧
       Tendsto (fun j => (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp)
        {d with compactSet := K j, isCompact := hK j, subset := hKQ j}).toReal) atTop
        (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dF).toReal)) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Capacity.continuation d),
        Tendsto (fun j => PParabolic.balayage p d.radius d.bottom (ψ j) z) atTop
          (𝓝 (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z))) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Capacity.continuation d),
        Tendsto (fun j => PParabolic.balayage p d.radius d.bottom (fun z => max (ψ j z) (φ j z)) z) atTop
          (𝓝 (PParabolic.balayage p d.radius d.bottom
            (PParabolic.Capacity.obstacle {d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ}) z))) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Capacity.continuation d),
        Tendsto (fun j => (PParabolic.balayage p d.radius d.bottom (ψ j) z).toReal) atTop
          (𝓝 (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal)) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Capacity.continuation d),
        Tendsto (fun j => (PParabolic.balayage p d.radius d.bottom (fun z => max (ψ j z) (φ j z)) z).toReal) atTop
          (𝓝 (PParabolic.balayage p d.radius d.bottom
            (PParabolic.Capacity.obstacle {d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ}) z).toReal)) ∧
      (∀ᵐ t ∂volume.restrict (Ioi d.bottom), ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall d.radius),
        Tendsto (fun j => (PParabolic.balayage p d.radius d.bottom (ψ j) (x,t)).toReal) atTop
          (𝓝 (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,t)).toReal)) ∧
      (∀ᵐ t ∂volume.restrict (Ioi d.bottom), ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall d.radius),
        Tendsto (fun j => (PParabolic.balayage p d.radius d.bottom (fun z => max (ψ j z) (φ j z)) (x,t)).toReal) atTop
          (𝓝 (PParabolic.balayage p d.radius d.bottom
            (PParabolic.Capacity.obstacle {d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ}) (x,t)).toReal)) := by
  let dF : PParabolic.CapacityDatum n := {d with compactSet := F, isCompact := hF, subset := hFQ}
  obtain ⟨M,hM⟩ := (d.isCompact.image continuous_snd).bddAbove
  have hEtime : ∀ z ∈ d.compactSet, z.2 ≤ M := fun z hz => hM ⟨z,hz,rfl⟩
  obtain ⟨KE,ψ,hKE,hKEQ,hintE,hantiE,hinterE,hψ,hCE,hCEQ,hψS,hdecE,hnearE,htimeE,hcapE,hlimE,hmeasE⟩ :=
    removal_ball_added_capacity_outer_limit hn p hp d M 1 (by norm_num) hEtime
  obtain ⟨K,φ,hK,hKQ,hintF,hantiF,hinterF,hφ,hCF,hCFQ,hφS,hdecF,hnearF,htimeF,hcapF,hlimF,hmeasF⟩ :=
    removal_ball_added_capacity_outer_limit hn p hp dF tstar eta heta hFtime
  let χ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => max (ψ j z) (φ j z)
  have hsup (j : ℕ) : tsupport (χ j) ⊆ tsupport (ψ j) ∪ tsupport (φ j) := by
    apply closure_minimal
    · exact (Function.support_max (ψ j) (φ j)).trans (union_subset_union subset_closure subset_closure)
    · exact (isClosed_tsupport (ψ j)).union (isClosed_tsupport (φ j))
  have hχ (j : ℕ) : Continuous (χ j) ∧ HasCompactSupport (χ j) ∧
      tsupport (χ j) ⊆ PParabolic.Analysis.Comparison.continuationCylinder d.radius d.bottom ∧
      (∀ z, 0 ≤ χ j z ∧ χ j z ≤ d.height) ∧ ∀ z ∈ d.compactSet ∪ F, χ j z = d.height := by
    refine ⟨(hψ j).1.continuous.max (hφ j).1.continuous, ?_, ?_, ?_, ?_⟩
    · exact ((hKE j).of_isClosed_subset (isClosed_tsupport _) (hψ j).2.1 |>.union
        ((hK j).of_isClosed_subset (isClosed_tsupport _) (hφ j).2.1)).of_isClosed_subset (isClosed_tsupport _) (hsup j)
    · intro z hz
      rcases hsup j hz with hz | hz
      · have h := hKEQ j ((hψ j).2.1 hz); exact ⟨h.1,h.2.1⟩
      · have h := hKQ j ((hφ j).2.1 hz); exact ⟨h.1,h.2.1⟩
    · intro z
      exact ⟨le_max_of_le_left ((hψ j).2.2.1 z).1,
        max_le ((hψ j).2.2.1 z).2 ((hφ j).2.2.1 z).2⟩
    · intro z hz
      rcases hz with hz | hz
      · have h := (hψ j).2.2.2 z hz
        dsimp [χ]; rw [h, max_eq_left ((hφ j).2.2.1 z).2]
      · have h := (hφ j).2.2.2 z hz
        dsimp [χ]; rw [h, max_eq_right ((hψ j).2.2.1 z).2]
  have hχdec (z : PParabolic.Space n × ℝ) : Antitone (fun j => χ j z) := by
    intro i j hij
    exact max_le_max (hdecE z hij) (hdecF z hij)
  have hχnear (O : Set (PParabolic.Space n × ℝ)) (hO : IsOpen O) (hEO : d.compactSet ∪ F ⊆ O) :
      ∀ᶠ j in atTop, tsupport (χ j) ⊆ O := by
    filter_upwards [hnearE O hO (subset_union_left.trans hEO),
      hnearF O hO (subset_union_right.trans hEO)] with j hψO hφO
    exact (hsup j).trans (union_subset hψO hφO)
  have hEΩ : d.compactSet ⊆ PParabolic.Capacity.continuation d := fun z hz => ⟨(d.subset hz).1,(d.subset hz).2.1⟩
  have hFΩ : F ⊆ PParabolic.Capacity.continuation d := fun z hz => ⟨(hFQ hz).1,(hFQ hz).2.1⟩
  have hχlim := PParabolic.Capacity.Internal.Necessity.outer_obstacle_limit_parent_source hn p (Or.inr hp) d.radius d.bottom d.height d.radius_pos d.height_pos
    (d.compactSet ∪ F) (d.isCompact.union hF) (union_subset hEΩ hFΩ) χ hχ hχdec hχnear
  have hcommon : ∃ S, IsCompact S ∧ S ⊆ PParabolic.Capacity.cylinder d ∧
      ∀ j, tsupport (ψ j) ⊆ S ∧ tsupport (φ j) ⊆ S := by
    refine ⟨KE 0 ∪ K 0, (hKE 0).union (hK 0), union_subset (hKEQ 0) (hKQ 0), ?_⟩
    intro j
    exact ⟨((hψ j).2.1.trans (hantiE (Nat.zero_le j))).trans subset_union_left,
      ((hφ j).2.1.trans (hantiF (Nat.zero_le j))).trans subset_union_right⟩
  let dU : PParabolic.CapacityDatum n := {d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ}
  have hfinite (q : PParabolic.CapacityDatum n) (z : PParabolic.Space n × ℝ) (hz : z ∈ PParabolic.Capacity.continuation q) :
      PParabolic.balayage p q.radius q.bottom (PParabolic.Capacity.obstacle q) z ≠ ⊤ ∧
      PParabolic.balayage p q.radius q.bottom (PParabolic.Capacity.obstacle q) z ≠ ⊥ := by
    have hr : 0 ≤ PParabolic.balayage p q.radius q.bottom (PParabolic.Capacity.obstacle q) z ∧
        PParabolic.balayage p q.radius q.bottom (PParabolic.Capacity.obstacle q) z ≤ (q.height : EReal) := by
      simpa only [PParabolic.Capacity.reducedContinuation] using (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p q).2.2.2.1 ⟨z,hz⟩
    exact ⟨ne_top_of_le_ne_top (EReal.coe_ne_top q.height) hr.2,
      by
        intro h
        have hf : (0 : EReal) ≤ ⊥ := h ▸ hr.1
        simp at hf⟩
  have hrealE : ∀ᵐ z ∂volume.restrict (PParabolic.Capacity.continuation d),
      Tendsto (fun j => (PParabolic.balayage p d.radius d.bottom (ψ j) z).toReal) atTop
        (𝓝 (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) := by
    filter_upwards [hlimE,ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi).measurableSet] with z hz hzΩ
    exact (EReal.tendsto_toReal (hfinite d z hzΩ).1 (hfinite d z hzΩ).2).comp hz
  have hrealU : ∀ᵐ z ∂volume.restrict (PParabolic.Capacity.continuation d),
      Tendsto (fun j => (PParabolic.balayage p d.radius d.bottom (χ j) z).toReal) atTop
        (𝓝 (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dU) z).toReal) := by
    filter_upwards [hχlim.2.2.1,ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi).measurableSet] with z hz hzΩ
    exact (EReal.tendsto_toReal (hfinite dU z hzΩ).1 (hfinite dU z hzΩ).2).comp hz
  have hsection {P : PParabolic.Space n × ℝ → Prop} (hP : ∀ᵐ z ∂volume.restrict (PParabolic.Capacity.continuation d), P z) :
      ∀ᵐ t ∂volume.restrict (Ioi d.bottom), ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall d.radius), P (x,t) := by
    have hp' : ∀ᵐ z ∂(volume.restrict (PParabolic.euclideanBall d.radius)).prod (volume.restrict (Ioi d.bottom)), P z := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hP
    have hs := Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := volume.restrict (Ioi d.bottom))
        (ν := volume.restrict (PParabolic.euclideanBall d.radius))).quasiMeasurePreserving.ae hp')
    simpa only [Prod.swap_prod_mk] using hs
  refine ⟨K,ψ,φ,hK,hKQ,hintF,hantiF,hinterF,hcommon,hdecE,hdecF,
    (fun j => (hψ j).2.2.2),(fun j => (hφ j).2.2.2),?_,?_,htimeF,hcapF,hlimE,?_,hrealE,hrealU,hsection hrealE,hsection hrealU⟩
  · intro j
    exact ⟨(hψ j).1.continuous, (hKE j).of_isClosed_subset (isClosed_tsupport _) (hψ j).2.1,
      (hψ j).2.1.trans (hKEQ j), (hψ j).2.2.1⟩
  · intro j
    exact ⟨(hφ j).1.continuous,(hφ j).2.1,(hφ j).2.2.1⟩
  · exact hχlim.2.2.1
/-- The added continuous obstacle has no more capacity than its containing
compact neighborhood, in the prescribed cylinder. -/
private theorem removal_ball_added_support_capacity_bound {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (d : PParabolic.CapacityDatum n)
    (φ : PParabolic.Space n × ℝ → ℝ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ d.compactSet) :
    let dφ : PParabolic.CapacityDatum n := {d with compactSet := tsupport φ, isCompact := hcφ, subset := hsφ.trans d.subset}
    PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dφ ≤ PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) d ∧
    (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dφ).toReal ≤ (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) d).toReal := by
  have h := (PParabolic.Boundary.Internal.Legacy.Necessity.necessity_capacity_monotonicity_use hn p (Or.inr hp) d (tsupport φ) hcφ hsφ).1
  have hfin : PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) d < ⊤ :=
    (PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization hn p (Or.inr hp) d).2.2.2.2.1
  exact ⟨h, ENNReal.toReal_mono (ne_of_lt hfin) h⟩
/-- Every future spatial section of a bounded compact-obstacle balayage is measurable. -/
private theorem removal_ball_obstacle_spatial_section_measurable {n : ℕ}
    (p : PParabolic.Exponent) (R b : ℝ) (hR : 0 < R)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : PParabolic.Analysis.Comparison.IsBalayageObstacle R b ψ)
    (t : ℝ) (ht : b < t) :
    AEStronglyMeasurable (fun x => (PParabolic.balayage p R b ψ (x,t)).toReal)
      (volume.restrict (PParabolic.euclideanBall R)) := by
  let E : PParabolic.Space n × ℝ → EReal := PParabolic.balayage p R b ψ
  have hE : LowerSemicontinuousOn E (PParabolic.Analysis.Comparison.continuationCylinder R b) :=
    PParabolic.Supersolutions.Internal.Comparison.pointwiseBalayage_lsc p R b hR ψ hψ
  let D := PParabolic.euclideanBall (n := n) R
  let f : D → PParabolic.Space n × ℝ := fun x => (x.val,t)
  have hf : Continuous f := continuous_subtype_val.prodMk continuous_const
  have hfm : MapsTo f univ (PParabolic.Analysis.Comparison.continuationCylinder R b) := by
    intro x _
    exact ⟨x.property,ht⟩
  have hls : LowerSemicontinuous (fun x : D => E (f x)) := by
    apply lowerSemicontinuousOn_univ_iff.mp
    exact hE.comp hf.continuousOn hfm
  let v : D → ℝ := fun x => (E (f x)).toReal
  have hv : Measurable v := hls.measurable.ereal_toReal
  let ext : PParabolic.Space n → ℝ := Function.extend (Subtype.val : D → PParabolic.Space n) v (fun _ => 0)
  have hext : Measurable ext :=
    (MeasurableEmbedding.subtype_coe (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet).measurable_extend hv measurable_const
  apply hext.aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet] with x hx
  exact Subtype.coe_injective.extend_apply v (fun _ => 0) ⟨x,hx⟩

end Wiener.Necessity
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

theorem _root_.PParabolic.Boundary.Internal.Necessity.integral_le_positive_lintegral_toReal {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) :
    (∫ x, f x ∂μ) ≤ (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal := by
  by_cases hf : Integrable f μ
  · have hp : Integrable (fun x => max (f x) 0) μ := by
      change Integrable (f ⊔ 0) μ
      exact hf.sup (integrable_zero α ℝ μ)
    have hineq : (∫ x, f x ∂μ) ≤ ∫ x, max (f x) 0 ∂μ :=
      integral_mono_ae hf hp (Filter.Eventually.of_forall fun x => le_max_left _ _)
    have heq : (∫ x, max (f x) 0 ∂μ) = (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal := by
      have hn : ∀ᵐ x ∂μ, (0:ℝ) ≤ max (f x) 0 := Filter.Eventually.of_forall fun x => le_max_right _ _
      rw [integral_eq_lintegral_of_nonneg_ae hn hp.aestronglyMeasurable]
      congr 1
      apply lintegral_congr
      intro x
      simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero]
      exact max_eq_left (bot_le : (0:ENNReal) ≤ ENNReal.ofReal (f x))
    exact hineq.trans heq.le
  · rw [integral_undef hf]
    exact ENNReal.toReal_nonneg

/-- The source penalty bounds are attached to one coherent pair of the
actual continuous penalty sequences, independently of the penalty index. -/
private theorem removal_ball_penalty_bounds_coherent {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (R b T a tstar : ℝ) (hR : 0 < R) (hbT : b < T) (ha : 0 < a)
      (_htT : tstar < T)
      (ψ φ : PParabolic.Space n × ℝ → ℝ) (_hψ : Continuous ψ) (_hφ : Continuous φ)
      (_hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
      (_hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
      (hsφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
      (_hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (_hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
      (_hend : ∀ y, tstar < y.2 → φ y = 0),
    let D := PParabolic.euclideanBall (n := n) R
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    let cap := PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp)
      ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩
    let Good := fun (ξ : PParabolic.Space n × ℝ → ℝ) (f : ℕ → PParabolic.Space n × ℝ → ℝ) (P : PParabolic.Space n × ℝ → ℝ) =>
      ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
      ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
        (∀ k S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hpE hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (k+1) ξ) (paths k S hS)) ∧
        (∀ k S (hS : b < S), ContinuousOn (f k) (closure D ×ˢ Icc b S) ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S, (fun x => f k (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior (paths k S hS) t : PParabolic.Space n → ℝ))) ∧
        (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Ω →
          TendstoUniformlyOn (fun k z => f k z) P atTop K) ∧
        (∀ z ∈ Ω, PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ξ) z =
          (P z : EReal))
    ∃ (f g : ℕ → PParabolic.Space n × ℝ → ℝ) (P Q : PParabolic.Space n × ℝ → ℝ),
      Good ψ f P ∧ Good (fun y => max (ψ y) (φ y)) g Q ∧
      ∀ j, ∃ U V : PParabolic.Space n × ℝ → ℝ,
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => f j (x,t.val)) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => g j (x,t.val)) ∧
        U =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] f j ∧ V =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] g j ∧
        (∀ᵐ t ∂volume.restrict (Ioo b T),
          (∫⁻ x in D, ENNReal.ofReal (V (x,t)-U (x,t))) ≤ cap) ∧
        (∀ᵐ t ∂volume.restrict (Ioo (max b tstar) T), ∀ᵐ x ∂volume.restrict D,
          V (x,t)-U (x,t) ≤ C*cap.toReal^(p.val/((n:ℝ)*(p.val-2)+p.val))*
            (t-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) ∧
        (∀ᵐ t ∂volume.restrict (Ioo b T),
          (∫⁻ x in D, ENNReal.ofReal (g j (x,t)-f j (x,t))) ≤ cap) ∧
        (∀ᵐ t ∂volume.restrict (Ioo (max b tstar) T), ∀ᵐ x ∂volume.restrict D,
          g j (x,t)-f j (x,t) ≤ C*cap.toReal^(p.val/((n:ℝ)*(p.val-2)+p.val))*
            (t-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) := by
  obtain ⟨C,hC,hall⟩ := PParabolic.Boundary.Internal.Necessity.removal_ball_penalty_bounds_identified hn p hp
  refine ⟨C,hC,?_⟩
  intro R b T a tstar hR hbT ha htT ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend
  dsimp only
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let χ : PParabolic.Space n × ℝ → ℝ := fun y => max (ψ y) (φ y)
  have hχa (y : PParabolic.Space n × ℝ) : 0 ≤ χ y ∧ χ y ≤ a :=
    ⟨le_max_of_le_left (hψa y).1, max_le (hψa y).2 (hφa y).2⟩
  have hQsub : PParabolic.spaceTimeCylinder D b T ⊆ closure D ×ˢ Icc b T := by
    intro z hz
    exact ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
  obtain ⟨U₀,V₀,⟨hpU,pathsU,f,P,hsolU,hrepU,hconvU,hidU,hsecU,hfullU⟩,
    ⟨hpV,pathsV,g,Q,hsolV,hrepV,hconvV,hidV,hsecV,hfullV⟩,hmass₀,hsmooth₀⟩ :=
    hall R b T a tstar hR hbT ha htT ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend 0
  refine ⟨f,g,P,Q,⟨hpU,pathsU,hsolU,hrepU,hconvU,hidU⟩,
    ⟨hpV,pathsV,hsolV,hrepV,hconvV,hidV⟩,?_⟩
  intro j
  obtain ⟨U,V,⟨hpU',pathsU',f',P',hsolU',hrepU',hconvU',hidU',hsecU',hfullU'⟩,
    ⟨hpV',pathsV',g',Q',hsolV',hrepV',hconvV',hidV',hsecV',hfullV'⟩,hmass,hsmooth⟩ :=
    hall R b T a tstar hR hbT ha htT ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend j
  have heqU : EqOn (f' j) (f j) (PParabolic.spaceTimeCylinder D b T) :=
    PParabolic.Obstacle.Internal.Necessity.continuous_penalty_representatives_unique hn p hpU D (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) b T a hbT ha.le ψ hψ hψa (j+1)
      (pathsU' j T hbT) (pathsU j T hbT) (f' j) (f j)
      (hsolU' j T hbT) (hsolU j T hbT) ((hrepU' j T hbT).1.mono hQsub)
      ((hrepU j T hbT).1.mono hQsub) (hrepU' j T hbT).2 (hrepU j T hbT).2
  have heqV : EqOn (g' j) (g j) (PParabolic.spaceTimeCylinder D b T) :=
    PParabolic.Obstacle.Internal.Necessity.continuous_penalty_representatives_unique hn p hpV D (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) b T a hbT ha.le χ (hψ.max hφ) hχa (j+1)
      (pathsV' j T hbT) (pathsV j T hbT) (g' j) (g j)
      (hsolV' j T hbT) (hsolV j T hbT) ((hrepV' j T hbT).1.mono hQsub)
      ((hrepV j T hbT).1.mono hQsub) (hrepV' j T hbT).2 (hrepV j T hbT).2
  have hsecU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => f j (x,t.val) := by
    filter_upwards [hsecU'] with t ht
    filter_upwards [ht,ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet] with x hx hxD
    exact hx.trans (heqU ⟨hxD,t.property⟩)
  have hsecV : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => g j (x,t.val) := by
    filter_upwards [hsecV'] with t ht
    filter_upwards [ht,ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet] with x hx hxD
    exact hx.trans (heqV ⟨hxD,t.property⟩)
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hfullU : U =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] f j := by
    rw [hμ] at hfullU' ⊢
    filter_upwards [hfullU',ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo).measurableSet] with z hz hzQ
    exact hz.trans (heqU hzQ)
  have hfullV : V =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] g j := by
    rw [hμ] at hfullV' ⊢
    filter_upwards [hfullV',ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo).measurableSet] with z hz hzQ
    exact hz.trans (heqV hzQ)
  have hsecUr : ∀ᵐ t ∂volume.restrict (Ioo b T),
      (fun x => U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => f j (x,t) := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp hsecU
  have hsecVr : ∀ᵐ t ∂volume.restrict (Ioo b T),
      (fun x => V (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => g j (x,t) := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp hsecV
  have hmassfg : ∀ᵐ t ∂volume.restrict (Ioo b T),
      (∫⁻ x in D, ENNReal.ofReal (g j (x,t)-f j (x,t))) ≤
        PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩ := by
    filter_upwards [hsecUr,hsecVr,hmass] with t hu hv hm
    have he : (∫⁻ x in D, ENNReal.ofReal (g j (x,t)-f j (x,t))) =
        ∫⁻ x in D, ENNReal.ofReal (V (x,t)-U (x,t)) := by
      apply lintegral_congr_ae
      filter_upwards [hu,hv] with x hxu hxv
      rw [hxu,hxv]
    rw [he]
    exact hm
  have hsubtime : Ioo (max b tstar) T ⊆ Ioo b T := by
    intro t ht
    exact ⟨(le_max_left b tstar).trans_lt ht.1,ht.2⟩
  have hsmoothfg : ∀ᵐ t ∂volume.restrict (Ioo (max b tstar) T), ∀ᵐ x ∂volume.restrict D,
      g j (x,t)-f j (x,t) ≤ C*(PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp)
        ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩).toReal^(p.val/((n:ℝ)*(p.val-2)+p.val))*
        (t-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)) := by
    filter_upwards [hsecUr.filter_mono (ae_mono (Measure.restrict_mono hsubtime le_rfl)),
      hsecVr.filter_mono (ae_mono (Measure.restrict_mono hsubtime le_rfl)),hsmooth] with t hu hv ht
    filter_upwards [hu,hv,ht] with x hxu hxv hx
    rw [← hxu,← hxv]
    exact hx
  exact ⟨U,V,hsecU,hsecV,hfullU,hfullV,hmass,hsmooth,hmassfg,hsmoothfg⟩
/-- The source smoothing bound passes to the two actual continuous obstacle
potentials on the finite continuation slab. -/
private theorem removal_ball_continuous_potential_smoothing {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (R b T a tstar : ℝ) (hR : 0 < R) (hbT : b < T) (ha : 0 < a)
      (_htT : tstar < T)
      (ψ φ : PParabolic.Space n × ℝ → ℝ) (_hψ : Continuous ψ) (_hφ : Continuous φ)
      (_hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
      (_hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
      (hsφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
      (_hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (_hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
      (_hend : ∀ y, tstar < y.2 → φ y = 0),
      let cap := PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp)
        ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩
      ∀ᵐ t ∂volume.restrict (Ioo (max b tstar) T), ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall R),
        (PParabolic.balayage p R b (fun y => max (ψ y) (φ y)) (x,t)).toReal -
          (PParabolic.balayage p R b ψ (x,t)).toReal ≤
          C*cap.toReal^(p.val/((n:ℝ)*(p.val-2)+p.val))*
            (t-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)) := by
  obtain ⟨C,hC,hcoherent⟩ := removal_ball_penalty_bounds_coherent hn p hp
  refine ⟨C,hC,?_⟩
  intro R b T a tstar hR hbT ha htT ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend
  dsimp only
  obtain ⟨f,g,P,Q,⟨hpU,pathsU,hsolU,hrepU,hconvU,hidU⟩,
    ⟨hpV,pathsV,hsolV,hrepV,hconvV,hidV⟩,hbounds⟩ :=
    hcoherent R b T a tstar hR hbT ha htT ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend
  have hsmooth (j : ℕ) : ∀ᵐ t ∂volume.restrict (Ioo (max b tstar) T),
      ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall R),
        g j (x,t)-f j (x,t) ≤ C*(PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp)
          ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩).toReal^(p.val/((n:ℝ)*(p.val-2)+p.val))*
          (t-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)) := by
    obtain ⟨U,V,hsecU,hsecV,hfullU,hfullV,hmass,hsmooth,hmassfg,hsmoothfg⟩ := hbounds j
    exact hsmoothfg
  filter_upwards [ae_all_iff.mpr hsmooth,ae_restrict_mem measurableSet_Ioo] with t ht htI
  have hallx : ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall R), ∀ j,
      g j (x,t)-f j (x,t) ≤ C*(PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp)
        ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩).toReal^(p.val/((n:ℝ)*(p.val-2)+p.val))*
        (t-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)) := ae_all_iff.mpr ht
  filter_upwards [hallx,ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet] with x hx hxD
  have hz : (x,t) ∈ PParabolic.Analysis.Comparison.continuationCylinder R b :=
    ⟨hxD,(le_max_left b tstar).trans_lt htI.1⟩
  have hf := (hconvU {(x,t)} isCompact_singleton (singleton_subset_iff.mpr hz)).tendsto_at (mem_singleton _)
  have hg := (hconvV {(x,t)} isCompact_singleton (singleton_subset_iff.mpr hz)).tendsto_at (mem_singleton _)
  have hlim := (hg.sub hf)
  have heU := congrArg EReal.toReal (hidU (x,t) hz)
  have heV := congrArg EReal.toReal (hidV (x,t) hz)
  change (PParabolic.balayage p R b (fun y => max (ψ y) (φ y)) (x,t)).toReal -
    (PParabolic.balayage p R b ψ (x,t)).toReal ≤ _
  rw [show (PParabolic.balayage p R b ψ (x,t)).toReal = P (x,t) by simpa [PParabolic.balayage] using heU,
    show (PParabolic.balayage p R b (fun y => max (ψ y) (φ y)) (x,t)).toReal = Q (x,t) by simpa [PParabolic.balayage] using heV]
  exact le_of_tendsto hlim (Filter.Eventually.of_forall hx)
/-- Fatou's lemma transfers the source mass bound to the actual continuous
obstacle potentials on the finite ball slab. -/
private theorem removal_ball_continuous_potential_mass {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (R b T a tstar : ℝ) (hR : 0 < R) (hbT : b < T) (ha : 0 < a)
    (htT : tstar < T)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hφ : Continuous φ)
    (hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
    (hsφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
    (hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
    (hend : ∀ y, tstar < y.2 → φ y = 0) :
    let D := PParabolic.euclideanBall (n := n) R
    let cap := PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp)
      ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩
    ∀ᵐ t ∂volume.restrict (Ioo b T),
      (∫⁻ x in D, ENNReal.ofReal
        ((PParabolic.balayage p R b (fun y => max (ψ y) (φ y)) (x,t)).toReal -
         (PParabolic.balayage p R b ψ (x,t)).toReal)) ≤ cap := by
  obtain ⟨C,hC,hcoherent⟩ := removal_ball_penalty_bounds_coherent hn p hp
  obtain ⟨f,g,P,Q,⟨hpU,pathsU,hsolU,hrepU,hconvU,hidU⟩,
    ⟨hpV,pathsV,hsolV,hrepV,hconvV,hidV⟩,hbounds⟩ :=
    hcoherent R b T a tstar hR hbT ha htT ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend
  have hmass (j : ℕ) : ∀ᵐ t ∂volume.restrict (Ioo b T),
      (∫⁻ x in PParabolic.euclideanBall R, ENNReal.ofReal (g j (x,t)-f j (x,t))) ≤
        PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩ := by
    obtain ⟨U,V,hsecU,hsecV,hfullU,hfullV,hmass,hsmooth,hmassfg,hsmoothfg⟩ := hbounds j
    exact hmassfg
  dsimp only
  filter_upwards [ae_all_iff.mpr hmass,ae_restrict_mem measurableSet_Ioo] with t ht htI
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let μ : Measure (PParabolic.Space n) := volume.restrict D
  let v : ℕ → PParabolic.Space n → ℝ≥0∞ := fun j x => ENNReal.ofReal (g j (x,t)-f j (x,t))
  have hm (j : ℕ) : AEMeasurable (v j) μ := by
    have hmapping : MapsTo (fun x : PParabolic.Space n => (x,t)) D (closure D ×ˢ Icc b T) := by
      intro x hx
      exact ⟨subset_closure hx,htI.1.le,htI.2.le⟩
    have hf : ContinuousOn (fun x : PParabolic.Space n => f j (x,t)) D :=
      (hrepU j T hbT).1.comp (continuous_id.prodMk continuous_const).continuousOn hmapping
    have hg : ContinuousOn (fun x : PParabolic.Space n => g j (x,t)) D :=
      (hrepV j T hbT).1.comp (continuous_id.prodMk continuous_const).continuousOn hmapping
    exact ((hg.sub hf).aemeasurable (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet).ennreal_ofReal
  have hlim : ∀ᵐ x ∂μ, Filter.liminf (fun j => v j x) atTop = ENNReal.ofReal (Q (x,t)-P (x,t)) := by
    filter_upwards [ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet] with x hx
    have hz : (x,t) ∈ PParabolic.Analysis.Comparison.continuationCylinder R b := ⟨hx,htI.1⟩
    have hf := (hconvU {(x,t)} isCompact_singleton (singleton_subset_iff.mpr hz)).tendsto_at (mem_singleton _)
    have hg := (hconvV {(x,t)} isCompact_singleton (singleton_subset_iff.mpr hz)).tendsto_at (mem_singleton _)
    exact (ENNReal.tendsto_ofReal (hg.sub hf)).liminf_eq
  have hfatou := lintegral_liminf_le' (μ := μ) (u := atTop) hm
  have hμbound : (∫⁻ x, ENNReal.ofReal (Q (x,t)-P (x,t)) ∂μ) ≤
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩ := by
    have heq : (∫⁻ x, Filter.liminf (fun j => v j x) atTop ∂μ) =
        ∫⁻ x, ENNReal.ofReal (Q (x,t)-P (x,t)) ∂μ := lintegral_congr_ae hlim
    rw [heq] at hfatou
    refine hfatou.trans (Filter.liminf_le_of_frequently_le ?_)
    exact Filter.Frequently.of_forall ht
  have hsource : (∫⁻ x in D, ENNReal.ofReal
      ((PParabolic.balayage p R b (fun y => max (ψ y) (φ y)) (x,t)).toReal -
       (PParabolic.balayage p R b ψ (x,t)).toReal)) =
      ∫⁻ x, ENNReal.ofReal (Q (x,t)-P (x,t)) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet] with x hx
    have hz : (x,t) ∈ PParabolic.Analysis.Comparison.continuationCylinder R b := ⟨hx,htI.1⟩
    have heU := congrArg EReal.toReal (hidU (x,t) hz)
    have heV := congrArg EReal.toReal (hidV (x,t) hz)
    simpa only [PParabolic.balayage, EReal.toReal_coe] using congrArg₂ (fun r s : ℝ => ENNReal.ofReal (r-s)) heV heU
  rw [hsource]
  exact hμbound
/-- Real-valued continuous-potential mass bound in the source ball. -/
private theorem removal_ball_continuous_potential_real_mass {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (R b T a tstar : ℝ) (hR : 0 < R) (hbT : b < T) (ha : 0 < a)
    (htT : tstar < T)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hφ : Continuous φ)
    (hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
    (hsφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
    (hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
    (hend : ∀ y, tstar < y.2 → φ y = 0) :
    let cap := PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp)
      ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩
    ∀ᵐ t ∂volume.restrict (Ioo b T),
      (∫ x in PParabolic.euclideanBall R,
        (PParabolic.balayage p R b (fun y => max (ψ y) (φ y)) (x,t)).toReal -
          (PParabolic.balayage p R b ψ (x,t)).toReal) ≤ cap.toReal := by
  let d : PParabolic.CapacityDatum n := ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩
  have hfin : PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) d ≠ ⊤ :=
    (PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization hn p (Or.inr hp) d).2.2.2.2.1.ne
  have hmass := removal_ball_continuous_potential_mass hn p hp R b T a tstar hR hbT ha htT
    ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend
  dsimp only at hmass ⊢
  filter_upwards [hmass] with t ht
  exact (PParabolic.Boundary.Internal.Necessity.integral_le_positive_lintegral_toReal (volume.restrict (PParabolic.euclideanBall R))
    (fun x => (PParabolic.balayage p R b (fun y => max (ψ y) (φ y)) (x,t)).toReal -
      (PParabolic.balayage p R b ψ (x,t)).toReal)).trans (ENNReal.toReal_mono hfin ht)
/-- Both source estimates for the actual continuous obstacle potentials in
the prescribed ball, with one constant independent of the obstacles. -/
private theorem removal_ball_continuous_potential_estimates {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (R b T a tstar : ℝ) (hR : 0 < R) (hbT : b < T) (ha : 0 < a)
      (_htT : tstar < T)
      (ψ φ : PParabolic.Space n × ℝ → ℝ) (_hψ : Continuous ψ) (_hφ : Continuous φ)
      (_hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
      (_hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
      (hsφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
      (_hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (_hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
      (_hend : ∀ y, tstar < y.2 → φ y = 0),
      let cap := PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp)
        ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩
      let w := fun (x : PParabolic.Space n) (t : ℝ) =>
        (PParabolic.balayage p R b (fun y => max (ψ y) (φ y)) (x,t)).toReal -
          (PParabolic.balayage p R b ψ (x,t)).toReal
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        (∫⁻ x in PParabolic.euclideanBall R, ENNReal.ofReal (w x t)) ≤ cap) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T), (∫ x in PParabolic.euclideanBall R, w x t) ≤ cap.toReal) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (max b tstar) T), ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall R),
        w x t ≤ C*cap.toReal^(p.val/((n:ℝ)*(p.val-2)+p.val))*
          (t-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) := by
  obtain ⟨C,hC,hsmooth⟩ := removal_ball_continuous_potential_smoothing hn p hp
  refine ⟨C,hC,?_⟩
  intro R b T a tstar hR hbT ha htT ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend
  exact ⟨removal_ball_continuous_potential_mass hn p hp R b T a tstar hR hbT ha htT
      ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend,
    removal_ball_continuous_potential_real_mass hn p hp R b T a tstar hR hbT ha htT
      ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend,
    hsmooth R b T a tstar hR hbT ha htT ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend⟩

private theorem removal_compact_capacity_top_independent {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b c S a : ℝ) (K : Set (PParabolic.Space n × ℝ))
    (hR : 0 < R) (hbc : b < c) (hbS : b < S) (ha : 0 < a)
    (hK : IsCompact K) (hKc : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hKS : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b S) :
    PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp ⟨R,b,c,a,K,hR,hbc,ha,hK,hKc⟩ =
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp ⟨R,b,S,a,K,hR,hbS,ha,hK,hKS⟩ := by
  classical
  let d₁ : PParabolic.CapacityDatum n := ⟨R,b,c,a,K,hR,hbc,ha,hK,hKc⟩
  let d₂ : PParabolic.CapacityDatum n := ⟨R,b,S,a,K,hR,hbS,ha,hK,hKS⟩
  have h₁ := PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization hn p hp d₁
  have h₂ := PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization hn p hp d₂
  dsimp only at h₁ h₂
  rcases h₁ with ⟨_hsource₁,huniq₁,_hQ₁,_hmap₁,_hf₁,hmass₁,_huniqQ₁⟩
  rcases h₂ with ⟨hsource₂,_huniq₂,_hQ₂,_hmap₂,_hf₂,hmass₂,_huniqQ₂⟩
  have heq : Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p hp d₂) =
      Classical.choose (PParabolic.Capacity.compact_reduction_finite_cylinder_riesz_measure hn p hp d₁) :=
    (huniq₁ _).mp hsource₂
  change (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d₁)
      (Subtype.val ⁻¹' K) =
    (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p hp d₂)
      (Subtype.val ⁻¹' K)
  rw [hmass₁,hmass₂,heq]
  rfl

/-- Continuous-obstacle estimates on later horizons with the capacity in the
original finite cylinder. -/
private theorem removal_ball_continuous_potential_estimates_later_horizon {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (R b c T a tstar : ℝ) (hR : 0 < R) (hbc : b < c) (_hcT : c < T) (ha : 0 < a)
      (_htT : tstar < T)
      (ψ φ : PParabolic.Space n × ℝ → ℝ) (_hψ : Continuous ψ) (_hφ : Continuous φ)
      (_hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
      (_hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
      (hsφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
      (_hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (_hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
      (_hend : ∀ y, tstar < y.2 → φ y = 0),
      let cap := PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp)
        ⟨R,b,c,a,tsupport φ,hR,hbc,ha,hcφ,hsφ⟩
      let w := fun (x : PParabolic.Space n) (t : ℝ) =>
        (PParabolic.balayage p R b (fun y => max (ψ y) (φ y)) (x,t)).toReal -
          (PParabolic.balayage p R b ψ (x,t)).toReal
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        (∫⁻ x in PParabolic.euclideanBall R, ENNReal.ofReal (w x t)) ≤ cap) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T), (∫ x in PParabolic.euclideanBall R, w x t) ≤ cap.toReal) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (max b tstar) T), ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall R),
        w x t ≤ C*cap.toReal^(p.val/((n:ℝ)*(p.val-2)+p.val))*
          (t-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))) := by
  obtain ⟨C,hC,hall⟩ := removal_ball_continuous_potential_estimates hn p hp
  refine ⟨C,hC,?_⟩
  intro R b c T a tstar hR hbc hcT ha htT ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend
  have hbT : b < T := hbc.trans hcT
  have hψT : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T := by
    intro z hz
    have h := hsψ hz
    exact ⟨h.1,h.2.1,h.2.2.trans hcT⟩
  have hφT : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T := by
    intro z hz
    have h := hsφ hz
    exact ⟨h.1,h.2.1,h.2.2.trans hcT⟩
  have hcap := removal_compact_capacity_top_independent hn p (Or.inr hp)
    R b c T a (tsupport φ) hR hbc hbT ha hcφ hsφ hφT
  have h := hall R b T a tstar hR hbT ha htT ψ φ hψ hφ hcψ hcφ hψT hφT hψa hφa hend
  dsimp only at h ⊢
  rw [hcap]
  exact h
end Wiener.Necessity
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.Capacity
open scoped Topology ENNReal ContDiff

/-- The compact source potentials inherit the L¹ estimate on a finite horizon. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.removal_ball_compact_l1_finite {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (d : PParabolic.CapacityDatum n)
    (F : Set (PParabolic.Space n × ℝ)) (hF : IsCompact F) (hFQ : F ⊆ PParabolic.Capacity.cylinder d)
    (tstar T : ℝ) (hFtime : ∀ z ∈ F, z.2 ≤ tstar)
    (hT : d.top < T) (htT : tstar + 1 < T) :
    let dF : PParabolic.CapacityDatum n := {d with compactSet := F, isCompact := hF, subset := hFQ}
    let dU : PParabolic.CapacityDatum n := {d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ}
    let P := fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let V := fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dU) z).toReal
    ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
      (∫⁻ x in PParabolic.euclideanBall d.radius, ENNReal.ofReal (V (x,t)-P (x,t))) ≤
        PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dF := by
  obtain ⟨C,hC,hcont⟩ := Wiener.Necessity.removal_ball_continuous_potential_estimates_later_horizon hn p hp
  obtain ⟨K,ψ,φ,hK,hKQ,hint,hanti,hinter,hcommon,hdecψ,hdecφ,hψE,hφF,
    hψ,hφ,htime,hcap,hPE,hVE,hPR,hVR,hPsec,hVsec⟩ :=
    Wiener.Necessity.removal_ball_paired_capacity_outer_limit hn p hp d F hF hFQ tstar 1 (by norm_num) hFtime
  let dU : PParabolic.CapacityDatum n := {d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ}
  let dF : PParabolic.CapacityDatum n := {d with compactSet := F, isCompact := hF, subset := hFQ}
  let dj : ℕ → PParabolic.CapacityDatum n := fun j => {d with compactSet := K j, isCompact := hK j, subset := hKQ j}
  let χ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => max (ψ j z) (φ j z)
  have hχsupp (j : ℕ) : tsupport (χ j) ⊆ tsupport (ψ j) ∪ tsupport (φ j) := by
    apply closure_minimal
    · exact (Function.support_max (ψ j) (φ j)).trans (union_subset_union subset_closure subset_closure)
    · exact (isClosed_tsupport (ψ j)).union (isClosed_tsupport (φ j))
  have hφc (j : ℕ) : HasCompactSupport (φ j) :=
    (hK j).of_isClosed_subset (isClosed_tsupport _) (hφ j).2.1
  have hφQ (j : ℕ) : tsupport (φ j) ⊆ PParabolic.Capacity.cylinder d := (hφ j).2.1.trans (hKQ j)
  have hχc (j : ℕ) : HasCompactSupport (χ j) :=
    ((hψ j).2.1.union (hφc j)).of_isClosed_subset (isClosed_tsupport _) (hχsupp j)
  have hχQ (j : ℕ) : tsupport (χ j) ⊆ PParabolic.Analysis.Comparison.continuationCylinder d.radius d.bottom := by
    intro z hz
    rcases hχsupp j hz with hz | hz
    · have h := (hψ j).2.2.1 hz; exact ⟨h.1,h.2.1⟩
    · have h := hφQ j hz; exact ⟨h.1,h.2.1⟩
  have hψobs (j : ℕ) : PParabolic.Analysis.Comparison.IsBalayageObstacle d.radius d.bottom (ψ j) := by
    refine ⟨fun z => ((hψ j).2.2.2 z).1, ⟨d.height, ?_⟩, (hψ j).2.1, ?_⟩
    · rintro _ ⟨z,rfl⟩; exact ((hψ j).2.2.2 z).2
    · intro z hz; have h := (hψ j).2.2.1 hz; exact ⟨h.1,h.2.1⟩
  have hχobs (j : ℕ) : PParabolic.Analysis.Comparison.IsBalayageObstacle d.radius d.bottom (χ j) := by
    refine ⟨fun z => le_max_of_le_left ((hψ j).2.2.2 z).1, ⟨d.height, ?_⟩, hχc j, hχQ j⟩
    rintro _ ⟨z,rfl⟩
    exact max_le ((hψ j).2.2.2 z).2 ((hφ j).2.2 z).2
  have hmass (j : ℕ) : ∀ᵐ t ∂volume.restrict (Ioo d.bottom T),
      (∀ z ∈ tsupport (φ j), z.2 < tstar+1) →
      (∫⁻ x in PParabolic.euclideanBall d.radius, ENNReal.ofReal
        ((PParabolic.balayage p d.radius d.bottom (χ j) (x,t)).toReal -
         (PParabolic.balayage p d.radius d.bottom (ψ j) (x,t)).toReal)) ≤
        PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) (dj j) := by
    by_cases hj : ∀ z ∈ tsupport (φ j), z.2 < tstar+1
    · have hend : ∀ z, tstar+1 < z.2 → φ j z = 0 := by
        intro z hz
        by_contra hne
        have hs : z ∈ tsupport (φ j) := subset_closure hne
        linarith [hj z hs]
      have he := hcont d.radius d.bottom d.top T d.height (tstar+1)
        d.radius_pos d.bottom_lt_top hT d.height_pos htT (ψ j) (φ j)
        (hψ j).1 (hφ j).1 (hψ j).2.1 (hφc j) (hψ j).2.2.1 (hφQ j)
        (hψ j).2.2.2 (hφ j).2.2 hend
      have hc := (Wiener.Necessity.removal_ball_added_support_capacity_bound hn p hp (dj j) (φ j) (hφc j) (hφ j).2.1).1
      filter_upwards [he.1] with t ht _
      exact ht.trans hc
    · exact Filter.Eventually.of_forall (fun _ h => False.elim (hj h))
  have hPsec' := ae_restrict_of_ae_restrict_of_subset (show Ioo d.bottom T ⊆ Ioi d.bottom from fun _ h => h.1) hPsec
  have hVsec' := ae_restrict_of_ae_restrict_of_subset (show Ioo d.bottom T ⊆ Ioi d.bottom from fun _ h => h.1) hVsec
  filter_upwards [ae_all_iff.mpr hmass,hPsec',hVsec',ae_restrict_mem measurableSet_Ioo] with t hmt hpt hvt ht
  let μ : Measure (PParabolic.Space n) := volume.restrict (PParabolic.euclideanBall d.radius)
  let v : ℕ → PParabolic.Space n → ℝ≥0∞ := fun j x => ENNReal.ofReal
    ((PParabolic.balayage p d.radius d.bottom (χ j) (x,t)).toReal -
     (PParabolic.balayage p d.radius d.bottom (ψ j) (x,t)).toReal)
  have hv (j : ℕ) : AEMeasurable (v j) μ := by
    exact ((Wiener.Necessity.removal_ball_obstacle_spatial_section_measurable p d.radius d.bottom d.radius_pos (χ j) (hχobs j) t ht.1).sub
      (Wiener.Necessity.removal_ball_obstacle_spatial_section_measurable p d.radius d.bottom d.radius_pos (ψ j) (hψobs j) t ht.1)).aemeasurable.ennreal_ofReal
  have hlim : ∀ᵐ x ∂μ, Filter.liminf (fun j => v j x) atTop = ENNReal.ofReal
      ((PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dU) (x,t)).toReal -
       (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,t)).toReal) := by
    filter_upwards [hpt,hvt] with x hx hy
    exact (ENNReal.tendsto_ofReal (hy.sub hx)).liminf_eq
  have hfatou := lintegral_liminf_le' (μ := μ) (u := atTop) hv
  rw [lintegral_congr_ae hlim] at hfatou
  have hmassbound : ∀ᶠ j in atTop, (∫⁻ x, v j x ∂μ) ≤ PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) (dj j) := by
    filter_upwards [htime] with j hj
    exact hmt j hj
  have hliminf := Filter.liminf_le_liminf hmassbound
  have hlimcap : Filter.liminf (fun j => PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) (dj j)) atTop = PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dF := hcap.1.liminf_eq
  rw [hlimcap] at hliminf
  exact hfatou.trans hliminf
/-- The compact-source real L¹ estimate holds for almost every future time. -/
private theorem removal_ball_compact_l1 {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (d : PParabolic.CapacityDatum n)
    (F : Set (PParabolic.Space n × ℝ)) (hF : IsCompact F) (hFQ : F ⊆ PParabolic.Capacity.cylinder d)
    (tstar : ℝ) (hFtime : ∀ z ∈ F, z.2 ≤ tstar) :
    let dF : PParabolic.CapacityDatum n := {d with compactSet := F, isCompact := hF, subset := hFQ}
    let dU : PParabolic.CapacityDatum n := {d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ}
    let P := fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let V := fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dU) z).toReal
    ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
      (∫ x in PParabolic.euclideanBall d.radius, V (x,t)-P (x,t)) ≤
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dF).toReal := by
  let dF : PParabolic.CapacityDatum n := {d with compactSet := F, isCompact := hF, subset := hFQ}
  let dU : PParabolic.CapacityDatum n := {d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ}
  let w : PParabolic.Space n → ℝ → ℝ := fun x t =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dU) (x,t)).toReal -
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,t)).toReal
  let cap := PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dF
  have hfin : cap ≠ ⊤ := ne_of_lt
    (PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization hn p (Or.inr hp) dF).2.2.2.2.1
  let B : ℝ := max d.top (tstar+1)
  let T : ℕ → ℝ := fun j => B+(j:ℝ)+1
  have hT (j : ℕ) : d.top < T j := by
    dsimp [T,B]
    have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg j
    linarith [le_max_left d.top (tstar+1)]
  have htT (j : ℕ) : tstar+1 < T j := by
    dsimp [T,B]
    have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg j
    linarith [le_max_right d.top (tstar+1)]
  have hmass (j : ℕ) : ∀ᵐ t ∂volume, t ∈ Ioo d.bottom (T j) →
      (∫⁻ x in PParabolic.euclideanBall d.radius, ENNReal.ofReal (w x t)) ≤ cap := by
    apply (ae_restrict_iff' measurableSet_Ioo).1
    exact PParabolic.Boundary.Internal.Necessity.removal_ball_compact_l1_finite hn p hp d F hF hFQ tstar (T j) hFtime (hT j) (htT j)
  have hall := ae_all_iff.mpr hmass
  apply (ae_restrict_iff' measurableSet_Ioi).2
  filter_upwards [hall] with t ht hbt
  obtain ⟨j,hj⟩ := exists_nat_gt (t-B)
  have htj : t < T j := by dsimp [T]; linarith
  have hm := ht j ⟨hbt,htj⟩
  exact (PParabolic.Boundary.Internal.Necessity.integral_le_positive_lintegral_toReal (volume.restrict (PParabolic.euclideanBall d.radius)) (fun x => w x t)).trans
    (ENNReal.toReal_mono hfin hm)
/-- Transfer the continuous smoothing estimate to the compact potentials at a
fixed positive time collar. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.removal_ball_compact_smoothing_collar {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : PParabolic.CapacityDatum n)
      (F : Set (PParabolic.Space n × ℝ)) (hF : IsCompact F) (hFQ : F ⊆ PParabolic.Capacity.cylinder d)
      (tstar eta T : ℝ) (_heta : 0 < eta) (_hFtime : ∀ z ∈ F, z.2 ≤ tstar)
      (_hT : d.top < T) (_htT : tstar+eta < T),
      let dF : PParabolic.CapacityDatum n := {d with compactSet := F, isCompact := hF, subset := hFQ}
      let dU : PParabolic.CapacityDatum n := {d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ}
      let P := fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
      let V := fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dU) z).toReal
      ∀ᵐ t ∂volume.restrict (Ioo (max d.bottom (tstar+eta)) T),
        ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall d.radius),
          V (x,t)-P (x,t) ≤ C*(PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dF).toReal^
            (p.val/((n:ℝ)*(p.val-2)+p.val))*
            (t-(tstar+eta))^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)) := by
  obtain ⟨C,hC,hcont⟩ := Wiener.Necessity.removal_ball_continuous_potential_estimates_later_horizon hn p hp
  refine ⟨C,hC,?_⟩
  intro d F hF hFQ tstar eta T heta hFtime hT htT
  obtain ⟨K,ψ,φ,hK,hKQ,hint,hanti,hinter,hcommon,hdecψ,hdecφ,hψE,hφF,
    hψ,hφ,htime,hcap,hPE,hVE,hPR,hVR,hPsec,hVsec⟩ :=
    Wiener.Necessity.removal_ball_paired_capacity_outer_limit hn p hp d F hF hFQ tstar eta heta hFtime
  let dU : PParabolic.CapacityDatum n := {d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ}
  let dF : PParabolic.CapacityDatum n := {d with compactSet := F, isCompact := hF, subset := hFQ}
  let dj : ℕ → PParabolic.CapacityDatum n := fun j => {d with compactSet := K j, isCompact := hK j, subset := hKQ j}
  let χ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => max (ψ j z) (φ j z)
  let lam : ℝ := (n:ℝ)*(p.val-2)+p.val
  let q : ℝ := p.val / lam
  have hlam : 0 < lam := by
    dsimp [lam]
    have hn0 : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
    nlinarith [mul_nonneg hn0 (sub_nonneg.mpr hp.le)]
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hφc (j : ℕ) : HasCompactSupport (φ j) :=
    (hK j).of_isClosed_subset (isClosed_tsupport _) (hφ j).2.1
  have hφQ (j : ℕ) : tsupport (φ j) ⊆ PParabolic.Capacity.cylinder d := (hφ j).2.1.trans (hKQ j)
  have hpow (j : ℕ) : (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp)
      {d with compactSet := tsupport (φ j), isCompact := hφc j, subset := (hφQ j)}).toReal^q ≤
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) (dj j)).toReal^q := by
    apply Real.rpow_le_rpow ENNReal.toReal_nonneg _ hq
    exact (Wiener.Necessity.removal_ball_added_support_capacity_bound hn p hp (dj j) (φ j) (hφc j) (hφ j).2.1).2
  let I := Ioo (max d.bottom (tstar+eta)) T
  have hsmooth (j : ℕ) : ∀ᵐ t ∂volume.restrict I,
      (∀ z ∈ tsupport (φ j), z.2 < tstar+eta) →
      ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall d.radius),
        (PParabolic.balayage p d.radius d.bottom (χ j) (x,t)).toReal -
        (PParabolic.balayage p d.radius d.bottom (ψ j) (x,t)).toReal ≤
        C*(PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) (dj j)).toReal^q*(t-(tstar+eta))^(-(n:ℝ)/lam) := by
    by_cases hj : ∀ z ∈ tsupport (φ j), z.2 < tstar+eta
    · have hend : ∀ z, tstar+eta < z.2 → φ j z = 0 := by
        intro z hz
        by_contra hne
        have hs : z ∈ tsupport (φ j) := subset_closure hne
        linarith [hj z hs]
      have he := hcont d.radius d.bottom d.top T d.height (tstar+eta)
        d.radius_pos d.bottom_lt_top hT d.height_pos htT (ψ j) (φ j)
        (hψ j).1 (hφ j).1 (hψ j).2.1 (hφc j) (hψ j).2.2.1 (hφQ j)
        (hψ j).2.2.2 (hφ j).2.2 hend
      filter_upwards [he.2.2,ae_restrict_mem measurableSet_Ioo] with t ht htI _
      filter_upwards [ht] with x hx
      apply hx.trans
      have hfactor : 0 ≤ (t-(tstar+eta))^(-(n:ℝ)/lam) := Real.rpow_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_le_of_lt (le_max_right _ _) htI.1))) _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow j) hC.le) hfactor
    · exact Filter.Eventually.of_forall (fun _ h => False.elim (hj h))
  have hPsec' := ae_restrict_of_ae_restrict_of_subset
    (show I ⊆ Ioi d.bottom from fun _ ht => lt_of_le_of_lt (le_max_left _ _) ht.1) hPsec
  have hVsec' := ae_restrict_of_ae_restrict_of_subset
    (show I ⊆ Ioi d.bottom from fun _ ht => lt_of_le_of_lt (le_max_left _ _) ht.1) hVsec
  filter_upwards [ae_all_iff.mpr hsmooth,hPsec',hVsec'] with t hst hpt hvt
  have hall : ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall d.radius),
      ∀ j, (∀ z ∈ tsupport (φ j), z.2 < tstar+eta) →
        (PParabolic.balayage p d.radius d.bottom (χ j) (x,t)).toReal -
        (PParabolic.balayage p d.radius d.bottom (ψ j) (x,t)).toReal ≤
        C*(PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) (dj j)).toReal^q*(t-(tstar+eta))^(-(n:ℝ)/lam) := by
    apply ae_all_iff.mpr
    intro j
    by_cases hj : ∀ z ∈ tsupport (φ j), z.2 < tstar+eta
    · exact (hst j hj).mono fun _ hx _ => hx
    · exact Filter.Eventually.of_forall (fun _ h => False.elim (hj h))
  filter_upwards [hall,hpt,hvt] with x hx hxp hxv
  have hlimL := hxv.sub hxp
  have hlimcap : Tendsto (fun j => (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) (dj j)).toReal) atTop
      (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dF).toReal) := hcap.2
  have hpowers := (Real.continuousAt_rpow_const _ q (Or.inr hq)).tendsto.comp hlimcap
  have hlimR : Tendsto (fun j : ℕ => C*(PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) (dj j)).toReal^q*(t-(tstar+eta))^(-(n:ℝ)/lam)) atTop
      (𝓝 (C*(PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dF).toReal^q*(t-(tstar+eta))^(-(n:ℝ)/lam))) := by
    exact ((tendsto_const_nhds : Tendsto (fun _ : ℕ => C) atTop (𝓝 C)).mul hpowers).mul tendsto_const_nhds
  have hb : ∀ᶠ j in atTop,
      (PParabolic.balayage p d.radius d.bottom (χ j) (x,t)).toReal -
      (PParabolic.balayage p d.radius d.bottom (ψ j) (x,t)).toReal ≤
      C*(PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) (dj j)).toReal^q*(t-(tstar+eta))^(-(n:ℝ)/lam) := by
    filter_upwards [htime] with j hj
    exact hx j hj
  exact le_of_tendsto_of_tendsto hlimL hlimR hb
/-- Remove the time collar from the almost-everywhere compact smoothing estimate. -/
private theorem removal_ball_compact_smoothing_ae {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : PParabolic.CapacityDatum n)
      (F : Set (PParabolic.Space n × ℝ)) (hF : IsCompact F) (hFQ : F ⊆ PParabolic.Capacity.cylinder d)
      (tstar : ℝ) (_hFtime : ∀ z ∈ F, z.2 ≤ tstar),
      let dF : PParabolic.CapacityDatum n := {d with compactSet := F, isCompact := hF, subset := hFQ}
      let dU : PParabolic.CapacityDatum n := {d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ}
      let P := fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
      let V := fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dU) z).toReal
      ∀ᵐ t ∂volume.restrict (Ioi (max d.bottom tstar)),
        ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall d.radius),
          V (x,t)-P (x,t) ≤ C*(PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dF).toReal^
            (p.val/((n:ℝ)*(p.val-2)+p.val))*
            (t-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)) := by
  obtain ⟨C,hC,hcollar⟩ := PParabolic.Boundary.Internal.Necessity.removal_ball_compact_smoothing_collar hn p hp
  refine ⟨C,hC,?_⟩
  intro d F hF hFQ tstar hFtime
  let dF : PParabolic.CapacityDatum n := {d with compactSet := F, isCompact := hF, subset := hFQ}
  let dU : PParabolic.CapacityDatum n := {d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ}
  let P := fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let V := fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dU) z).toReal
  let η : ℕ → ℝ := fun j => 1/((j:ℝ)+1)
  let B := max d.top (tstar+1)
  let T : ℕ → ℝ := fun j => B+(j:ℝ)+2
  have hη (j : ℕ) : 0 < η j := by dsimp [η]; positivity
  have hηle (j : ℕ) : η j ≤ 1 := by
    dsimp [η]
    apply (div_le_one₀ (by positivity)).2
    have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg j
    linarith
  have hT (j : ℕ) : d.top < T j := by
    dsimp [T,B]
    have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg j
    linarith [le_max_left d.top (tstar+1)]
  have htT (j : ℕ) : tstar+η j < T j := by
    dsimp [T,B]
    have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg j
    linarith [le_max_right d.top (tstar+1),hηle j]
  let g : ℕ → ℝ → ℝ := fun j t => C*(PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dF).toReal^
    (p.val/((n:ℝ)*(p.val-2)+p.val))*(t-(tstar+η j))^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))
  have hcoll (j : ℕ) : ∀ᵐ t ∂volume,
      t ∈ Ioo (max d.bottom (tstar+η j)) (T j) →
      ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall d.radius), V (x,t)-P (x,t) ≤ g j t := by
    apply (ae_restrict_iff' measurableSet_Ioo).1
    exact hcollar d F hF hFQ tstar (η j) (T j) (hη j) hFtime (hT j) (htT j)
  have hηlim : Tendsto η atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Filter.Eventually.of_forall hη⟩
  apply (ae_restrict_iff' measurableSet_Ioi).2
  filter_upwards [ae_all_iff.mpr hcoll] with t ht ht0
  have htstar : tstar < t := lt_of_le_of_lt (le_max_right _ _) ht0
  have hetaevent : ∀ᶠ j in atTop, η j < t-tstar :=
    (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto η atTop (𝓝 0))
      (Iio_mem_nhds (sub_pos.mpr htstar))
  obtain ⟨J,hJ⟩ := exists_nat_gt (t-B-2)
  have hTevent : ∀ᶠ j in atTop, t < T j := by
    apply eventually_atTop.mpr
    refine ⟨J,?_⟩
    intro j hj
    dsimp [T]
    have hj' : (J:ℝ) ≤ (j:ℝ) := Nat.cast_le.mpr hj
    linarith
  have hmem : ∀ᶠ j in atTop, t ∈ Ioo (max d.bottom (tstar+η j)) (T j) := by
    filter_upwards [hetaevent,hTevent] with j hj hjT
    exact ⟨max_lt (lt_of_le_of_lt (le_max_left _ _) ht0) (by linarith),hjT⟩
  have hall : ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall d.radius),
      ∀ j, t ∈ Ioo (max d.bottom (tstar+η j)) (T j) → V (x,t)-P (x,t) ≤ g j t := by
    apply ae_all_iff.mpr
    intro j
    by_cases hj : t ∈ Ioo (max d.bottom (tstar+η j)) (T j)
    · exact (ht j hj).mono fun _ hx _ => hx
    · exact Filter.Eventually.of_forall (fun _ h => False.elim (hj h))
  filter_upwards [hall] with x hx
  have hgt := (PParabolic.Obstacle.Internal.Necessity.removal_smoothing_time_eta_limit n p.val C
    (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dF).toReal t tstar htstar).comp hηlim
  have hle : ∀ᶠ j in atTop, V (x,t)-P (x,t) ≤ g j t := by
    filter_upwards [hmem] with j hj
    exact hx j hj
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hgt hle
open Wiener.Comparison

private theorem superparabolic_congr_on {n : ℕ} {p : PParabolic.Exponent}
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
    rintro z ⟨hz, hfinite⟩
    exact ⟨hz, he hz ▸ hfinite⟩
  · intro a b s t hab hst hbox h hc hp hb z hz
    rw [← he (hbox (subset_closure hz))]
    apply hv.2.2.2 a b s t hab hst hbox h hc hp ?_ z hz
    intro y hy
    rw [he (hbox (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box a b s t hst hy))]
    exact hb y hy

/-- The literal compact balayage is its past canonical representative. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.removal_ball_compact_past_canonical {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (d : PParabolic.CapacityDatum n) :
    ∀ z : PParabolic.Capacity.continuation d,
      PParabolic.pastEssLiminf (PParabolic.Capacity.continuation d)
        (fun y => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) y).toReal) z =
        ((PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z.val).toReal : EReal) := by
  let U := PParabolic.Capacity.continuation d
  let E := PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d)
  let u : PParabolic.Space n × ℝ → ℝ := fun z => (E z).toReal
  have hU : IsOpen U := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hb (z : U) : 0 ≤ E z.val ∧ E z.val ≤ (d.height : EReal) := by
    simpa only [E,PParabolic.Capacity.reducedContinuation] using (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).2.2.2.1 z
  have heq : EqOn E (fun z => (u z : EReal)) U := by
    intro z hz
    symm
    apply EReal.coe_toReal
    · exact ne_top_of_le_ne_top (EReal.coe_ne_top d.height) (hb ⟨z,hz⟩).2
    · exact ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hb ⟨z,hz⟩).1)
  have hsuper : PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)) :=
    Wiener.Necessity.superparabolic_congr_on (PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p (Or.inr hp) d).1 heq
  have hbound : ∃ M : ℝ, ∀ z ∈ U, |u z| ≤ M := by
    refine ⟨d.height,?_⟩
    intro z hz
    have h := (PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p (Or.inr hp) d).2.1 z hz
    exact abs_of_nonneg h.1 ▸ h.2
  intro z
  exact (PParabolic.Boundary.Internal.Necessity.bounded_superparabolic_past_canonical_use_site hn p (Or.inr hp) U hU u hsuper hbound z.val z.property).symm
/-- A Borel extension of the literal compact potential on its source cylinder. -/
private theorem removal_ball_compact_measurable_extension {n : ℕ}
    (p : PParabolic.Exponent) (d : PParabolic.CapacityDatum n) :
    ∃ f : PParabolic.Space n × ℝ → ℝ, Measurable f ∧
      EqOn f (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal)
        (PParabolic.Capacity.continuation d) := by
  let U := PParabolic.Capacity.continuation d
  let E := PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d)
  have hU : IsOpen U := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hE : LowerSemicontinuousOn E U :=
    PParabolic.Supersolutions.Internal.Comparison.pointwiseBalayage_lsc p d.radius d.bottom d.radius_pos (PParabolic.Capacity.obstacle d)
      (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).1
  have hls : LowerSemicontinuous (fun z : U => E z.val) := by
    apply lowerSemicontinuousOn_univ_iff.mp
    exact hE.comp continuous_subtype_val.continuousOn (fun z _ => z.property)
  let v : U → ℝ := fun z => (E z.val).toReal
  have hv : Measurable v := hls.measurable.ereal_toReal
  let f : PParabolic.Space n × ℝ → ℝ := Function.extend (Subtype.val : U → PParabolic.Space n × ℝ) v (fun _ => 0)
  have hf : Measurable f :=
    (MeasurableEmbedding.subtype_coe hU.measurableSet).measurable_extend hv measurable_const
  refine ⟨f,hf,?_⟩
  intro z hz
  exact Subtype.coe_injective.extend_apply v (fun _ => 0) ⟨z,hz⟩
/-- Compact ball removal: L¹ mass and pointwise smoothing for the actual
compact potentials in the prescribed continuation cylinder. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.removal_ball_compact_limit {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : PParabolic.CapacityDatum n)
      (F : Set (PParabolic.Space n × ℝ)) (hF : IsCompact F) (hFQ : F ⊆ PParabolic.Capacity.cylinder d)
      (tstar : ℝ) (_hFtime : ∀ z ∈ F, z.2 ≤ tstar),
      let dF : PParabolic.CapacityDatum n := {d with compactSet := F, isCompact := hF, subset := hFQ}
      let dU : PParabolic.CapacityDatum n := {d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ}
      let P := fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
      let V := fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dU) z).toReal
      (∀ z ∈ PParabolic.Capacity.continuation d, tstar < z.2 →
        0 ≤ V z-P z ∧ V z-P z ≤ min d.height
          (C*(PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dF).toReal^
            (p.val/((n:ℝ)*(p.val-2)+p.val))*
            (z.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)))) ∧
      (∀ᵐ t ∂volume.restrict (Ioi d.bottom),
        (∫ x in PParabolic.euclideanBall d.radius, V (x,t)-P (x,t)) ≤
          (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dF).toReal) := by
  obtain ⟨C,hC,hae⟩ := Wiener.Necessity.removal_ball_compact_smoothing_ae hn p hp
  refine ⟨C,hC,?_⟩
  intro d F hF hFQ tstar hFtime
  let dF : PParabolic.CapacityDatum n := {d with compactSet := F, isCompact := hF, subset := hFQ}
  let dU : PParabolic.CapacityDatum n := {d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ}
  let P := fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let V := fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dU) z).toReal
  let U := PParabolic.Capacity.continuation d
  let O : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall d.radius ×ˢ Ioi (max d.bottom tstar)
  let g : PParabolic.Space n × ℝ → ℝ := fun z => C*(PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dF).toReal^
    (p.val/((n:ℝ)*(p.val-2)+p.val))*(z.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))
  have hO : IsOpen O := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hOU : O ⊆ U := by
    intro z hz
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ max d.bottom tstar < z.2 at hz
    exact ⟨hz.1,lt_of_le_of_lt (le_max_left _ _) hz.2⟩
  have hg : ContinuousOn g O := by
    intro z hz
    have ht : tstar < z.2 := lt_of_le_of_lt (le_max_right _ _) hz.2
    have hbase : ContinuousAt (fun y : PParabolic.Space n × ℝ => y.2-tstar) z := continuous_snd.continuousAt.sub continuousAt_const
    have hpow := hbase.rpow_const (p := -(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)) (Or.inl (ne_of_gt (sub_pos.mpr ht)))
    exact (continuousAt_const.mul hpow).continuousWithinAt
  obtain ⟨pE,hpE,hpEq⟩ := Wiener.Necessity.removal_ball_compact_measurable_extension p d
  obtain ⟨vE,hvE,hvEq⟩ := Wiener.Necessity.removal_ball_compact_measurable_extension p dU
  let ge : PParabolic.Space n × ℝ → ℝ := Function.extend (Subtype.val : O → PParabolic.Space n × ℝ)
    (fun z : O => g z.val) (fun _ => 0)
  have hge : Measurable ge := by
    have hc : Continuous (fun z : O => g z.val) := continuousOn_iff_continuous_domRestrict.mp hg
    exact (MeasurableEmbedding.subtype_coe hO.measurableSet).measurable_extend hc.measurable measurable_const
  have hgeEq (z : PParabolic.Space n × ℝ) (hz : z ∈ O) : ge z = g z :=
    Subtype.coe_injective.extend_apply (fun z : O => g z.val) (fun _ => 0) ⟨z,hz⟩
  let μ : Measure (PParabolic.Space n) := volume.restrict (PParabolic.euclideanBall d.radius)
  let ν : Measure ℝ := volume.restrict (Ioi (max d.bottom tstar))
  have hsec : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, vE (x,t)-pE (x,t) ≤ ge (x,t) := by
    filter_upwards [hae d F hF hFQ tstar hFtime,ae_restrict_mem measurableSet_Ioi] with t ht htI
    filter_upwards [ht,ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet] with x hx hxD
    have hz : (x,t) ∈ O := ⟨hxD,htI⟩
    simpa only [hvEq (hOU hz),hpEq (hOU hz),hgeEq (x,t) hz] using hx
  have hset : MeasurableSet {z : ℝ × PParabolic.Space n | vE (z.2,z.1)-pE (z.2,z.1) ≤ ge (z.2,z.1)} := by
    exact measurableSet_le ((hvE.comp measurable_swap).sub (hpE.comp measurable_swap)) (hge.comp measurable_swap)
  have hprod := (Measure.ae_prod_iff_ae_ae hset).2 hsec
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := ν)).quasiMeasurePreserving.ae hprod
  have hOE : ∀ᵐ z ∂volume.restrict O, vE z-pE z ≤ ge z := by
    simpa only [μ,ν,Measure.prod_restrict,← Measure.volume_eq_prod,Prod.swap,O] using hswap
  have hAE : (fun z => V z-P z) ≤ᵐ[volume.restrict O] g := by
    filter_upwards [hOE,ae_restrict_mem hO.measurableSet] with z hz hzO
    simpa only [hvEq (hOU hzO),hpEq (hOU hzO),hgeEq z hzO] using hz
  have hpastP : ∀ z : O, PParabolic.pastEssLiminf O P z = (P z.val : EReal) := by
    intro z
    have he := (PParabolic.Supersolutions.Comparison.essLiminf_restrict_open U O hO hOU P z.val z.property (hOU z.property)).2
    exact he.trans (PParabolic.Boundary.Internal.Necessity.removal_ball_compact_past_canonical hn p hp d ⟨z.val,hOU z.property⟩)
  have hpastV : ∀ z : O, PParabolic.pastEssLiminf O V z = (V z.val : EReal) := by
    intro z
    have he := (PParabolic.Supersolutions.Comparison.essLiminf_restrict_open U O hO hOU V z.val z.property (hOU z.property)).2
    exact he.trans (PParabolic.Boundary.Internal.Necessity.removal_ball_compact_past_canonical hn p hp dU ⟨z.val,hOU z.property⟩)
  have hpoint := PParabolic.Boundary.Internal.Necessity.removal_past_representative_order O hO P V g hAE hg hpastP hpastV
  refine ⟨?_,Wiener.Necessity.removal_ball_compact_l1 hn p hp d F hF hFQ tstar hFtime⟩
  intro z hz ht
  have hzO : z ∈ O := ⟨hz.1,max_lt hz.2 ht⟩
  have hh := PParabolic.Capacity.Internal.Necessity.removal_ball_compact_order_and_height hn p hp d F hF hFQ z hz
  exact ⟨hh.2.2.2.1,le_min hh.2.2.2.2 (by have := hpoint z hzO; dsimp [g] at *; linarith)⟩

private theorem removal_ball_paired_capacity_outer_limit_with_measures {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (d : PParabolic.CapacityDatum n)
    (F : Set (PParabolic.Space n × ℝ)) (hF : IsCompact F) (hFQ : F ⊆ PParabolic.Capacity.cylinder d)
    (tstar eta : ℝ) (heta : 0 < eta) (hFtime : ∀ z ∈ F, z.2 ≤ tstar) :
    ∃ (K : ℕ → Set (PParabolic.Space n × ℝ)) (ψ φ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hK : ∀ j, IsCompact (K j)) (hKQ : ∀ j, K j ⊆ PParabolic.Capacity.cylinder d),
      (∀ j, F ⊆ interior (K j)) ∧ Antitone K ∧ (⋂ j, K j) = F ∧
      (∃ S, IsCompact S ∧ S ⊆ PParabolic.Capacity.cylinder d ∧
        ∀ j, tsupport (ψ j) ⊆ S ∧ tsupport (φ j) ⊆ S) ∧
      (∀ z, Antitone (fun j => ψ j z)) ∧ (∀ z, Antitone (fun j => φ j z)) ∧
      (∀ j, ∀ z ∈ d.compactSet, ψ j z = d.height) ∧
      (∀ j, ∀ z ∈ F, φ j z = d.height) ∧
      (∀ j, Continuous (ψ j) ∧ HasCompactSupport (ψ j) ∧
        tsupport (ψ j) ⊆ PParabolic.Capacity.cylinder d ∧ (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ d.height)) ∧
      (∀ j, Continuous (φ j) ∧ tsupport (φ j) ⊆ K j ∧
        (∀ z, 0 ≤ φ j z ∧ φ j z ≤ d.height)) ∧
      (∀ᶠ j in atTop, ∀ z ∈ tsupport (φ j), z.2 < tstar+eta) ∧
      (let dF : PParabolic.CapacityDatum n := {d with compactSet := F, isCompact := hF, subset := hFQ}
       Tendsto (fun j => PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp)
        {d with compactSet := K j, isCompact := hK j, subset := hKQ j}) atTop
        (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dF)) ∧
       Tendsto (fun j => (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp)
        {d with compactSet := K j, isCompact := hK j, subset := hKQ j}).toReal) atTop
        (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dF).toReal)) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Capacity.continuation d),
        Tendsto (fun j => PParabolic.balayage p d.radius d.bottom (ψ j) z) atTop
          (𝓝 (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z))) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Capacity.continuation d),
        Tendsto (fun j => PParabolic.balayage p d.radius d.bottom (fun z => max (ψ j z) (φ j z)) z) atTop
          (𝓝 (PParabolic.balayage p d.radius d.bottom
            (PParabolic.Capacity.obstacle {d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ}) z))) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Capacity.continuation d),
        Tendsto (fun j => (PParabolic.balayage p d.radius d.bottom (ψ j) z).toReal) atTop
          (𝓝 (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal)) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Capacity.continuation d),
        Tendsto (fun j => (PParabolic.balayage p d.radius d.bottom (fun z => max (ψ j z) (φ j z)) z).toReal) atTop
          (𝓝 (PParabolic.balayage p d.radius d.bottom
            (PParabolic.Capacity.obstacle {d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ}) z).toReal)) ∧
      (∀ᵐ t ∂volume.restrict (Ioi d.bottom), ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall d.radius),
        Tendsto (fun j => (PParabolic.balayage p d.radius d.bottom (ψ j) (x,t)).toReal) atTop
          (𝓝 (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,t)).toReal)) ∧
      (∀ᵐ t ∂volume.restrict (Ioi d.bottom), ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall d.radius),
        Tendsto (fun j => (PParabolic.balayage p d.radius d.bottom (fun z => max (ψ j z) (φ j z)) (x,t)).toReal) atTop
          (𝓝 (PParabolic.balayage p d.radius d.bottom
            (PParabolic.Capacity.obstacle {d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ}) (x,t)).toReal)) ∧
      (∃ (KE : ℕ → Set (PParabolic.Space n × ℝ)), (∀ j, IsCompact (KE j)) ∧
        (∀ j, KE j ⊆ PParabolic.Capacity.cylinder d) ∧ (∀ j, d.compactSet ⊆ interior (KE j)) ∧
        Antitone KE ∧ (⋂ j, KE j) = d.compactSet ∧
        (∀ j, tsupport (ψ j) ⊆ KE j)) ∧
      (∀ z, Tendsto (fun j => ψ j z) atTop (𝓝 (PParabolic.Capacity.obstacle d z))) ∧
      (∀ z, Tendsto (fun j => φ j z) atTop (𝓝 (PParabolic.Capacity.obstacle {d with compactSet := F, isCompact := hF, subset := hFQ} z))) ∧
      (∀ z, Tendsto (fun j => max (ψ j z) (φ j z)) atTop
        (𝓝 (PParabolic.Capacity.obstacle {d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ} z))) ∧
      (let Ω := PParabolic.Capacity.continuation d
      ∃ (U : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (ν : ℕ → Measure Ω) (μ : Measure Ω),
        (∀ j z, z ∈ Ω → PParabolic.balayage p d.radius d.bottom (ψ j) z = (U j z : EReal)) ∧
        (∀ j, PParabolic.IsWeakSupersolutionWith p Ω (U j) (G j)) ∧
        PParabolic.IsWeakSupersolutionWith p Ω
          (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) H ∧
        (∀ j, ∀ test : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) test.val) (volume.restrict Ω) ∧
          Integrable (fun z : Ω => test.val z.val) (ν j) ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) test.val z ∂volume.restrict Ω) =
            ∫ z : Ω, test.val z.val ∂ν j) ∧
        (∀ test : PParabolic.Analysis.smoothTestSubmodule Ω,
          Tendsto (fun j => ∫ z : Ω, test.val z.val ∂ν j) atTop
            (𝓝 (∫ z : Ω, test.val z.val ∂μ))) ∧
        IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∀ test : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) H test.val)
            (volume.restrict Ω) ∧
          Integrable (fun z : Ω => test.val z.val) μ ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) H test.val z
              ∂volume.restrict Ω) = ∫ z : Ω, test.val z.val ∂μ) ∧
        μ.support ⊆ {z : Ω | z.val ∈ d.compactSet}) ∧
      (let dF : PParabolic.CapacityDatum n := {d with compactSet := F, isCompact := hF, subset := hFQ}
let Ω := PParabolic.Capacity.continuation d
      ∃ (U : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (ν : ℕ → Measure Ω) (μ : Measure Ω),
        (∀ j z, z ∈ Ω → PParabolic.balayage p d.radius d.bottom (φ j) z = (U j z : EReal)) ∧
        (∀ j, PParabolic.IsWeakSupersolutionWith p Ω (U j) (G j)) ∧
        PParabolic.IsWeakSupersolutionWith p Ω
          (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dF) z).toReal) H ∧
        (∀ j, ∀ test : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) test.val) (volume.restrict Ω) ∧
          Integrable (fun z : Ω => test.val z.val) (ν j) ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) test.val z ∂volume.restrict Ω) =
            ∫ z : Ω, test.val z.val ∂ν j) ∧
        (∀ test : PParabolic.Analysis.smoothTestSubmodule Ω,
          Tendsto (fun j => ∫ z : Ω, test.val z.val ∂ν j) atTop
            (𝓝 (∫ z : Ω, test.val z.val ∂μ))) ∧
        IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∀ test : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dF) z).toReal) H test.val)
            (volume.restrict Ω) ∧
          Integrable (fun z : Ω => test.val z.val) μ ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dF) z).toReal) H test.val z
              ∂volume.restrict Ω) = ∫ z : Ω, test.val z.val ∂μ) ∧
        μ.support ⊆ {z : Ω | z.val ∈ F}) ∧
      (let dU : PParabolic.CapacityDatum n := {d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ}
let Ω := PParabolic.Capacity.continuation d
      ∃ (U : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (ν : ℕ → Measure Ω) (μ : Measure Ω),
        (∀ j z, z ∈ Ω → PParabolic.balayage p d.radius d.bottom (fun z => max (ψ j z) (φ j z)) z = (U j z : EReal)) ∧
        (∀ j, PParabolic.IsWeakSupersolutionWith p Ω (U j) (G j)) ∧
        PParabolic.IsWeakSupersolutionWith p Ω
          (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dU) z).toReal) H ∧
        (∀ j, ∀ test : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) test.val) (volume.restrict Ω) ∧
          Integrable (fun z : Ω => test.val z.val) (ν j) ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) test.val z ∂volume.restrict Ω) =
            ∫ z : Ω, test.val z.val ∂ν j) ∧
        (∀ test : PParabolic.Analysis.smoothTestSubmodule Ω,
          Tendsto (fun j => ∫ z : Ω, test.val z.val ∂ν j) atTop
            (𝓝 (∫ z : Ω, test.val z.val ∂μ))) ∧
        IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∀ test : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dU) z).toReal) H test.val)
            (volume.restrict Ω) ∧
          Integrable (fun z : Ω => test.val z.val) μ ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dU) z).toReal) H test.val z
              ∂volume.restrict Ω) = ∫ z : Ω, test.val z.val ∂μ) ∧
        μ.support ⊆ {z : Ω | z.val ∈ d.compactSet ∪ F}) := by
  let dF : PParabolic.CapacityDatum n := {d with compactSet := F, isCompact := hF, subset := hFQ}
  obtain ⟨M,hM⟩ := (d.isCompact.image continuous_snd).bddAbove
  have hEtime : ∀ z ∈ d.compactSet, z.2 ≤ M := fun z hz => hM ⟨z,hz,rfl⟩
  obtain ⟨KE,ψ,hKE,hKEQ,hintE,hantiE,hinterE,hψ,hCE,hCEQ,hψS,hdecE,hnearE,htimeE,hcapE,hlimE,hmeasE⟩ :=
    removal_ball_added_capacity_outer_limit hn p hp d M 1 (by norm_num) hEtime
  obtain ⟨K,φ,hK,hKQ,hintF,hantiF,hinterF,hφ,hCF,hCFQ,hφS,hdecF,hnearF,htimeF,hcapF,hlimF,hmeasF⟩ :=
    removal_ball_added_capacity_outer_limit hn p hp dF tstar eta heta hFtime
  let χ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => max (ψ j z) (φ j z)
  have hsup (j : ℕ) : tsupport (χ j) ⊆ tsupport (ψ j) ∪ tsupport (φ j) := by
    apply closure_minimal
    · exact (Function.support_max (ψ j) (φ j)).trans (union_subset_union subset_closure subset_closure)
    · exact (isClosed_tsupport (ψ j)).union (isClosed_tsupport (φ j))
  have hχ (j : ℕ) : Continuous (χ j) ∧ HasCompactSupport (χ j) ∧
      tsupport (χ j) ⊆ PParabolic.Analysis.Comparison.continuationCylinder d.radius d.bottom ∧
      (∀ z, 0 ≤ χ j z ∧ χ j z ≤ d.height) ∧ ∀ z ∈ d.compactSet ∪ F, χ j z = d.height := by
    refine ⟨(hψ j).1.continuous.max (hφ j).1.continuous, ?_, ?_, ?_, ?_⟩
    · exact ((hKE j).of_isClosed_subset (isClosed_tsupport _) (hψ j).2.1 |>.union
        ((hK j).of_isClosed_subset (isClosed_tsupport _) (hφ j).2.1)).of_isClosed_subset (isClosed_tsupport _) (hsup j)
    · intro z hz
      rcases hsup j hz with hz | hz
      · have h := hKEQ j ((hψ j).2.1 hz); exact ⟨h.1,h.2.1⟩
      · have h := hKQ j ((hφ j).2.1 hz); exact ⟨h.1,h.2.1⟩
    · intro z
      exact ⟨le_max_of_le_left ((hψ j).2.2.1 z).1,
        max_le ((hψ j).2.2.1 z).2 ((hφ j).2.2.1 z).2⟩
    · intro z hz
      rcases hz with hz | hz
      · have h := (hψ j).2.2.2 z hz
        dsimp [χ]; rw [h, max_eq_left ((hφ j).2.2.1 z).2]
      · have h := (hφ j).2.2.2 z hz
        dsimp [χ]; rw [h, max_eq_right ((hψ j).2.2.1 z).2]
  have hχdec (z : PParabolic.Space n × ℝ) : Antitone (fun j => χ j z) := by
    intro i j hij
    exact max_le_max (hdecE z hij) (hdecF z hij)
  have hχnear (O : Set (PParabolic.Space n × ℝ)) (hO : IsOpen O) (hEO : d.compactSet ∪ F ⊆ O) :
      ∀ᶠ j in atTop, tsupport (χ j) ⊆ O := by
    filter_upwards [hnearE O hO (subset_union_left.trans hEO),
      hnearF O hO (subset_union_right.trans hEO)] with j hψO hφO
    exact (hsup j).trans (union_subset hψO hφO)
  have hEΩ : d.compactSet ⊆ PParabolic.Capacity.continuation d := fun z hz => ⟨(d.subset hz).1,(d.subset hz).2.1⟩
  have hFΩ : F ⊆ PParabolic.Capacity.continuation d := fun z hz => ⟨(hFQ hz).1,(hFQ hz).2.1⟩
  have hχlim := PParabolic.Capacity.Internal.Necessity.outer_obstacle_limit_parent_source hn p (Or.inr hp) d.radius d.bottom d.height d.radius_pos d.height_pos
    (d.compactSet ∪ F) (d.isCompact.union hF) (union_subset hEΩ hFΩ) χ hχ hχdec hχnear
  have hcommon : ∃ S, IsCompact S ∧ S ⊆ PParabolic.Capacity.cylinder d ∧
      ∀ j, tsupport (ψ j) ⊆ S ∧ tsupport (φ j) ⊆ S := by
    refine ⟨KE 0 ∪ K 0, (hKE 0).union (hK 0), union_subset (hKEQ 0) (hKQ 0), ?_⟩
    intro j
    exact ⟨((hψ j).2.1.trans (hantiE (Nat.zero_le j))).trans subset_union_left,
      ((hφ j).2.1.trans (hantiF (Nat.zero_le j))).trans subset_union_right⟩
  let dU : PParabolic.CapacityDatum n := {d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ}
  have hfinite (q : PParabolic.CapacityDatum n) (z : PParabolic.Space n × ℝ) (hz : z ∈ PParabolic.Capacity.continuation q) :
      PParabolic.balayage p q.radius q.bottom (PParabolic.Capacity.obstacle q) z ≠ ⊤ ∧
      PParabolic.balayage p q.radius q.bottom (PParabolic.Capacity.obstacle q) z ≠ ⊥ := by
    have hr : 0 ≤ PParabolic.balayage p q.radius q.bottom (PParabolic.Capacity.obstacle q) z ∧
        PParabolic.balayage p q.radius q.bottom (PParabolic.Capacity.obstacle q) z ≤ (q.height : EReal) := by
      simpa only [PParabolic.Capacity.reducedContinuation] using (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p q).2.2.2.1 ⟨z,hz⟩
    exact ⟨ne_top_of_le_ne_top (EReal.coe_ne_top q.height) hr.2,
      by
        intro h
        have hf : (0 : EReal) ≤ ⊥ := h ▸ hr.1
        simp at hf⟩
  have hrealE : ∀ᵐ z ∂volume.restrict (PParabolic.Capacity.continuation d),
      Tendsto (fun j => (PParabolic.balayage p d.radius d.bottom (ψ j) z).toReal) atTop
        (𝓝 (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) := by
    filter_upwards [hlimE,ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi).measurableSet] with z hz hzΩ
    exact (EReal.tendsto_toReal (hfinite d z hzΩ).1 (hfinite d z hzΩ).2).comp hz
  have hrealU : ∀ᵐ z ∂volume.restrict (PParabolic.Capacity.continuation d),
      Tendsto (fun j => (PParabolic.balayage p d.radius d.bottom (χ j) z).toReal) atTop
        (𝓝 (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dU) z).toReal) := by
    filter_upwards [hχlim.2.2.1,ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi).measurableSet] with z hz hzΩ
    exact (EReal.tendsto_toReal (hfinite dU z hzΩ).1 (hfinite dU z hzΩ).2).comp hz
  have hsection {P : PParabolic.Space n × ℝ → Prop} (hP : ∀ᵐ z ∂volume.restrict (PParabolic.Capacity.continuation d), P z) :
      ∀ᵐ t ∂volume.restrict (Ioi d.bottom), ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall d.radius), P (x,t) := by
    have hp' : ∀ᵐ z ∂(volume.restrict (PParabolic.euclideanBall d.radius)).prod (volume.restrict (Ioi d.bottom)), P z := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hP
    have hs := Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := volume.restrict (Ioi d.bottom))
        (ν := volume.restrict (PParabolic.euclideanBall d.radius))).quasiMeasurePreserving.ae hp')
    simpa only [Prod.swap_prod_mk] using hs
  have hindicator (z : PParabolic.Space n × ℝ) : Tendsto (fun j => ψ j z) atTop (𝓝 (PParabolic.Capacity.obstacle d z)) := by
    by_cases hz : z ∈ d.compactSet
    · simpa only [PParabolic.Capacity.obstacle, Set.indicator_of_mem hz] using
        (show Tendsto (fun j => ψ j z) atTop (𝓝 d.height) from
          tendsto_const_nhds.congr' (Filter.Eventually.of_forall (fun j => ((hψ j).2.2.2 z hz).symm)))
    · have hnz : ∀ᶠ j in atTop, ψ j z = 0 := by
        filter_upwards [hnearE ({z}ᶜ) isClosed_singleton.isOpen_compl (by intro y hy h; exact hz (by simpa only [mem_singleton_iff] using h ▸ hy))] with j hj
        by_contra hne
        have hmem : z ∈ tsupport (ψ j) := subset_closure hne
        exact (hj hmem) rfl
      simpa only [PParabolic.Capacity.obstacle, Set.indicator_of_notMem hz] using (tendsto_const_nhds.congr' (hnz.mono fun _ h => h.symm))
  have hindicatorF (z : PParabolic.Space n × ℝ) : Tendsto (fun j => φ j z) atTop (𝓝 (PParabolic.Capacity.obstacle dF z)) := by
    dsimp [dF]
    by_cases hz : z ∈ F
    · simpa only [PParabolic.Capacity.obstacle, Set.indicator_of_mem hz] using
        (show Tendsto (fun j => φ j z) atTop (𝓝 d.height) from
          tendsto_const_nhds.congr' (Filter.Eventually.of_forall (fun j => ((hφ j).2.2.2 z hz).symm)))
    · have hnz : ∀ᶠ j in atTop, φ j z = 0 := by
        filter_upwards [hnearF ({z}ᶜ) isClosed_singleton.isOpen_compl (by intro y hy h; exact hz (by simpa only [mem_singleton_iff] using h ▸ hy))] with j hj
        by_contra hne
        have hmem : z ∈ tsupport (φ j) := subset_closure hne
        exact (hj hmem) rfl
      simpa only [PParabolic.Capacity.obstacle, Set.indicator_of_notMem hz] using (tendsto_const_nhds.congr' (hnz.mono fun _ h => h.symm))
  have hindicatorU (z : PParabolic.Space n × ℝ) : Tendsto (fun j => max (ψ j z) (φ j z)) atTop (𝓝 (PParabolic.Capacity.obstacle dU z)) := by
    have ht := (hindicator z).max (hindicatorF z)
    by_cases hE : z ∈ d.compactSet <;> by_cases hFz : z ∈ F <;>
      simpa [PParabolic.Capacity.obstacle, dU, dF, hE, hFz, d.height_pos.le] using ht
  have hχS (j : ℕ) : tsupport (χ j) ⊆ KE 0 ∪ K 0 :=
    (hsup j).trans (union_subset_union (hψS j) (hφS j))
  have hSΩ : KE 0 ∪ K 0 ⊆ PParabolic.Capacity.continuation d := union_subset hCEQ hCFQ
  obtain ⟨Uc,Gc,Hc,μ₀c,νc,uSourcec,μc,hUboundc,hUc,hUweakc,hrepc,hweakc,hsupportc,
    hsourcec,hPweakc,hμlocc,hμregc,hμrepc,hμsuppc,hμeqc,hmassc,hmassKc,hWc,hWbc,hidc⟩ :=
    PParabolic.Capacity.Internal.Necessity.bounded_reduction_envelope_identifies_outer_limit_source hn p (Or.inr hp)
      d.radius d.bottom d.height d.radius_pos d.height_pos (d.compactSet ∪ F)
      (d.isCompact.union hF) (union_subset hEΩ hFΩ)
      (KE 0 ∪ K 0) ((hKE 0).union (hK 0)) hSΩ χ (fun j => (hχ j).1) hχS
      (fun j => (hχ j).2.2.2.1) (fun j => (hχ j).2.2.2.2) hχdec hχnear
  refine ⟨K,ψ,φ,hK,hKQ,hintF,hantiF,hinterF,hcommon,hdecE,hdecF,
    (fun j => (hψ j).2.2.2),(fun j => (hφ j).2.2.2),?_,?_,htimeF,hcapF,hlimE,?_,hrealE,hrealU,hsection hrealE,hsection hrealU,
    ⟨KE,hKE,hKEQ,hintE,hantiE,hinterE,fun j => (hψ j).2.1⟩,hindicator,hindicatorF,hindicatorU,hmeasE,hmeasF,
    Uc,Gc,Hc,νc,μc,hUc,hUweakc,hPweakc,hrepc,hweakc,hμlocc,hμregc,hμrepc,hμsuppc⟩
  · intro j
    exact ⟨(hψ j).1.continuous, (hKE j).of_isClosed_subset (isClosed_tsupport _) (hψ j).2.1,
      (hψ j).2.1.trans (hKEQ j), (hψ j).2.2.1⟩
  · intro j
    exact ⟨(hφ j).1.continuous,(hφ j).2.1,(hφ j).2.2.1⟩
  · exact hχlim.2.2.1

/-- The compact removal estimates and their synchronized outer approximations. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.removal_ball_compact_limit_with_approximations {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : PParabolic.CapacityDatum n)
      (F : Set (PParabolic.Space n × ℝ)) (hF : IsCompact F) (hFQ : F ⊆ PParabolic.Capacity.cylinder d)
      (tstar : ℝ) (_hFtime : ∀ z ∈ F, z.2 ≤ tstar),
      let dF : PParabolic.CapacityDatum n := {d with compactSet := F, isCompact := hF, subset := hFQ}
      let dU : PParabolic.CapacityDatum n := {d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ}
      let P := fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
      let V := fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dU) z).toReal
      ((∀ z ∈ PParabolic.Capacity.continuation d, tstar < z.2 →
        0 ≤ V z-P z ∧ V z-P z ≤ min d.height
          (C*(PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dF).toReal^
            (p.val/((n:ℝ)*(p.val-2)+p.val))*
            (z.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)))) ∧
      (∀ᵐ t ∂volume.restrict (Ioi d.bottom),
        (∫ x in PParabolic.euclideanBall d.radius, V (x,t)-P (x,t)) ≤
          (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dF).toReal)) ∧
      (∀ eta : ℝ, 0 < eta →
        (∃ (K : ℕ → Set (PParabolic.Space n × ℝ)) (ψ φ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hK : ∀ j, IsCompact (K j)) (hKQ : ∀ j, K j ⊆ PParabolic.Capacity.cylinder d),
      (∀ j, F ⊆ interior (K j)) ∧ Antitone K ∧ (⋂ j, K j) = F ∧
      (∃ S, IsCompact S ∧ S ⊆ PParabolic.Capacity.cylinder d ∧
        ∀ j, tsupport (ψ j) ⊆ S ∧ tsupport (φ j) ⊆ S) ∧
      (∀ z, Antitone (fun j => ψ j z)) ∧ (∀ z, Antitone (fun j => φ j z)) ∧
      (∀ j, ∀ z ∈ d.compactSet, ψ j z = d.height) ∧
      (∀ j, ∀ z ∈ F, φ j z = d.height) ∧
      (∀ j, Continuous (ψ j) ∧ HasCompactSupport (ψ j) ∧
        tsupport (ψ j) ⊆ PParabolic.Capacity.cylinder d ∧ (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ d.height)) ∧
      (∀ j, Continuous (φ j) ∧ tsupport (φ j) ⊆ K j ∧
        (∀ z, 0 ≤ φ j z ∧ φ j z ≤ d.height)) ∧
      (∀ᶠ j in atTop, ∀ z ∈ tsupport (φ j), z.2 < tstar+eta) ∧
      (let dF : PParabolic.CapacityDatum n := {d with compactSet := F, isCompact := hF, subset := hFQ}
       Tendsto (fun j => PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp)
        {d with compactSet := K j, isCompact := hK j, subset := hKQ j}) atTop
        (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dF)) ∧
       Tendsto (fun j => (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp)
        {d with compactSet := K j, isCompact := hK j, subset := hKQ j}).toReal) atTop
        (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dF).toReal)) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Capacity.continuation d),
        Tendsto (fun j => PParabolic.balayage p d.radius d.bottom (ψ j) z) atTop
          (𝓝 (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z))) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Capacity.continuation d),
        Tendsto (fun j => PParabolic.balayage p d.radius d.bottom (fun z => max (ψ j z) (φ j z)) z) atTop
          (𝓝 (PParabolic.balayage p d.radius d.bottom
            (PParabolic.Capacity.obstacle {d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ}) z))) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Capacity.continuation d),
        Tendsto (fun j => (PParabolic.balayage p d.radius d.bottom (ψ j) z).toReal) atTop
          (𝓝 (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal)) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Capacity.continuation d),
        Tendsto (fun j => (PParabolic.balayage p d.radius d.bottom (fun z => max (ψ j z) (φ j z)) z).toReal) atTop
          (𝓝 (PParabolic.balayage p d.radius d.bottom
            (PParabolic.Capacity.obstacle {d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ}) z).toReal)) ∧
      (∀ᵐ t ∂volume.restrict (Ioi d.bottom), ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall d.radius),
        Tendsto (fun j => (PParabolic.balayage p d.radius d.bottom (ψ j) (x,t)).toReal) atTop
          (𝓝 (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,t)).toReal)) ∧
      (∀ᵐ t ∂volume.restrict (Ioi d.bottom), ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall d.radius),
        Tendsto (fun j => (PParabolic.balayage p d.radius d.bottom (fun z => max (ψ j z) (φ j z)) (x,t)).toReal) atTop
          (𝓝 (PParabolic.balayage p d.radius d.bottom
            (PParabolic.Capacity.obstacle {d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ}) (x,t)).toReal)) ∧
      (∃ (KE : ℕ → Set (PParabolic.Space n × ℝ)), (∀ j, IsCompact (KE j)) ∧
        (∀ j, KE j ⊆ PParabolic.Capacity.cylinder d) ∧ (∀ j, d.compactSet ⊆ interior (KE j)) ∧
        Antitone KE ∧ (⋂ j, KE j) = d.compactSet ∧
        (∀ j, tsupport (ψ j) ⊆ KE j)) ∧
      (∀ z, Tendsto (fun j => ψ j z) atTop (𝓝 (PParabolic.Capacity.obstacle d z))) ∧
      (∀ z, Tendsto (fun j => φ j z) atTop (𝓝 (PParabolic.Capacity.obstacle {d with compactSet := F, isCompact := hF, subset := hFQ} z))) ∧
      (∀ z, Tendsto (fun j => max (ψ j z) (φ j z)) atTop
        (𝓝 (PParabolic.Capacity.obstacle {d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ} z))) ∧
      (let Ω := PParabolic.Capacity.continuation d
      ∃ (U : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (ν : ℕ → Measure Ω) (μ : Measure Ω),
        (∀ j z, z ∈ Ω → PParabolic.balayage p d.radius d.bottom (ψ j) z = (U j z : EReal)) ∧
        (∀ j, PParabolic.IsWeakSupersolutionWith p Ω (U j) (G j)) ∧
        PParabolic.IsWeakSupersolutionWith p Ω
          (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) H ∧
        (∀ j, ∀ test : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) test.val) (volume.restrict Ω) ∧
          Integrable (fun z : Ω => test.val z.val) (ν j) ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) test.val z ∂volume.restrict Ω) =
            ∫ z : Ω, test.val z.val ∂ν j) ∧
        (∀ test : PParabolic.Analysis.smoothTestSubmodule Ω,
          Tendsto (fun j => ∫ z : Ω, test.val z.val ∂ν j) atTop
            (𝓝 (∫ z : Ω, test.val z.val ∂μ))) ∧
        IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∀ test : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) H test.val)
            (volume.restrict Ω) ∧
          Integrable (fun z : Ω => test.val z.val) μ ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) H test.val z
              ∂volume.restrict Ω) = ∫ z : Ω, test.val z.val ∂μ) ∧
        μ.support ⊆ {z : Ω | z.val ∈ d.compactSet}) ∧
      (let dF : PParabolic.CapacityDatum n := {d with compactSet := F, isCompact := hF, subset := hFQ}
let Ω := PParabolic.Capacity.continuation d
      ∃ (U : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (ν : ℕ → Measure Ω) (μ : Measure Ω),
        (∀ j z, z ∈ Ω → PParabolic.balayage p d.radius d.bottom (φ j) z = (U j z : EReal)) ∧
        (∀ j, PParabolic.IsWeakSupersolutionWith p Ω (U j) (G j)) ∧
        PParabolic.IsWeakSupersolutionWith p Ω
          (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dF) z).toReal) H ∧
        (∀ j, ∀ test : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) test.val) (volume.restrict Ω) ∧
          Integrable (fun z : Ω => test.val z.val) (ν j) ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) test.val z ∂volume.restrict Ω) =
            ∫ z : Ω, test.val z.val ∂ν j) ∧
        (∀ test : PParabolic.Analysis.smoothTestSubmodule Ω,
          Tendsto (fun j => ∫ z : Ω, test.val z.val ∂ν j) atTop
            (𝓝 (∫ z : Ω, test.val z.val ∂μ))) ∧
        IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∀ test : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dF) z).toReal) H test.val)
            (volume.restrict Ω) ∧
          Integrable (fun z : Ω => test.val z.val) μ ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dF) z).toReal) H test.val z
              ∂volume.restrict Ω) = ∫ z : Ω, test.val z.val ∂μ) ∧
        μ.support ⊆ {z : Ω | z.val ∈ F}) ∧
      (let dU : PParabolic.CapacityDatum n := {d with compactSet := d.compactSet ∪ F, isCompact := d.isCompact.union hF, subset := union_subset d.subset hFQ}
let Ω := PParabolic.Capacity.continuation d
      ∃ (U : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (ν : ℕ → Measure Ω) (μ : Measure Ω),
        (∀ j z, z ∈ Ω → PParabolic.balayage p d.radius d.bottom (fun z => max (ψ j z) (φ j z)) z = (U j z : EReal)) ∧
        (∀ j, PParabolic.IsWeakSupersolutionWith p Ω (U j) (G j)) ∧
        PParabolic.IsWeakSupersolutionWith p Ω
          (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dU) z).toReal) H ∧
        (∀ j, ∀ test : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) test.val) (volume.restrict Ω) ∧
          Integrable (fun z : Ω => test.val z.val) (ν j) ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) test.val z ∂volume.restrict Ω) =
            ∫ z : Ω, test.val z.val ∂ν j) ∧
        (∀ test : PParabolic.Analysis.smoothTestSubmodule Ω,
          Tendsto (fun j => ∫ z : Ω, test.val z.val ∂ν j) atTop
            (𝓝 (∫ z : Ω, test.val z.val ∂μ))) ∧
        IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∀ test : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dU) z).toReal) H test.val)
            (volume.restrict Ω) ∧
          Integrable (fun z : Ω => test.val z.val) μ ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dU) z).toReal) H test.val z
              ∂volume.restrict Ω) = ∫ z : Ω, test.val z.val ∂μ) ∧
        μ.support ⊆ {z : Ω | z.val ∈ d.compactSet ∪ F})) ∧
        (∃ (Kj : ℕ → Set (PParabolic.Space n × ℝ)) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (hKj : ∀ j, IsCompact (Kj j)) (hKjQ : ∀ j, Kj j ⊆ PParabolic.Capacity.cylinder dF),
      (∀ j, dF.compactSet ⊆ interior (Kj j)) ∧ Antitone Kj ∧
      (⋂ j, Kj j) = dF.compactSet ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ tsupport (ψ j) ⊆ Kj j ∧
        (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ dF.height) ∧ ∀ z ∈ dF.compactSet, ψ j z = dF.height) ∧
      IsCompact (Kj 0) ∧ Kj 0 ⊆ PParabolic.Capacity.continuation dF ∧
      (∀ j, tsupport (ψ j) ⊆ Kj 0) ∧
      (∀ z, Antitone (fun j => ψ j z)) ∧
      (∀ O, IsOpen O → dF.compactSet ⊆ O → ∀ᶠ j in atTop, tsupport (ψ j) ⊆ O) ∧
      (∀ᶠ j in atTop, ∀ z ∈ tsupport (ψ j), z.2 < tstar+eta) ∧
      (let dj : ℕ → PParabolic.CapacityDatum n := fun j =>
        {dF with compactSet := Kj j, isCompact := hKj j, subset := hKjQ j}
       Tendsto (fun j => PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) (dj j)) atTop
        (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dF)) ∧
       Tendsto (fun j => (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) (dj j)).toReal) atTop
        (𝓝 (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp) dF).toReal)) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Capacity.continuation dF),
        Tendsto (fun j => PParabolic.balayage p dF.radius dF.bottom (ψ j) z) atTop
          (𝓝 (PParabolic.balayage p dF.radius dF.bottom (PParabolic.Capacity.obstacle dF) z))) ∧
      let Ω := PParabolic.Capacity.continuation dF
      ∃ (U : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (ν : ℕ → Measure Ω) (μ : Measure Ω),
        (∀ j z, z ∈ Ω → PParabolic.balayage p dF.radius dF.bottom (ψ j) z = (U j z : EReal)) ∧
        (∀ j, PParabolic.IsWeakSupersolutionWith p Ω (U j) (G j)) ∧
        PParabolic.IsWeakSupersolutionWith p Ω
          (fun z => (PParabolic.balayage p dF.radius dF.bottom (PParabolic.Capacity.obstacle dF) z).toReal) H ∧
        (∀ j, ∀ test : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) test.val) (volume.restrict Ω) ∧
          Integrable (fun z : Ω => test.val z.val) (ν j) ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) test.val z ∂volume.restrict Ω) =
            ∫ z : Ω, test.val z.val ∂ν j) ∧
        (∀ test : PParabolic.Analysis.smoothTestSubmodule Ω,
          Tendsto (fun j => ∫ z : Ω, test.val z.val ∂ν j) atTop
            (𝓝 (∫ z : Ω, test.val z.val ∂μ))) ∧
        IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∀ test : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p dF.radius dF.bottom (PParabolic.Capacity.obstacle dF) z).toReal) H test.val)
            (volume.restrict Ω) ∧
          Integrable (fun z : Ω => test.val z.val) μ ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p dF.radius dF.bottom (PParabolic.Capacity.obstacle dF) z).toReal) H test.val z
              ∂volume.restrict Ω) = ∫ z : Ω, test.val z.val ∂μ) ∧
        μ.support ⊆ {z : Ω | z.val ∈ dF.compactSet})) := by
  obtain ⟨C,hC,hestimate⟩ := PParabolic.Boundary.Internal.Necessity.removal_ball_compact_limit hn p hp
  refine ⟨C,hC,?_⟩
  intro d F hF hFQ tstar hFtime
  refine ⟨hestimate d F hF hFQ tstar hFtime,?_⟩
  intro eta heta
  exact ⟨Wiener.Necessity.removal_ball_paired_capacity_outer_limit_with_measures hn p hp d F hF hFQ tstar eta heta hFtime,
    Wiener.Necessity.removal_ball_added_capacity_outer_limit hn p hp
      {d with compactSet := F, isCompact := hF, subset := hFQ} tstar eta heta hFtime⟩
end Wiener.Necessity
end
