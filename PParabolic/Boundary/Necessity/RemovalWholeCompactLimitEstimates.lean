/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Necessity.RemovalBallAddedObstacleCutoffs
public import PParabolic.Capacity.WholeSpace.WholeSpaceOuterContinuityGrowth
public import PParabolic.Capacity.WholeSpace.WholeSpaceCompactPotentialLemma
public import PParabolic.Capacity.Necessity.RemovalPairedCutoffs
import PParabolic.Capacity.Necessity.RemovalBallCompactOrderHeight
import PParabolic.Boundary.Necessity.RemovalBallCompactLimitEstimates
public import PParabolic.Boundary.Barriers.Degenerate.Reception.Endpoints
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter Wiener MeasureTheory
open scoped Topology ENNReal ContDiff

/-- The actual added-obstacle cutoffs stay in one compact set, end in the
source time strip, and their whole-space capacities decrease to that of F. -/
private theorem removal_whole_added_cutoffs_capacity_limit {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (R b tstar eta h : ℝ)
    (heta : 0 < eta) (hh : 0 < h)
    (F : Set (PParabolic.Space n × ℝ)) (hF : IsCompact F)
    (hFΩ : F ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b)
    (hFtime : ∀ z ∈ F, z.2 ≤ tstar) :
    ∃ (φ : ℕ → PParabolic.Space n × ℝ → ℝ) (S : Set (PParabolic.Space n × ℝ)),
      IsCompact S ∧ S ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b ∧
      (∀ z ∈ S, z.2 < tstar+eta) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j) ∧ HasCompactSupport (φ j) ∧
        tsupport (φ j) ⊆ S ∧ F ⊆ interior {z | φ j z = 1} ∧
        ∀ z, 0 ≤ φ j z ∧ φ j z ≤ 1) ∧
      (∀ z, Antitone (fun j => φ j z)) ∧
      (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → F ⊆ O →
        ∀ᶠ j in atTop, tsupport (φ j) ⊆ O) ∧
      Antitone (fun j => tsupport (φ j)) ∧
      (⋂ j, tsupport (φ j)) = F ∧
      ∃ hφc : ∀ j, IsCompact (tsupport (φ j)),
      Antitone (fun j => PParabolic.wholeSpaceCapacity hn p (tsupport (φ j)) h (hφc j) hh) ∧
      Tendsto (fun j => PParabolic.wholeSpaceCapacity hn p (tsupport (φ j)) h (hφc j) hh)
        atTop (𝓝 (PParabolic.wholeSpaceCapacity hn p F h hF hh)) := by
  classical
  obtain ⟨φ,S,hS,hSΩ,hStime,hφ,hdec,hnear⟩ :=
    PParabolic.Capacity.Internal.Necessity.removal_ball_added_obstacle_cutoffs R b tstar eta heta F hF hFΩ hFtime
  have hcompact : ∀ j, IsCompact (tsupport (φ j)) := fun j => (hφ j).2.1
  have hsupport : Antitone (fun j => tsupport (φ j)) := by
    intro i j hij
    apply closure_mono
    intro z hz
    change φ j z ≠ 0 at hz
    change φ i z ≠ 0
    intro hzero
    have hhj := hdec z hij
    change φ j z ≤ φ i z at hhj
    have hnonneg := (hφ j).2.2.2.2 z |>.1
    rw [hzero] at hhj
    have hval : φ j z = 0 := le_antisymm hhj hnonneg
    exact hz hval
  have hFsub (j : ℕ) : F ⊆ tsupport (φ j) := by
    intro z hz
    have hh := interior_subset ((hφ j).2.2.2.1 hz)
    apply subset_tsupport
    change φ j z ≠ 0
    rw [hh]
    norm_num
  have hinter : (⋂ j, tsupport (φ j)) = F := by
    ext z
    constructor
    · intro hz
      by_contra hzF
      have hh := hnear ({z}ᶜ) isClosed_singleton.isOpen_compl (by
        intro y hy
        simpa using (fun h : y = z => hzF (h ▸ hy)))
      obtain ⟨j,hj⟩ := Filter.Eventually.exists hh
      have hzj := mem_iInter.mp hz j
      exact (hj hzj) (by simp)
    · intro hz
      exact mem_iInter.mpr (fun j => hFsub j hz)
  have hcap := PParabolic.Capacity.Internal.Necessity.wholeSpace_decreasing_compact_capacity hn p h hh S F hS hF
    (fun j => tsupport (φ j)) hcompact (fun j => (hφ j).2.2.1) hsupport hinter
  exact ⟨φ,S,hS,hSΩ,hStime,hφ,hdec,hnear,hsupport,hinter,hcompact,hcap⟩
/-- Scaling a unit cutoff by the positive source height preserves its exact
support and its neighbourhood of height contact. -/
private theorem removal_cutoff_source_height {n : ℕ} (h : ℝ) (hh : 0 < h)
    (F : Set (PParabolic.Space n × ℝ)) (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hF : F ⊆ interior {z | φ z = 1}) (hb : ∀ z, 0 ≤ φ z ∧ φ z ≤ 1) :
    let ψ : PParabolic.Space n × ℝ → ℝ := fun z => h*φ z
    ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
    tsupport ψ = tsupport φ ∧ F ⊆ interior {z | ψ z = h} ∧
    ∀ z, 0 ≤ ψ z ∧ ψ z ≤ h := by
  let ψ : PParabolic.Space n × ℝ → ℝ := fun z => h*φ z
  have hs : Function.support ψ = Function.support φ := by
    ext z
    change h * φ z ≠ 0 ↔ φ z ≠ 0
    simp only [ne_eq,mul_eq_zero,hh.ne',false_or]
  have ht : tsupport ψ = tsupport φ := congrArg closure hs
  refine ⟨contDiff_const.mul hφ,?_,ht,?_,?_⟩
  · change IsCompact (tsupport ψ)
    rw [ht]
    exact hc
  · apply hF.trans
    apply interior_mono
    intro z hz
    change h*φ z = h
    rw [hz, mul_one]
  · intro z
    exact ⟨mul_nonneg hh.le (hb z).1, by nlinarith [(hb z).2]⟩

/-- The source's added-obstacle approximants have one stabilizing ball on
each chosen horizon and their capacities converge to that of the actual F. -/
private theorem removal_whole_added_compact_approximation {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (R0 b0 tstar eta h : ℝ)
    (heta : 0 < eta) (hh : 0 < h)
    (F : Set (PParabolic.Space n × ℝ)) (hF : IsCompact F)
    (hFΩ : F ⊆ PParabolic.Analysis.Comparison.continuationCylinder R0 b0)
    (hFtime : ∀ z ∈ F, z.2 ≤ tstar) :
    ∃ (ψ : ℕ → PParabolic.Space n × ℝ → ℝ) (S : Set (PParabolic.Space n × ℝ))
      (R b t₁ t₂ : ℝ), ∃ (_hR : 0 < R) (_hbt₁ : b < t₁) (_ht₁t₂ : t₁ ≤ t₂),
      IsCompact S ∧ F ⊆ S ∧ S ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ ∧
      (∀ z ∈ S, z.2 < tstar+eta) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
        tsupport (ψ j) ⊆ S ∧ F ⊆ interior {z | ψ j z = h} ∧
        ∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
      (∀ z, Antitone (fun j => ψ j z)) ∧
      (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → F ⊆ O →
        ∀ᶠ j in atTop, tsupport (ψ j) ⊆ O) ∧
      Antitone (fun j => tsupport (ψ j)) ∧ (⋂ j, tsupport (ψ j)) = F ∧
      ∃ hψc : ∀ j, IsCompact (tsupport (ψ j)),
      Tendsto (fun j => PParabolic.wholeSpaceCapacity hn p (tsupport (ψ j)) h (hψc j) hh)
        atTop (𝓝 (PParabolic.wholeSpaceCapacity hn p F h hF hh)) ∧
      (∀ H : ℝ, t₂+1 < H →
      let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) h b H + 3
      let Ω := PParabolic.Analysis.Comparison.continuationCylinder L b
      let P := fun j z => PParabolic.balayage p.val L b (ψ j) z
      let ψF := F.indicator (fun _ => h)
      (∀ j L', L ≤ L' →
        (∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioo b H,
          P j z = PParabolic.balayage p.val L' b (ψ j) z) ∧
        (∀ z ∈ (PParabolic.euclideanBall L' \ PParabolic.euclideanBall L) ×ˢ Ioo b H,
          PParabolic.balayage p.val L' b (ψ j) z = 0)) ∧
      (∀ z ∈ Ω, Tendsto (fun j => P j z) atTop
        (𝓝 (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val Ω ψF z))) ∧
      (∀ᵐ z ∂volume.restrict Ω, Tendsto (fun j => P j z) atTop
        (𝓝 (PParabolic.balayage p.val L b ψF z)))) := by
  classical
  obtain ⟨φ,S,hS,hSΩ,hStime,hφ,hdec,hnear,hsdec,hsinter,hφc,_hcapdec,hcap⟩ :=
    removal_whole_added_cutoffs_capacity_limit hn p R0 b0 tstar eta h heta hh F hF hFΩ hFtime
  let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => h * φ j z
  have hscaled (j : ℕ) := removal_cutoff_source_height h hh F (φ j) (hφ j).1 (hφ j).2.1
    (hφ j).2.2.2.1 (hφ j).2.2.2.2
  have heq (j : ℕ) : tsupport (ψ j) = tsupport (φ j) := (hscaled j).2.2.1
  have hψc (j : ℕ) : IsCompact (tsupport (ψ j)) := by rw [heq]; exact hφc j
  have hFsub : F ⊆ S := by
    intro z hz
    exact (hφ 0).2.2.1 (subset_tsupport (f := φ 0) (by
      change φ 0 z ≠ 0
      have hh0 := interior_subset ((hφ 0).2.2.2.1 hz)
      rw [hh0]; norm_num))
  obtain ⟨R,b,t₁,t₂,hR,_hb,hbt,htt,hSbox⟩ := PParabolic.Capacity.Internal.Necessity.compact_source_stabilization_slab S hS 0
  let τ₁ : ℝ := t₁-1
  let τ₂ : ℝ := t₂+1
  let b' : ℝ := min b (t₁-2)
  have hbτ : b' < τ₁ := by dsimp [b',τ₁]; linarith [min_le_right b (t₁-2)]
  have hτt : τ₁ < t₁ := by dsimp [τ₁]; linarith
  have htτ : t₂ < τ₂ := by dsimp [τ₂]; linarith
  have hSbox' : S ⊆ PParabolic.euclideanBall (R+1) ×ˢ Ioo τ₁ τ₂ := by
    intro z hz
    have hz' := hSbox hz
    refine ⟨?_,?_,?_⟩
    · change PParabolic.spatialLength z.1 < R+1
      have hh' : PParabolic.spatialLength z.1 < R := hz'.1
      linarith
    · dsimp [τ₁]; linarith [hz'.2.1]
    · dsimp [τ₂]; linarith [hz'.2.2]
  have hψnear (j : ℕ) : ∃ V, IsOpen V ∧ F ⊆ V ∧ ∀ z ∈ V, ψ j z = h := by
    refine ⟨interior {z | ψ j z = h},isOpen_interior,(hscaled j).2.2.2.1,?_⟩
    intro z hz
    exact (show z ∈ {z | ψ j z = h} from interior_subset hz)
  have hψanti : ∀ j z, ψ (j+1) z ≤ ψ j z := by
    intro j z
    exact mul_le_mul_of_nonneg_left (hdec z (Nat.le_succ j)) hh.le
  have hψnear' : ∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → F ⊆ O →
      ∀ᶠ j in atTop, tsupport (ψ j) ⊆ O := by
    intro O hO hFO
    filter_upwards [hnear O hO hFO] with j hj
    simpa only [heq] using hj
  refine ⟨ψ,S,R,b',t₁,t₂,hR,?_,htt,hS,hFsub,hSbox,hStime,?_,?_,hψnear',?_,?_,hψc,?_,?_⟩
  · exact hbτ.trans hτt
  · intro j
    exact ⟨(hscaled j).1,(hscaled j).2.1,(heq j).symm ▸ (hφ j).2.2.1,
      (hscaled j).2.2.2.1,(hscaled j).2.2.2.2⟩
  · intro z i j hij
    exact mul_le_mul_of_nonneg_left (hdec z hij) hh.le
  · intro i j hij
    simpa only [heq] using hsdec hij
  · simpa only [heq] using hsinter
  · simpa only [heq] using hcap
  · intro H hH
    have hτH : τ₂ < H := by simpa only [τ₂] using hH
    have hstab := PParabolic.Capacity.Internal.Necessity.whole_space_compact_potential_stabilization_lemma hn p R h b' t₁ t₂ τ₁ τ₂ H
      hR hh hbτ hτt htt htτ hτH F hF (hFsub.trans hSbox) S hS hSbox' ψ
      (fun j => (hscaled j).1.continuous) (fun j => (heq j).symm ▸ (hφ j).2.2.1)
      (fun j => (hscaled j).2.2.2.2) hψnear hψanti hψnear'
    exact ⟨hstab.1,hstab.2.2.2.1,hstab.2.2.2.2.1⟩

/-- The two compact source sets have fixed outer obstacles in one compact
support, and their pointwise maximum approaches the union obstacle. -/
private theorem removal_whole_paired_cutoffs_common_support {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (R b tstar eta h : ℝ)
    (heta : 0 < eta) (hh : 0 < h)
    (E F : Set (PParabolic.Space n × ℝ)) (hE : IsCompact E) (hF : IsCompact F)
    (hEΩ : E ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b)
    (hFΩ : F ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b)
    (hFtime : ∀ z ∈ F, z.2 ≤ tstar) :
    ∃ (ψ φ : ℕ → PParabolic.Space n × ℝ → ℝ) (S : Set (PParabolic.Space n × ℝ)),
      IsCompact S ∧ S ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
        tsupport (ψ j) ⊆ S ∧ E ⊆ interior {z | ψ j z = h} ∧
        ∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j) ∧ HasCompactSupport (φ j) ∧
        tsupport (φ j) ⊆ S ∧ F ⊆ interior {z | φ j z = h} ∧
        (∀ z ∈ tsupport (φ j), z.2 < tstar+eta) ∧
        ∀ z, 0 ≤ φ j z ∧ φ j z ≤ h) ∧
      (∀ z, Antitone (fun j => ψ j z) ∧ Antitone (fun j => φ j z)) ∧
      (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → E ⊆ O →
        ∀ᶠ j in atTop, tsupport (ψ j) ⊆ O) ∧
      (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → F ⊆ O →
        ∀ᶠ j in atTop, tsupport (φ j) ⊆ O) ∧
      (∀ j, let χ : PParabolic.Space n × ℝ → ℝ := fun z => max (ψ j z) (φ j z)
        Continuous χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ S ∧
        E ∪ F ⊆ interior {z | χ z = h} ∧ ∀ z, 0 ≤ χ z ∧ χ z ≤ h) ∧
      (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → E ∪ F ⊆ O →
        ∀ᶠ j in atTop, tsupport (fun z => max (ψ j z) (φ j z)) ⊆ O) ∧
      ∃ hφc : ∀ j, IsCompact (tsupport (φ j)),
        Tendsto (fun j => PParabolic.wholeSpaceCapacity hn p (tsupport (φ j)) h (hφc j) hh)
          atTop (𝓝 (PParabolic.wholeSpaceCapacity hn p F h hF hh)) := by
  classical
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  obtain ⟨ψ0,SE,hSE,hSEΩ,hψ0,hψdec,hψnear⟩ :=
    PParabolic.Capacity.Internal.Comparison.exists_decreasing_compact_obstacle_cutoffs Ω hΩ E hE hEΩ
  obtain ⟨φ0,SF,hSF,hSFΩ,hSFtime,hφ0,hφdec,hφnear,_hsdec,_hsinter,hφc,_hcapdec,hcap⟩ :=
    removal_whole_added_cutoffs_capacity_limit hn p R b tstar eta h heta hh F hF hFΩ hFtime
  let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => h*ψ0 j z
  let φ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => h*φ0 j z
  have hψ (j : ℕ) := removal_cutoff_source_height h hh E (ψ0 j) (hψ0 j).1 (hψ0 j).2.1
    (hψ0 j).2.2.2.1 (hψ0 j).2.2.2.2
  have hφ (j : ℕ) := removal_cutoff_source_height h hh F (φ0 j) (hφ0 j).1 (hφ0 j).2.1
    (hφ0 j).2.2.2.1 (hφ0 j).2.2.2.2
  have hψeq (j : ℕ) : tsupport (ψ j) = tsupport (ψ0 j) := (hψ j).2.2.1
  have hφeq (j : ℕ) : tsupport (φ j) = tsupport (φ0 j) := (hφ j).2.2.1
  have hχsup (j : ℕ) : tsupport (fun z => max (ψ j z) (φ j z)) ⊆
      tsupport (ψ j) ∪ tsupport (φ j) := by
    change closure (Function.support (fun z => max (ψ j z) (φ j z))) ⊆ _
    exact (closure_mono (Function.support_sup (ψ j) (φ j))).trans (by rw [closure_union]; rfl)
  have hψnear' : ∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → E ⊆ O →
      ∀ᶠ j in atTop, tsupport (ψ j) ⊆ O := by
    intro O hO hEO
    filter_upwards [hψnear O hO hEO] with j hj
    simpa only [hψeq] using hj
  have hφnear' : ∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → F ⊆ O →
      ∀ᶠ j in atTop, tsupport (φ j) ⊆ O := by
    intro O hO hFO
    filter_upwards [hφnear O hO hFO] with j hj
    simpa only [hφeq] using hj
  have hφc' (j : ℕ) : IsCompact (tsupport (φ j)) := by rw [hφeq]; exact hφc j
  refine ⟨ψ,φ,SE ∪ SF,hSE.union hSF,union_subset hSEΩ hSFΩ,?_,?_,?_,hψnear',hφnear',?_,?_,hφc',?_⟩
  · intro j
    exact ⟨(hψ j).1,(hψ j).2.1,(hψeq j).symm ▸ ((hψ0 j).2.2.1.trans subset_union_left),
      (hψ j).2.2.2.1,(hψ j).2.2.2.2⟩
  · intro j
    exact ⟨(hφ j).1,(hφ j).2.1,(hφeq j).symm ▸ ((hφ0 j).2.2.1.trans subset_union_right),
      (hφ j).2.2.2.1,(fun z hz => hSFtime z ((hφ0 j).2.2.1 ((hφeq j) ▸ hz))),
      (hφ j).2.2.2.2⟩
  · intro z
    exact ⟨fun i j hij => mul_le_mul_of_nonneg_left (hψdec z hij) hh.le,
      fun i j hij => mul_le_mul_of_nonneg_left (hφdec z hij) hh.le⟩
  · intro j
    let χ : PParabolic.Space n × ℝ → ℝ := fun z => max (ψ j z) (φ j z)
    have hχ : Continuous χ := (hψ j).1.continuous.max (hφ j).1.continuous
    have hχc : HasCompactSupport χ := (hψ j).2.1.sup (hφ j).2.1
    have hχs : tsupport χ ⊆ SE ∪ SF :=
      (hχsup j).trans (union_subset ((hψeq j).symm ▸ (hψ0 j).2.2.1 |>.trans subset_union_left)
        ((hφeq j).symm ▸ (hφ0 j).2.2.1 |>.trans subset_union_right))
    have hχbound : ∀ z, 0 ≤ χ z ∧ χ z ≤ h := fun z =>
      ⟨le_max_of_le_left ((hψ j).2.2.2.2 z).1,max_le ((hψ j).2.2.2.2 z).2 ((hφ j).2.2.2.2 z).2⟩
    refine ⟨hχ,hχc,hχs,?_,hχbound⟩
    apply union_subset
    · apply (hψ j).2.2.2.1.trans
      apply interior_mono
      intro z hz
      change ψ j z = h at hz
      change max (ψ j z) (φ j z) = h
      rw [hz,max_eq_left ((hφ j).2.2.2.2 z).2]
    · apply (hφ j).2.2.2.1.trans
      apply interior_mono
      intro z hz
      change φ j z = h at hz
      change max (ψ j z) (φ j z) = h
      rw [hz,max_eq_right ((hψ j).2.2.2.2 z).2]
  · intro O hO hEF
    filter_upwards [hψnear' O hO (subset_union_left.trans hEF),
      hφnear' O hO (subset_union_right.trans hEF)] with j hψO hφO
    exact (hχsup j).trans (union_subset hψO hφO)
  · simpa only [hφeq] using hcap

private theorem removal_whole_source_paired_cutoffs {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (tstar eta h : ℝ)
    (heta : 0 < eta) (hh : 0 < h)
    (E F : Set (PParabolic.Space n × ℝ)) (hE : IsCompact E) (hF : IsCompact F)
    (hFtime : ∀ z ∈ F, z.2 ≤ tstar) :
    ∃ (R b : ℝ), 0 < R ∧
    ∃ (ψ φ : ℕ → PParabolic.Space n × ℝ → ℝ) (S : Set (PParabolic.Space n × ℝ)),
      IsCompact S ∧ S ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
        tsupport (ψ j) ⊆ S ∧ E ⊆ interior {z | ψ j z = h} ∧
        ∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j) ∧ HasCompactSupport (φ j) ∧
        tsupport (φ j) ⊆ S ∧ F ⊆ interior {z | φ j z = h} ∧
        (∀ z ∈ tsupport (φ j), z.2 < tstar+eta) ∧
        ∀ z, 0 ≤ φ j z ∧ φ j z ≤ h) ∧
      (∀ z, Antitone (fun j => ψ j z) ∧ Antitone (fun j => φ j z)) ∧
      (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → E ⊆ O →
        ∀ᶠ j in atTop, tsupport (ψ j) ⊆ O) ∧
      (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → F ⊆ O →
        ∀ᶠ j in atTop, tsupport (φ j) ⊆ O) ∧
      (∀ j, let χ : PParabolic.Space n × ℝ → ℝ := fun z => max (ψ j z) (φ j z)
        Continuous χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ S ∧
        E ∪ F ⊆ interior {z | χ z = h} ∧ ∀ z, 0 ≤ χ z ∧ χ z ≤ h) ∧
      (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → E ∪ F ⊆ O →
        ∀ᶠ j in atTop, tsupport (fun z => max (ψ j z) (φ j z)) ⊆ O) ∧
      ∃ hφc : ∀ j, IsCompact (tsupport (φ j)),
        Tendsto (fun j => PParabolic.wholeSpaceCapacity hn p (tsupport (φ j)) h (hφc j) hh)
          atTop (𝓝 (PParabolic.wholeSpaceCapacity hn p F h hF hh)) := by
  obtain ⟨R,b,t₁,t₂,hR,_hb,hbt,_ht,hslab⟩ :=
    PParabolic.Capacity.Internal.Necessity.compact_source_stabilization_slab (E ∪ F) (hE.union hF) 0
  have hΩ : E ∪ F ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b := by
    intro z hz
    have hh' := hslab hz
    exact ⟨hh'.1,hbt.trans_le hh'.2.1⟩
  exact ⟨R,b,hR,removal_whole_paired_cutoffs_common_support hn p R b tstar eta h heta hh
    E F hE hF (subset_union_left.trans hΩ) (subset_union_right.trans hΩ) hFtime⟩

/-- The three source obstacles and their actual compact potentials stabilize
in the same ball on each finite horizon. -/
private theorem removal_whole_three_compact_approximations {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (tstar eta h : ℝ) (heta : 0 < eta) (hh : 0 < h)
    (E F : Set (PParabolic.Space n × ℝ)) (hE : IsCompact E) (hF : IsCompact F)
    (hFtime : ∀ z ∈ F, z.2 ≤ tstar) :
    ∃ (ψ φ : ℕ → PParabolic.Space n × ℝ → ℝ) (S : Set (PParabolic.Space n × ℝ))
      (R b t₁ t₂ : ℝ), ∃ (_hR : 0 < R) (_hbt : b < t₁) (_htt : t₁ ≤ t₂),
      IsCompact S ∧ E ∪ F ⊆ S ∧ S ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
        tsupport (ψ j) ⊆ S ∧ E ⊆ interior {z | ψ j z = h} ∧
        ∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j) ∧ HasCompactSupport (φ j) ∧
        tsupport (φ j) ⊆ S ∧ F ⊆ interior {z | φ j z = h} ∧
        (∀ z ∈ tsupport (φ j), z.2 < tstar+eta) ∧
        ∀ z, 0 ≤ φ j z ∧ φ j z ≤ h) ∧
      (∀ z, ∀ᶠ j in atTop,
        ψ j z = E.indicator (fun _ => h) z ∧
        φ j z = F.indicator (fun _ => h) z ∧
        max (ψ j z) (φ j z) = (E ∪ F).indicator (fun _ => h) z) ∧
      ∃ hφc : ∀ j, IsCompact (tsupport (φ j)),
        Tendsto (fun j => PParabolic.wholeSpaceCapacity hn p (tsupport (φ j)) h (hφc j) hh)
          atTop (𝓝 (PParabolic.wholeSpaceCapacity hn p F h hF hh)) ∧
      ∀ H : ℝ, t₂+1 < H →
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) h b H + 3
        let Ω := PParabolic.Analysis.Comparison.continuationCylinder L b
        let χ := fun j z => max (ψ j z) (φ j z)
        (∀ j L', L ≤ L' → ∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioo b H,
          PParabolic.balayage p.val L b (ψ j) z =
            PParabolic.balayage p.val L' b (ψ j) z ∧
          PParabolic.balayage p.val L b (φ j) z =
            PParabolic.balayage p.val L' b (φ j) z ∧
          PParabolic.balayage p.val L b (χ j) z =
            PParabolic.balayage p.val L' b (χ j) z) ∧
        (∀ z ∈ Ω,
          Tendsto (fun j => PParabolic.balayage p.val L b (ψ j) z) atTop
            (𝓝 (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val Ω (E.indicator (fun _ => h)) z)) ∧
          Tendsto (fun j => PParabolic.balayage p.val L b (φ j) z) atTop
            (𝓝 (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val Ω (F.indicator (fun _ => h)) z)) ∧
          Tendsto (fun j => PParabolic.balayage p.val L b (χ j) z) atTop
            (𝓝 (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val Ω ((E ∪ F).indicator (fun _ => h)) z))) ∧
        (∀ᵐ z ∂volume.restrict Ω,
          Tendsto (fun j => PParabolic.balayage p.val L b (ψ j) z) atTop
            (𝓝 (PParabolic.balayage p.val L b (E.indicator (fun _ => h)) z)) ∧
          Tendsto (fun j => PParabolic.balayage p.val L b (φ j) z) atTop
            (𝓝 (PParabolic.balayage p.val L b (F.indicator (fun _ => h)) z)) ∧
          Tendsto (fun j => PParabolic.balayage p.val L b (χ j) z) atTop
            (𝓝 (PParabolic.balayage p.val L b ((E ∪ F).indicator (fun _ => h)) z))) ∧
        let K : Fin 3 → Set (PParabolic.Space n × ℝ) := ![E,F,E ∪ F]
        let obs : Fin 3 → ℕ → PParabolic.Space n × ℝ → ℝ := ![ψ,φ,χ]
        ∀ i : Fin 3,
          ∃ (U : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
            (Glim : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (ν : ℕ → Measure Ω) (μ : Measure Ω),
            (∀ j z, z ∈ Ω → PParabolic.balayage p.val L b (obs i j) z = (U j z : EReal)) ∧
            (∀ j, PParabolic.IsWeakSupersolutionWith p.val Ω (U j) (G j)) ∧
            (∀ j, IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j)) ∧
            (∀ j, ∀ v : PParabolic.Analysis.smoothTestSubmodule Ω,
              Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val (U j) (G j) v.val) (volume.restrict Ω) ∧
              Integrable (fun z : Ω => v.val z.val) (ν j) ∧
              (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val (U j) (G j) v.val z ∂volume.restrict Ω) =
                ∫ z : Ω, v.val z.val ∂ν j) ∧
            (∀ v : PParabolic.Analysis.smoothTestSubmodule Ω,
              Tendsto (fun j => ∫ z : Ω, v.val z.val ∂ν j) atTop (𝓝 (∫ z : Ω, v.val z.val ∂μ))) ∧
            PParabolic.IsWeakSupersolutionWith p.val Ω
              (fun z => (PParabolic.balayage p.val L b ((K i).indicator (fun _ => h)) z).toReal) Glim ∧
            IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
            (∀ v : PParabolic.Analysis.smoothTestSubmodule Ω,
              Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val
                (fun z => (PParabolic.balayage p.val L b ((K i).indicator (fun _ => h)) z).toReal) Glim v.val)
                  (volume.restrict Ω) ∧
              Integrable (fun z : Ω => v.val z.val) μ ∧
              (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val
                (fun z => (PParabolic.balayage p.val L b ((K i).indicator (fun _ => h)) z).toReal) Glim v.val z
                ∂volume.restrict Ω) = ∫ z : Ω, v.val z.val ∂μ) ∧
            μ.support ⊆ {z : Ω | z.val ∈ K i} := by
  classical
  obtain ⟨R0,b0,_hR0,ψ,φ,S,hS,_hSΩ,hψ,hφ,hdec,hψnear,hφnear,hχ,hχnear,hφc,hcap⟩ :=
    removal_whole_source_paired_cutoffs hn p tstar eta h heta hh E F hE hF hFtime
  let χ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => max (ψ j z) (φ j z)
  have hEFsub : E ∪ F ⊆ S := by
    intro z hz
    rcases hz with hzE | hzF
    · have hzEq := interior_subset ((hψ 0).2.2.2.1 hzE)
      have hzs : z ∈ Function.support (ψ 0) := by
        change ψ 0 z ≠ 0
        change ψ 0 z = h at hzEq
        rw [hzEq]; exact hh.ne'
      exact (hψ 0).2.2.1 (subset_tsupport (f := ψ 0) hzs)
    · have hzEq := interior_subset ((hφ 0).2.2.2.1 hzF)
      have hzs : z ∈ Function.support (φ 0) := by
        change φ 0 z ≠ 0
        change φ 0 z = h at hzEq
        rw [hzEq]; exact hh.ne'
      exact (hφ 0).2.2.1 (subset_tsupport (f := φ 0) hzs)
  obtain ⟨R,b,t₁,t₂,hR,_hb,hbt,htt,hSbox⟩ := PParabolic.Capacity.Internal.Necessity.compact_source_stabilization_slab S hS 0
  let b' : ℝ := min b (t₁-2)
  let τ₁ : ℝ := t₁-1
  let τ₂ : ℝ := t₂+1
  have hbτ : b' < τ₁ := by dsimp [b',τ₁]; linarith [min_le_right b (t₁-2)]
  have hτt : τ₁ < t₁ := by dsimp [τ₁]; linarith
  have htτ : t₂ < τ₂ := by dsimp [τ₂]; linarith
  have hSbox' : S ⊆ PParabolic.euclideanBall (R+1) ×ˢ Ioo τ₁ τ₂ := by
    intro z hz
    have hh' := hSbox hz
    refine ⟨?_,?_,?_⟩
    · change PParabolic.spatialLength z.1 < R+1
      have hhR : PParabolic.spatialLength z.1 < R := hh'.1
      linarith
    · dsimp [τ₁]; linarith [hh'.2.1]
    · dsimp [τ₂]; linarith [hh'.2.2]
  have hχdec : ∀ z, Antitone (fun j => χ j z) := by
    intro z i j hij
    exact max_le_max ((hdec z).1 hij) ((hdec z).2 hij)
  have hψcontact (j : ℕ) : ∃ V, IsOpen V ∧ E ⊆ V ∧ ∀ z ∈ V, ψ j z = h := by
    refine ⟨interior {z | ψ j z = h},isOpen_interior,(hψ j).2.2.2.1,?_⟩
    intro z hz
    exact (show z ∈ {z | ψ j z = h} from interior_subset hz)
  have hφcontact (j : ℕ) : ∃ V, IsOpen V ∧ F ⊆ V ∧ ∀ z ∈ V, φ j z = h := by
    refine ⟨interior {z | φ j z = h},isOpen_interior,(hφ j).2.2.2.1,?_⟩
    intro z hz
    exact (show z ∈ {z | φ j z = h} from interior_subset hz)
  have hχcontact (j : ℕ) : ∃ V, IsOpen V ∧ E ∪ F ⊆ V ∧ ∀ z ∈ V, χ j z = h := by
    refine ⟨interior {z | χ j z = h},isOpen_interior,(hχ j).2.2.2.1,?_⟩
    intro z hz
    exact (show z ∈ {z | χ j z = h} from interior_subset hz)
  have hpoint (z : PParabolic.Space n × ℝ) : ∀ᶠ j in atTop,
      ψ j z = E.indicator (fun _ => h) z ∧
      φ j z = F.indicator (fun _ => h) z ∧
      max (ψ j z) (φ j z) = (E ∪ F).indicator (fun _ => h) z := by
    have hEevent : ∀ᶠ j in atTop, ψ j z = if z ∈ E then h else 0 := by
      by_cases hz : z ∈ E
      · apply Filter.Eventually.of_forall
        intro j
        have hh' := interior_subset ((hψ j).2.2.2.1 hz)
        change ψ j z = h at hh'
        simpa only [if_pos hz] using hh'
      · have hn := hψnear ({z}ᶜ) isClosed_singleton.isOpen_compl (by
          intro y hy
          simpa using (fun h' : y = z => hz (h' ▸ hy)))
        filter_upwards [hn] with j hj
        have hzout : z ∉ tsupport (ψ j) := fun hh' => (hj hh') (by simp)
        have hv : ψ j z = 0 := image_eq_zero_of_notMem_tsupport hzout
        simpa only [if_neg hz] using hv
    have hFevent : ∀ᶠ j in atTop, φ j z = if z ∈ F then h else 0 := by
      by_cases hz : z ∈ F
      · apply Filter.Eventually.of_forall
        intro j
        have hh' := interior_subset ((hφ j).2.2.2.1 hz)
        change φ j z = h at hh'
        simpa only [if_pos hz] using hh'
      · have hn := hφnear ({z}ᶜ) isClosed_singleton.isOpen_compl (by
          intro y hy
          simpa using (fun h' : y = z => hz (h' ▸ hy)))
        filter_upwards [hn] with j hj
        have hzout : z ∉ tsupport (φ j) := fun hh' => (hj hh') (by simp)
        have hv : φ j z = 0 := image_eq_zero_of_notMem_tsupport hzout
        simpa only [if_neg hz] using hv
    filter_upwards [hEevent,hFevent] with j he hf
    by_cases hez : z ∈ E <;> by_cases hfz : z ∈ F <;>
      simp [hez,hfz] at he hf ⊢ <;> simp [he,hf,hh.le]
  refine ⟨ψ,φ,S,R,b',t₁,t₂,hR,hbτ.trans hτt,htt,hS,hEFsub,hSbox,hψ,hφ,hpoint,hφc,hcap,?_⟩
  intro H hH
  have hτH : τ₂ < H := by simpa only [τ₂] using hH
  have hEbox : E ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ := subset_union_left.trans (hEFsub.trans hSbox)
  have hFbox : F ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ := subset_union_right.trans (hEFsub.trans hSbox)
  have hUnionbox : E ∪ F ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ := hEFsub.trans hSbox
  have hSE := PParabolic.Capacity.Internal.Necessity.whole_space_compact_potential_stabilization_lemma hn p R h b' t₁ t₂ τ₁ τ₂ H
    hR hh hbτ hτt htt htτ hτH E hE hEbox S hS hSbox' ψ
    (fun j => (hψ j).1.continuous) (fun j => (hψ j).2.2.1)
    (fun j => (hψ j).2.2.2.2) hψcontact (fun j z => (hdec z).1 (Nat.le_succ j)) hψnear
  have hSF := PParabolic.Capacity.Internal.Necessity.whole_space_compact_potential_stabilization_lemma hn p R h b' t₁ t₂ τ₁ τ₂ H
    hR hh hbτ hτt htt htτ hτH F hF hFbox S hS hSbox' φ
    (fun j => (hφ j).1.continuous) (fun j => (hφ j).2.2.1)
    (fun j => (hφ j).2.2.2.2.2) hφcontact (fun j z => (hdec z).2 (Nat.le_succ j)) hφnear
  have hSU := PParabolic.Capacity.Internal.Necessity.whole_space_compact_potential_stabilization_lemma hn p R h b' t₁ t₂ τ₁ τ₂ H
    hR hh hbτ hτt htt htτ hτH (E ∪ F) (hE.union hF) hUnionbox S hS hSbox' χ
    (fun j => (hχ j).1) (fun j => (hχ j).2.2.1)
    (fun j => (hχ j).2.2.2.2) hχcontact (fun j z => hχdec z (Nat.le_succ j)) hχnear
  refine ⟨?_,?_,?_,?_⟩
  · intro j L' hLL' z hz
    exact ⟨(hSE.1 j L' hLL').1 z hz,(hSF.1 j L' hLL').1 z hz,(hSU.1 j L' hLL').1 z hz⟩
  · intro z hz
    exact ⟨hSE.2.2.2.1 z hz,hSF.2.2.2.1 z hz,hSU.2.2.2.1 z hz⟩
  · filter_upwards [hSE.2.2.2.2.1,hSF.2.2.2.2.1,hSU.2.2.2.2.1] with z he hf hu
    exact ⟨he,hf,hu⟩
  · dsimp only
    intro i
    fin_cases i
    · obtain ⟨U,G,Glim,ν,μ,hP,hweak,hν,hνrep,hlim,hweakK,hμ,hreg,hμrep,hsupp,_rest⟩ := hSE.2.2.2.2.2
      exact ⟨U,G,Glim,ν,μ,hP,hweak,hν,hνrep,hlim,hweakK,hμ,hreg,hμrep,hsupp⟩
    · obtain ⟨U,G,Glim,ν,μ,hP,hweak,hν,hνrep,hlim,hweakK,hμ,hreg,hμrep,hsupp,_rest⟩ := hSF.2.2.2.2.2
      exact ⟨U,G,Glim,ν,μ,hP,hweak,hν,hνrep,hlim,hweakK,hμ,hreg,hμrep,hsupp⟩
    · obtain ⟨U,G,Glim,ν,μ,hP,hweak,hν,hνrep,hlim,hweakK,hμ,hreg,hμrep,hsupp,_rest⟩ := hSU.2.2.2.2.2
      exact ⟨U,G,Glim,ν,μ,hP,hweak,hν,hνrep,hlim,hweakK,hμ,hreg,hμrep,hsupp⟩

/-- The capacity power in the whole-space removal estimate passes to the
actual added compact set, including the zero-capacity case. -/
private theorem removal_whole_added_capacity_power_limit {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (h : ℝ) (hh : 0 < h)
    (F : Set (PParabolic.Space n × ℝ)) (hF : IsCompact F)
    (K : ℕ → Set (PParabolic.Space n × ℝ)) (hK : ∀ j, IsCompact (K j))
    (hcap : Tendsto (fun j => PParabolic.wholeSpaceCapacity hn p (K j) h (hK j) hh)
      atTop (𝓝 (PParabolic.wholeSpaceCapacity hn p F h hF hh))) :
    let lambda : ℝ := (n:ℝ)*(p.val.val-2)+p.val.val
    let α : ℝ := p.val.val/lambda
    Tendsto (fun j => (PParabolic.wholeSpaceCapacity hn p (K j) h (hK j) hh).toReal^α)
      atTop (𝓝 ((PParabolic.wholeSpaceCapacity hn p F h hF hh).toReal^α)) := by
  have hp : 0 < p.val.val := p.val.pos
  have hLambda : 0 < (n:ℝ)*(p.val.val-2)+p.val.val := by have := p.property; positivity
  have hα : 0 ≤ p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val) := (div_pos hp hLambda).le
  have hfin := (PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_source hn p F h hF hh).2.2
  have hreal := (ENNReal.tendsto_toReal (ne_of_lt hfin)).comp hcap
  exact (Real.continuousAt_rpow_const _ _ (Or.inr hα)).tendsto.comp hreal

/-- Shrinking the terminal enlargement gives the source time factor for every
strictly later time. -/
private theorem removal_terminal_enlargement_time_power_limit (n : ℕ) (p t tstar : ℝ)
    (ht : tstar < t) :
    Tendsto (fun j : ℕ => (t-tstar - 1/((j:ℝ)+1))^(-(n:ℝ)/((n:ℝ)*(p-2)+p)))
      atTop (𝓝 ((t-tstar)^(-(n:ℝ)/((n:ℝ)*(p-2)+p)))) := by
  have hη : Tendsto (fun j : ℕ => 1/((j:ℝ)+1)) atTop (𝓝 0) := by
    exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have htlim : Tendsto (fun j : ℕ => t-tstar-1/((j:ℝ)+1)) atTop (𝓝 (t-tstar)) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => t-tstar) atTop (𝓝 (t-tstar))).sub hη
  have ht0 : t-tstar ≠ 0 := ne_of_gt (sub_pos.mpr ht)
  exact (Real.continuousAt_rpow_const _ _ (Or.inl ht0)).tendsto.comp htlim

end Wiener.Necessity
end

namespace Wiener.Necessity
open Set Filter Wiener MeasureTheory
open scoped Topology ENNReal ContDiff

/-- Synchronized continuous obstacles converge pointwise to the reductions
and almost everywhere to the compact balayages of the original source sets. -/
private theorem removal_whole_paired_outer_source_limits {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (tstar eta h : ℝ) (heta : 0 < eta) (hh : 0 < h)
    (E F : Set (PParabolic.Space n × ℝ)) (hE : IsCompact E) (hF : IsCompact F)
    (hFtime : ∀ z ∈ F, z.2 ≤ tstar) :
    ∃ (ψ φ : ℕ → PParabolic.Space n × ℝ → ℝ) (S : Set (PParabolic.Space n × ℝ))
      (R b t₁ t₂ : ℝ), ∃ (_hR : 0 < R) (_hbt : b < t₁) (_htt : t₁ ≤ t₂),
      IsCompact S ∧ E ∪ F ⊆ S ∧ S ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
        tsupport (ψ j) ⊆ S ∧ E ⊆ interior {z | ψ j z = h} ∧
        ∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j) ∧ HasCompactSupport (φ j) ∧
        tsupport (φ j) ⊆ S ∧ F ⊆ interior {z | φ j z = h} ∧
        (∀ z ∈ tsupport (φ j), z.2 < tstar+eta) ∧
        ∀ z, 0 ≤ φ j z ∧ φ j z ≤ h) ∧
      ∃ hφc : ∀ j, IsCompact (tsupport (φ j)),
        Tendsto (fun j => PParabolic.wholeSpaceCapacity hn p (tsupport (φ j)) h (hφc j) hh)
          atTop (𝓝 (PParabolic.wholeSpaceCapacity hn p F h hF hh)) ∧
      ∀ H : ℝ, t₂+1 < H →
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) h b H + 3
        let Ω := PParabolic.Analysis.Comparison.continuationCylinder L b
        (∀ z ∈ Ω,
          Tendsto (fun j => PParabolic.balayage p.val L b (ψ j) z) atTop
            (𝓝 (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val Ω (E.indicator (fun _ => h)) z)) ∧
          Tendsto (fun j => PParabolic.balayage p.val L b (fun y => max (ψ j y) (φ j y)) z) atTop
            (𝓝 (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val Ω ((E ∪ F).indicator (fun _ => h)) z))) ∧
        (∀ᵐ z ∂volume.restrict Ω,
          Tendsto (fun j => PParabolic.balayage p.val L b (ψ j) z) atTop
            (𝓝 (PParabolic.balayage p.val L b (E.indicator (fun _ => h)) z)) ∧
          Tendsto (fun j => PParabolic.balayage p.val L b (fun y => max (ψ j y) (φ j y)) z) atTop
            (𝓝 (PParabolic.balayage p.val L b ((E ∪ F).indicator (fun _ => h)) z))) := by
  obtain ⟨ψ,φ,S,R,b,t₁,t₂,hR,hbt,htt,hS,hEF,hSbox,hψ,hφ,_hind,hφc,hcap,hlim⟩ :=
    removal_whole_three_compact_approximations hn p tstar eta h heta hh E F hE hF hFtime
  refine ⟨ψ,φ,S,R,b,t₁,t₂,hR,hbt,htt,hS,hEF,hSbox,hψ,hφ,hφc,hcap,?_⟩
  intro H hH
  obtain ⟨_hstab,hpoint,hae,_hmeasure⟩ := hlim H hH
  refine ⟨?_,?_⟩
  · intro y hy
    exact ⟨(hpoint y hy).1,(hpoint y hy).2.2⟩
  · filter_upwards [hae] with y hy
    exact ⟨hy.1,hy.2.2⟩
end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter Wiener MeasureTheory
open scoped Topology ENNReal ContDiff
private theorem removal_whole_three_compact_approximations_before {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (tstar eta h : ℝ) (heta : 0 < eta) (hh : 0 < h)
    (E F : Set (PParabolic.Space n × ℝ)) (hE : IsCompact E) (hF : IsCompact F)
    (hFtime : ∀ z ∈ F, z.2 ≤ tstar) :
    ∃ (ψ φ : ℕ → PParabolic.Space n × ℝ → ℝ) (S : Set (PParabolic.Space n × ℝ))
      (R b t₁ t₂ : ℝ), ∃ (_hR : 0 < R) (_hbsource : b < tstar) (_hbt : b < t₁) (_htt : t₁ ≤ t₂),
      IsCompact S ∧ E ∪ F ⊆ S ∧ S ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
        tsupport (ψ j) ⊆ S ∧ E ⊆ interior {z | ψ j z = h} ∧
        ∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j) ∧ HasCompactSupport (φ j) ∧
        tsupport (φ j) ⊆ S ∧ F ⊆ interior {z | φ j z = h} ∧
        (∀ z ∈ tsupport (φ j), z.2 < tstar+eta) ∧
        ∀ z, 0 ≤ φ j z ∧ φ j z ≤ h) ∧
      (∀ z, ∀ᶠ j in atTop,
        ψ j z = E.indicator (fun _ => h) z ∧
        φ j z = F.indicator (fun _ => h) z ∧
        max (ψ j z) (φ j z) = (E ∪ F).indicator (fun _ => h) z) ∧
      ∃ hφc : ∀ j, IsCompact (tsupport (φ j)),
        Tendsto (fun j => PParabolic.wholeSpaceCapacity hn p (tsupport (φ j)) h (hφc j) hh)
          atTop (𝓝 (PParabolic.wholeSpaceCapacity hn p F h hF hh)) ∧
      ∀ H : ℝ, t₂+1 < H →
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) h b H + 3
        let Ω := PParabolic.Analysis.Comparison.continuationCylinder L b
        let χ := fun j z => max (ψ j z) (φ j z)
        (0 < L ∧ E ∪ F ⊆ Ω) ∧
        (∀ j L', L ≤ L' → ∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioo b H,
          PParabolic.balayage p.val L b (ψ j) z =
            PParabolic.balayage p.val L' b (ψ j) z ∧
          PParabolic.balayage p.val L b (φ j) z =
            PParabolic.balayage p.val L' b (φ j) z ∧
          PParabolic.balayage p.val L b (χ j) z =
            PParabolic.balayage p.val L' b (χ j) z) ∧
        (∀ z ∈ Ω,
          Tendsto (fun j => PParabolic.balayage p.val L b (ψ j) z) atTop
            (𝓝 (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val Ω (E.indicator (fun _ => h)) z)) ∧
          Tendsto (fun j => PParabolic.balayage p.val L b (φ j) z) atTop
            (𝓝 (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val Ω (F.indicator (fun _ => h)) z)) ∧
          Tendsto (fun j => PParabolic.balayage p.val L b (χ j) z) atTop
            (𝓝 (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val Ω ((E ∪ F).indicator (fun _ => h)) z))) ∧
        (∀ᵐ z ∂volume.restrict Ω,
          Tendsto (fun j => PParabolic.balayage p.val L b (ψ j) z) atTop
            (𝓝 (PParabolic.balayage p.val L b (E.indicator (fun _ => h)) z)) ∧
          Tendsto (fun j => PParabolic.balayage p.val L b (φ j) z) atTop
            (𝓝 (PParabolic.balayage p.val L b (F.indicator (fun _ => h)) z)) ∧
          Tendsto (fun j => PParabolic.balayage p.val L b (χ j) z) atTop
            (𝓝 (PParabolic.balayage p.val L b ((E ∪ F).indicator (fun _ => h)) z))) ∧
        let K : Fin 3 → Set (PParabolic.Space n × ℝ) := ![E,F,E ∪ F]
        let obs : Fin 3 → ℕ → PParabolic.Space n × ℝ → ℝ := ![ψ,φ,χ]
        ∀ i : Fin 3,
          ∃ (U : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
            (Glim : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (ν : ℕ → Measure Ω) (μ : Measure Ω),
            (∀ j z, z ∈ Ω → PParabolic.balayage p.val L b (obs i j) z = (U j z : EReal)) ∧
            (∀ j, PParabolic.IsWeakSupersolutionWith p.val Ω (U j) (G j)) ∧
            (∀ j, IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j)) ∧
            (∀ j, ∀ v : PParabolic.Analysis.smoothTestSubmodule Ω,
              Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val (U j) (G j) v.val) (volume.restrict Ω) ∧
              Integrable (fun z : Ω => v.val z.val) (ν j) ∧
              (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val (U j) (G j) v.val z ∂volume.restrict Ω) =
                ∫ z : Ω, v.val z.val ∂ν j) ∧
            (∀ v : PParabolic.Analysis.smoothTestSubmodule Ω,
              Tendsto (fun j => ∫ z : Ω, v.val z.val ∂ν j) atTop (𝓝 (∫ z : Ω, v.val z.val ∂μ))) ∧
            PParabolic.IsWeakSupersolutionWith p.val Ω
              (fun z => (PParabolic.balayage p.val L b ((K i).indicator (fun _ => h)) z).toReal) Glim ∧
            IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
            (∀ v : PParabolic.Analysis.smoothTestSubmodule Ω,
              Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val
                (fun z => (PParabolic.balayage p.val L b ((K i).indicator (fun _ => h)) z).toReal) Glim v.val)
                  (volume.restrict Ω) ∧
              Integrable (fun z : Ω => v.val z.val) μ ∧
              (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val
                (fun z => (PParabolic.balayage p.val L b ((K i).indicator (fun _ => h)) z).toReal) Glim v.val z
                ∂volume.restrict Ω) = ∫ z : Ω, v.val z.val ∂μ) ∧
            μ.support ⊆ {z : Ω | z.val ∈ K i} := by
  classical
  obtain ⟨R0,b0,_hR0,ψ,φ,S,hS,_hSΩ,hψ,hφ,hdec,hψnear,hφnear,hχ,hχnear,hφc,hcap⟩ :=
    removal_whole_source_paired_cutoffs hn p tstar eta h heta hh E F hE hF hFtime
  let χ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => max (ψ j z) (φ j z)
  have hEFsub : E ∪ F ⊆ S := by
    intro z hz
    rcases hz with hzE | hzF
    · have hzEq := interior_subset ((hψ 0).2.2.2.1 hzE)
      have hzs : z ∈ Function.support (ψ 0) := by
        change ψ 0 z ≠ 0
        change ψ 0 z = h at hzEq
        rw [hzEq]; exact hh.ne'
      exact (hψ 0).2.2.1 (subset_tsupport (f := ψ 0) hzs)
    · have hzEq := interior_subset ((hφ 0).2.2.2.1 hzF)
      have hzs : z ∈ Function.support (φ 0) := by
        change φ 0 z ≠ 0
        change φ 0 z = h at hzEq
        rw [hzEq]; exact hh.ne'
      exact (hφ 0).2.2.1 (subset_tsupport (f := φ 0) hzs)
  obtain ⟨R,b,t₁,t₂,hR,hbstar,hbt,htt,hSbox⟩ := PParabolic.Capacity.Internal.Necessity.compact_source_stabilization_slab S hS tstar
  let b' : ℝ := min b (t₁-2)
  have hbsource : b' < tstar := (min_le_left b (t₁-2)).trans_lt hbstar
  let τ₁ : ℝ := t₁-1
  let τ₂ : ℝ := t₂+1
  have hbτ : b' < τ₁ := by dsimp [b',τ₁]; linarith [min_le_right b (t₁-2)]
  have hτt : τ₁ < t₁ := by dsimp [τ₁]; linarith
  have htτ : t₂ < τ₂ := by dsimp [τ₂]; linarith
  have hSbox' : S ⊆ PParabolic.euclideanBall (R+1) ×ˢ Ioo τ₁ τ₂ := by
    intro z hz
    have hh' := hSbox hz
    refine ⟨?_,?_,?_⟩
    · change PParabolic.spatialLength z.1 < R+1
      have hhR : PParabolic.spatialLength z.1 < R := hh'.1
      linarith
    · dsimp [τ₁]; linarith [hh'.2.1]
    · dsimp [τ₂]; linarith [hh'.2.2]
  have hχdec : ∀ z, Antitone (fun j => χ j z) := by
    intro z i j hij
    exact max_le_max ((hdec z).1 hij) ((hdec z).2 hij)
  have hψcontact (j : ℕ) : ∃ V, IsOpen V ∧ E ⊆ V ∧ ∀ z ∈ V, ψ j z = h := by
    refine ⟨interior {z | ψ j z = h},isOpen_interior,(hψ j).2.2.2.1,?_⟩
    intro z hz
    exact (show z ∈ {z | ψ j z = h} from interior_subset hz)
  have hφcontact (j : ℕ) : ∃ V, IsOpen V ∧ F ⊆ V ∧ ∀ z ∈ V, φ j z = h := by
    refine ⟨interior {z | φ j z = h},isOpen_interior,(hφ j).2.2.2.1,?_⟩
    intro z hz
    exact (show z ∈ {z | φ j z = h} from interior_subset hz)
  have hχcontact (j : ℕ) : ∃ V, IsOpen V ∧ E ∪ F ⊆ V ∧ ∀ z ∈ V, χ j z = h := by
    refine ⟨interior {z | χ j z = h},isOpen_interior,(hχ j).2.2.2.1,?_⟩
    intro z hz
    exact (show z ∈ {z | χ j z = h} from interior_subset hz)
  have hpoint (z : PParabolic.Space n × ℝ) : ∀ᶠ j in atTop,
      ψ j z = E.indicator (fun _ => h) z ∧
      φ j z = F.indicator (fun _ => h) z ∧
      max (ψ j z) (φ j z) = (E ∪ F).indicator (fun _ => h) z := by
    have hEevent : ∀ᶠ j in atTop, ψ j z = if z ∈ E then h else 0 := by
      by_cases hz : z ∈ E
      · apply Filter.Eventually.of_forall
        intro j
        have hh' := interior_subset ((hψ j).2.2.2.1 hz)
        change ψ j z = h at hh'
        simpa only [if_pos hz] using hh'
      · have hn := hψnear ({z}ᶜ) isClosed_singleton.isOpen_compl (by
          intro y hy
          simpa using (fun h' : y = z => hz (h' ▸ hy)))
        filter_upwards [hn] with j hj
        have hzout : z ∉ tsupport (ψ j) := fun hh' => (hj hh') (by simp)
        have hv : ψ j z = 0 := image_eq_zero_of_notMem_tsupport hzout
        simpa only [if_neg hz] using hv
    have hFevent : ∀ᶠ j in atTop, φ j z = if z ∈ F then h else 0 := by
      by_cases hz : z ∈ F
      · apply Filter.Eventually.of_forall
        intro j
        have hh' := interior_subset ((hφ j).2.2.2.1 hz)
        change φ j z = h at hh'
        simpa only [if_pos hz] using hh'
      · have hn := hφnear ({z}ᶜ) isClosed_singleton.isOpen_compl (by
          intro y hy
          simpa using (fun h' : y = z => hz (h' ▸ hy)))
        filter_upwards [hn] with j hj
        have hzout : z ∉ tsupport (φ j) := fun hh' => (hj hh') (by simp)
        have hv : φ j z = 0 := image_eq_zero_of_notMem_tsupport hzout
        simpa only [if_neg hz] using hv
    filter_upwards [hEevent,hFevent] with j he hf
    by_cases hez : z ∈ E <;> by_cases hfz : z ∈ F <;>
      simp [hez,hfz] at he hf ⊢ <;> simp [he,hf,hh.le]
  refine ⟨ψ,φ,S,R,b',t₁,t₂,hR,hbsource,hbτ.trans hτt,htt,hS,hEFsub,hSbox,hψ,hφ,hpoint,hφc,hcap,?_⟩
  intro H hH
  have hτH : τ₂ < H := by simpa only [τ₂] using hH
  have hEbox : E ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ := subset_union_left.trans (hEFsub.trans hSbox)
  have hFbox : F ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ := subset_union_right.trans (hEFsub.trans hSbox)
  have hUnionbox : E ∪ F ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ := hEFsub.trans hSbox
  have hSE := PParabolic.Capacity.Internal.Necessity.whole_space_compact_potential_stabilization_lemma hn p R h b' t₁ t₂ τ₁ τ₂ H
    hR hh hbτ hτt htt htτ hτH E hE hEbox S hS hSbox' ψ
    (fun j => (hψ j).1.continuous) (fun j => (hψ j).2.2.1)
    (fun j => (hψ j).2.2.2.2) hψcontact (fun j z => (hdec z).1 (Nat.le_succ j)) hψnear
  have hSF := PParabolic.Capacity.Internal.Necessity.whole_space_compact_potential_stabilization_lemma hn p R h b' t₁ t₂ τ₁ τ₂ H
    hR hh hbτ hτt htt htτ hτH F hF hFbox S hS hSbox' φ
    (fun j => (hφ j).1.continuous) (fun j => (hφ j).2.2.1)
    (fun j => (hφ j).2.2.2.2.2) hφcontact (fun j z => (hdec z).2 (Nat.le_succ j)) hφnear
  have hSU := PParabolic.Capacity.Internal.Necessity.whole_space_compact_potential_stabilization_lemma hn p R h b' t₁ t₂ τ₁ τ₂ H
    hR hh hbτ hτt htt htτ hτH (E ∪ F) (hE.union hF) hUnionbox S hS hSbox' χ
    (fun j => (hχ j).1) (fun j => (hχ j).2.2.1)
    (fun j => (hχ j).2.2.2.2) hχcontact (fun j z => hχdec z (Nat.le_succ j)) hχnear
  have hbH : b' < H := hbτ.trans (hτt.trans (lt_of_le_of_lt htt (htτ.trans hτH)))
  have hr := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property
    (R+1) h b' H hh.le hbH.le
  have hRL : R < PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) h b' H + 3 := by linarith
  have hpos : 0 < PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) h b' H + 3 := hR.trans hRL
  have hΩ : E ∪ F ⊆ PParabolic.Analysis.Comparison.continuationCylinder
      (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) h b' H + 3) b' := by
    intro z hz
    have hz' := hSbox (hEFsub hz)
    exact ⟨hz'.1.trans hRL,(hbτ.trans hτt).trans_le hz'.2.1⟩
  refine ⟨⟨hpos,hΩ⟩,?_,?_,?_,?_⟩
  · intro j L' hLL' z hz
    exact ⟨(hSE.1 j L' hLL').1 z hz,(hSF.1 j L' hLL').1 z hz,(hSU.1 j L' hLL').1 z hz⟩
  · intro z hz
    exact ⟨hSE.2.2.2.1 z hz,hSF.2.2.2.1 z hz,hSU.2.2.2.1 z hz⟩
  · filter_upwards [hSE.2.2.2.2.1,hSF.2.2.2.2.1,hSU.2.2.2.2.1] with z he hf hu
    exact ⟨he,hf,hu⟩
  · dsimp only
    intro i
    fin_cases i
    · obtain ⟨U,G,Glim,ν,μ,hP,hweak,hν,hνrep,hlim,hweakK,hμ,hreg,hμrep,hsupp,_rest⟩ := hSE.2.2.2.2.2
      exact ⟨U,G,Glim,ν,μ,hP,hweak,hν,hνrep,hlim,hweakK,hμ,hreg,hμrep,hsupp⟩
    · obtain ⟨U,G,Glim,ν,μ,hP,hweak,hν,hνrep,hlim,hweakK,hμ,hreg,hμrep,hsupp,_rest⟩ := hSF.2.2.2.2.2
      exact ⟨U,G,Glim,ν,μ,hP,hweak,hν,hνrep,hlim,hweakK,hμ,hreg,hμrep,hsupp⟩
    · obtain ⟨U,G,Glim,ν,μ,hP,hweak,hν,hνrep,hlim,hweakK,hμ,hreg,hμrep,hsupp,_rest⟩ := hSU.2.2.2.2.2
      exact ⟨U,G,Glim,ν,μ,hP,hweak,hν,hνrep,hlim,hweakK,hμ,hreg,hμrep,hsupp⟩

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter Wiener MeasureTheory Wiener.LocalEnergy.Weak
open Wiener.LocalEnergy.Degenerate Wiener.Comparison
open scoped Topology ENNReal

/-- The common source ball identifies the original compact potentials, and
their order and height bound hold throughout its continuation cylinder. -/
private theorem removal_whole_compact_aligned_order_height {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (tstar h : ℝ) (hh : 0 < h)
    (E F : Set (PParabolic.Space n × ℝ)) (hE : IsCompact E) (hF : IsCompact F)
    (hFtime : ∀ z ∈ F, z.2 ≤ tstar) :
    ∃ L b H : ℝ, 0 < L ∧ b < tstar ∧ b < H ∧
      E ∪ F ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H ∧
      ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder L b,
        let U := (PParabolic.balayage p.val L b (E.indicator (fun _ => h)) z).toReal
        let V := (PParabolic.balayage p.val L b ((E ∪ F).indicator (fun _ => h)) z).toReal
        0 ≤ U ∧ U ≤ V ∧ V ≤ h ∧ 0 ≤ V-U ∧ V-U ≤ h := by
  obtain ⟨ψ,φ,S,R,b,t₁,t₂,hR,hbstar,hbt,htt,hS,hEF,hSbox,hψ,hφ,hpoint,hφc,hcap,hlim⟩ :=
    removal_whole_three_compact_approximations_before hn p tstar 1 h (by norm_num) hh E F hE hF hFtime
  let H := t₂ + 2
  have htH : t₂ + 1 < H := by dsimp [H]; linarith
  let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) h b H + 3
  obtain ⟨⟨hL,_hEFΩ⟩,_hstab,_hred,_hae,_hmeasure⟩ := hlim H htH
  have hbH : b < H := by dsimp [H]; linarith [hbt,htt]
  have hd := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property (R+1) h b H hh.le hbH.le
  have hRL : R < L := by dsimp [L]; linarith
  have hEFQ : E ∪ F ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H := by
    intro y hy
    have hy' := hSbox (hEF hy)
    exact ⟨hy'.1.trans hRL,hbt.trans_le hy'.2.1,by dsimp [H]; linarith [hy'.2.2]⟩
  let d : PParabolic.CapacityDatum n := ⟨L,b,H,h,E,hL,hbH,hh,hE,subset_union_left.trans hEFQ⟩
  have hFQ : F ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d.radius) d.bottom d.top := subset_union_right.trans hEFQ
  have hord := PParabolic.Capacity.Internal.Necessity.removal_ball_compact_order_and_height hn p.val p.property d F hF hFQ
  refine ⟨L,b,H,hL,hbstar,hbH,hEFQ,?_⟩
  intro y hy
  simpa only [d,PParabolic.Capacity.obstacle] using hord y hy
end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter Wiener MeasureTheory Wiener.LocalEnergy.Weak
open Wiener.LocalEnergy.Degenerate Wiener.Comparison
open scoped Topology ENNReal

/-- The actual whole-space capacity of F agrees with the capacity in the
same stabilizing ball used for the compact-potential limit. -/
private theorem removal_whole_compact_aligned_capacity {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R h b t₁ t₂ H : ℝ) (hR : 0 < R) (hh : 0 < h)
    (hbt : b < t₁) (htt : t₁ ≤ t₂) (htH : t₂+1 < H)
    (F : Set (PParabolic.Space n × ℝ)) (hF : IsCompact F)
    (hFbox : F ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂) :
    let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) h b H + 3
    ∃ (hL : 0 < L) (hbH : b < H)
      (hFQ : F ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H),
      PParabolic.wholeSpaceCapacity hn p F h hF hh =
        PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property)
          ⟨L,b,H,h,F,hL,hbH,hh,hF,hFQ⟩ := by
  let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) h b H + 3
  have hbH : b < H := by linarith [hbt,htt,htH]
  have hrad := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property (R+1) h b H hh.le hbH.le
  have hRL : R < L := by dsimp [L]; linarith
  have hL : 0 < L := hR.trans hRL
  have hFQ : F ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H := by
    intro y hy
    have hy' := hFbox hy
    exact ⟨hy'.1.trans hRL,hbt.trans_le hy'.2.1,by linarith [hy'.2.2,htH]⟩
  let d : PParabolic.CapacityDatum n := ⟨L,b,H,h,F,hL,hbH,hh,hF,hFQ⟩
  obtain ⟨L₀,hL₀,hcapacity⟩ :=
    PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_large_compactData hn p R h b t₁ t₂ hR hh hbt htt F hF hFbox
  have hmono := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_mono p.val p.property (R+1) h b hh.le (show t₂+1 ≤ H by linarith)
  have hL₀L : L₀ ≤ L := by rw [hL₀]; dsimp [L]; linarith
  refine ⟨hL,hbH,hFQ,?_⟩
  exact (hcapacity d rfl rfl rfl hL₀L (by linarith)).1
end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter Wiener MeasureTheory Wiener.LocalEnergy.Weak
open Wiener.LocalEnergy.Degenerate Wiener.Comparison
open scoped Topology ENNReal

/-- Original source sets share a stabilizing ball on which the whole-space
capacity is the ball capacity and the compact potentials are ordered. -/
private theorem removal_whole_compact_source_order_capacity {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (tstar h : ℝ) (hh : 0 < h)
    (E F : Set (PParabolic.Space n × ℝ)) (hE : IsCompact E) (hF : IsCompact F)
    (hFtime : ∀ z ∈ F, z.2 ≤ tstar) :
    ∃ (L b H : ℝ) (hL : 0 < L) (hbH : b < H)
      (hEFQ : E ∪ F ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H), b < tstar ∧
      PParabolic.wholeSpaceCapacity hn p F h hF hh =
        PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property)
          ⟨L,b,H,h,F,hL,hbH,hh,hF,subset_union_right.trans hEFQ⟩ ∧
      ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder L b,
        let U := (PParabolic.balayage p.val L b (E.indicator (fun _ => h)) z).toReal
        let V := (PParabolic.balayage p.val L b ((E ∪ F).indicator (fun _ => h)) z).toReal
        0 ≤ U ∧ U ≤ V ∧ V ≤ h ∧ 0 ≤ V-U ∧ V-U ≤ h := by
  obtain ⟨ψ,φ,S,R,b,t₁,t₂,hR,hbstar,hbt,htt,hS,hEF,hSbox,hψ,hφ,hpoint,hφc,hcap,hlim⟩ :=
    removal_whole_three_compact_approximations_before hn p tstar 1 h (by norm_num) hh E F hE hF hFtime
  let H := t₂ + 2
  have htH : t₂+1 < H := by dsimp [H]; linarith
  let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) h b H + 3
  have hFbox : F ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ := subset_union_right.trans (hEF.trans hSbox)
  obtain ⟨hL,hbH,hFQ,hcapacity⟩ :=
    removal_whole_compact_aligned_capacity hn p R h b t₁ t₂ H hR hh hbt htt htH F hF hFbox
  have hrad := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property (R+1) h b H hh.le hbH.le
  have hRL : R < L := by dsimp [L]; linarith
  have hEFQ : E ∪ F ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H := by
    intro y hy
    have hy' := hSbox (hEF hy)
    exact ⟨hy'.1.trans hRL,hbt.trans_le hy'.2.1,by dsimp [H]; linarith [hy'.2.2]⟩
  let d : PParabolic.CapacityDatum n := ⟨L,b,H,h,E,hL,hbH,hh,hE,subset_union_left.trans hEFQ⟩
  have hord := PParabolic.Capacity.Internal.Necessity.removal_ball_compact_order_and_height hn p.val p.property d F hF (subset_union_right.trans hEFQ)
  refine ⟨L,b,H,hL,hbH,hEFQ,hbstar,?_,?_⟩
  · exact hcapacity
  · intro y hy
    simpa only [d,PParabolic.Capacity.obstacle] using hord y hy
end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter Wiener MeasureTheory Wiener.LocalEnergy.Weak
open Wiener.LocalEnergy.Degenerate Wiener.Comparison
open scoped Topology ENNReal

/-- Whole-space compact removal estimates on a common stabilizing ball. -/
private theorem removal_whole_compact_limit_source {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (tstar h : ℝ) (hh : 0 < h)
      (E F : Set (PParabolic.Space n × ℝ)) (_hE : IsCompact E) (hF : IsCompact F)
      (_hFtime : ∀ z ∈ F, z.2 ≤ tstar),
    ∃ (L b H : ℝ) (_hL : 0 < L) (_hbH : b < H),
      b < tstar ∧ E ∪ F ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H ∧
      let U := fun z => (PParabolic.balayage p.val L b (E.indicator (fun _ => h)) z).toReal
      let V := fun z => (PParabolic.balayage p.val L b ((E ∪ F).indicator (fun _ => h)) z).toReal
      (∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder L b, tstar < z.2 →
        0 ≤ V z-U z ∧ V z-U z ≤ min h
          (C*(PParabolic.wholeSpaceCapacity hn p F h hF hh).toReal^
            (p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val)) *
            (z.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val.val-2)+p.val.val)))) ∧
      (∀ᵐ t ∂volume.restrict (Ioi b),
        (∫⁻ x in PParabolic.euclideanBall L, ENNReal.ofReal (V (x,t)-U (x,t))) ≤
          PParabolic.wholeSpaceCapacity hn p F h hF hh) ∧
      (∀ (eta : ℝ), 0 < eta →
        ∃ (ψ φ : ℕ → PParabolic.Space n × ℝ → ℝ) (S : Set (PParabolic.Space n × ℝ))
      (R b t₁ t₂ : ℝ), ∃ (_hR : 0 < R) (_hbsource : b < tstar) (_hbt : b < t₁) (_htt : t₁ ≤ t₂),
      IsCompact S ∧ E ∪ F ⊆ S ∧ S ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
        tsupport (ψ j) ⊆ S ∧ E ⊆ interior {z | ψ j z = h} ∧
        ∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j) ∧ HasCompactSupport (φ j) ∧
        tsupport (φ j) ⊆ S ∧ F ⊆ interior {z | φ j z = h} ∧
        (∀ z ∈ tsupport (φ j), z.2 < tstar+eta) ∧
        ∀ z, 0 ≤ φ j z ∧ φ j z ≤ h) ∧
      (∀ z, ∀ᶠ j in atTop,
        ψ j z = E.indicator (fun _ => h) z ∧
        φ j z = F.indicator (fun _ => h) z ∧
        max (ψ j z) (φ j z) = (E ∪ F).indicator (fun _ => h) z) ∧
      ∃ hφc : ∀ j, IsCompact (tsupport (φ j)),
        Tendsto (fun j => PParabolic.wholeSpaceCapacity hn p (tsupport (φ j)) h (hφc j) hh)
          atTop (𝓝 (PParabolic.wholeSpaceCapacity hn p F h hF hh)) ∧
      ∀ H : ℝ, t₂+1 < H →
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) h b H + 3
        let Ω := PParabolic.Analysis.Comparison.continuationCylinder L b
        let χ := fun j z => max (ψ j z) (φ j z)
        (0 < L ∧ E ∪ F ⊆ Ω) ∧
        (∀ j L', L ≤ L' → ∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioo b H,
          PParabolic.balayage p.val L b (ψ j) z =
            PParabolic.balayage p.val L' b (ψ j) z ∧
          PParabolic.balayage p.val L b (φ j) z =
            PParabolic.balayage p.val L' b (φ j) z ∧
          PParabolic.balayage p.val L b (χ j) z =
            PParabolic.balayage p.val L' b (χ j) z) ∧
        (∀ z ∈ Ω,
          Tendsto (fun j => PParabolic.balayage p.val L b (ψ j) z) atTop
            (𝓝 (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val Ω (E.indicator (fun _ => h)) z)) ∧
          Tendsto (fun j => PParabolic.balayage p.val L b (φ j) z) atTop
            (𝓝 (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val Ω (F.indicator (fun _ => h)) z)) ∧
          Tendsto (fun j => PParabolic.balayage p.val L b (χ j) z) atTop
            (𝓝 (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val Ω ((E ∪ F).indicator (fun _ => h)) z))) ∧
        (∀ᵐ z ∂volume.restrict Ω,
          Tendsto (fun j => PParabolic.balayage p.val L b (ψ j) z) atTop
            (𝓝 (PParabolic.balayage p.val L b (E.indicator (fun _ => h)) z)) ∧
          Tendsto (fun j => PParabolic.balayage p.val L b (φ j) z) atTop
            (𝓝 (PParabolic.balayage p.val L b (F.indicator (fun _ => h)) z)) ∧
          Tendsto (fun j => PParabolic.balayage p.val L b (χ j) z) atTop
            (𝓝 (PParabolic.balayage p.val L b ((E ∪ F).indicator (fun _ => h)) z))) ∧
        let K : Fin 3 → Set (PParabolic.Space n × ℝ) := ![E,F,E ∪ F]
        let obs : Fin 3 → ℕ → PParabolic.Space n × ℝ → ℝ := ![ψ,φ,χ]
        ∀ i : Fin 3,
          ∃ (U : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
            (Glim : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (ν : ℕ → Measure Ω) (μ : Measure Ω),
            (∀ j z, z ∈ Ω → PParabolic.balayage p.val L b (obs i j) z = (U j z : EReal)) ∧
            (∀ j, PParabolic.IsWeakSupersolutionWith p.val Ω (U j) (G j)) ∧
            (∀ j, IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j)) ∧
            (∀ j, ∀ v : PParabolic.Analysis.smoothTestSubmodule Ω,
              Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val (U j) (G j) v.val) (volume.restrict Ω) ∧
              Integrable (fun z : Ω => v.val z.val) (ν j) ∧
              (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val (U j) (G j) v.val z ∂volume.restrict Ω) =
                ∫ z : Ω, v.val z.val ∂ν j) ∧
            (∀ v : PParabolic.Analysis.smoothTestSubmodule Ω,
              Tendsto (fun j => ∫ z : Ω, v.val z.val ∂ν j) atTop (𝓝 (∫ z : Ω, v.val z.val ∂μ))) ∧
            PParabolic.IsWeakSupersolutionWith p.val Ω
              (fun z => (PParabolic.balayage p.val L b ((K i).indicator (fun _ => h)) z).toReal) Glim ∧
            IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
            (∀ v : PParabolic.Analysis.smoothTestSubmodule Ω,
              Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val
                (fun z => (PParabolic.balayage p.val L b ((K i).indicator (fun _ => h)) z).toReal) Glim v.val)
                  (volume.restrict Ω) ∧
              Integrable (fun z : Ω => v.val z.val) μ ∧
              (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val
                (fun z => (PParabolic.balayage p.val L b ((K i).indicator (fun _ => h)) z).toReal) Glim v.val z
                ∂volume.restrict Ω) = ∫ z : Ω, v.val z.val ∂μ) ∧
            μ.support ⊆ {z : Ω | z.val ∈ K i}) := by
  obtain ⟨C,hC,hball⟩ := PParabolic.Boundary.Internal.Necessity.removal_ball_compact_limit hn p.val p.property
  refine ⟨C,hC,?_⟩
  intro tstar h hh E F hE hF hFtime
  obtain ⟨L,b,H,hL,hbH,hEFQ,hbstar,hcapacity,horder⟩ :=
    removal_whole_compact_source_order_capacity hn p tstar h hh E F hE hF hFtime
  let d : PParabolic.CapacityDatum n := ⟨L,b,H,h,E,hL,hbH,hh,hE,subset_union_left.trans hEFQ⟩
  have hFQ : F ⊆ PParabolic.Capacity.cylinder d := subset_union_right.trans hEFQ
  have he := hball d F hF hFQ tstar hFtime
  refine ⟨L,b,H,hL,hbH,hbstar,hEFQ,?_,?_,?_⟩
  · intro y hy ht
    have hpnt := he.1 y hy ht
    simpa only [d,PParabolic.Capacity.obstacle,← hcapacity] using hpnt
  · let B : ℝ := max H (tstar+1)
    let T : ℕ → ℝ := fun j => B+(j:ℝ)+1
    have hTH (j : ℕ) : H < T j := by
      dsimp [T,B]
      have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg j
      linarith [le_max_left H (tstar+1)]
    have htT (j : ℕ) : tstar+1 < T j := by
      dsimp [T,B]
      have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg j
      linarith [le_max_right H (tstar+1)]
    have hmass (j : ℕ) : ∀ᵐ t ∂volume,
        t ∈ Ioo b (T j) →
          (∫⁻ x in PParabolic.euclideanBall L, ENNReal.ofReal
            ((PParabolic.balayage p.val L b ((E ∪ F).indicator (fun _ => h)) (x,t)).toReal -
              (PParabolic.balayage p.val L b (E.indicator (fun _ => h)) (x,t)).toReal)) ≤
            PParabolic.wholeSpaceCapacity hn p F h hF hh := by
      apply (ae_restrict_iff' measurableSet_Ioo).1
      have h := PParabolic.Boundary.Internal.Necessity.removal_ball_compact_l1_finite hn p.val p.property d F hF hFQ tstar (T j) hFtime (hTH j) (htT j)
      simpa only [d,PParabolic.Capacity.obstacle,← hcapacity] using h
    apply (ae_restrict_iff' measurableSet_Ioi).2
    filter_upwards [ae_all_iff.mpr hmass] with t ht hbt
    obtain ⟨j,hj⟩ := exists_nat_gt (t-B)
    have htj : t < T j := by dsimp [T]; linarith
    exact ht j ⟨hbt,htj⟩
  · intro eta heta
    exact removal_whole_three_compact_approximations_before hn p tstar eta h heta hh E F hE hF hFtime
end Wiener.Necessity


namespace Wiener.Necessity
open Set Filter Wiener MeasureTheory
open scoped Topology ENNReal ContDiff

/-- Decreasing nonnegative outer cutoffs have decreasing compact supports
whose intersection is their contact set. -/
private theorem removal_decreasing_source_supports {n : ℕ}
    (h : ℝ) (hh : 0 < h) (K : Set (PParabolic.Space n × ℝ))
    (f : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hc : ∀ j, HasCompactSupport (f j))
    (hnonneg : ∀ j z, 0 ≤ f j z)
    (hdec : ∀ z, Antitone (fun j => f j z))
    (hcontact : ∀ j, K ⊆ interior {z | f j z = h})
    (hnear : ∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → K ⊆ O →
      ∀ᶠ j in atTop, tsupport (f j) ⊆ O) :
    (∀ j, IsCompact (tsupport (f j))) ∧
      (∀ j, K ⊆ interior (tsupport (f j))) ∧
      Antitone (fun j => tsupport (f j)) ∧ (⋂ j, tsupport (f j)) = K := by
  refine ⟨fun j => (hc j).isCompact,?_,?_,?_⟩
  · intro j
    apply (hcontact j).trans
    apply interior_mono
    intro z hz
    apply subset_tsupport
    change f j z ≠ 0
    change f j z = h at hz
    rw [hz]
    exact hh.ne'
  · intro i j hij
    apply closure_mono
    intro z hz
    change f j z ≠ 0 at hz
    change f i z ≠ 0
    have hp : 0 < f j z := lt_of_le_of_ne (hnonneg j z) (Ne.symm hz)
    exact ne_of_gt (hp.trans_le (hdec z hij))
  · apply Subset.antisymm
    · intro z hz
      by_contra hzK
      have hsub : K ⊆ ({z}ᶜ : Set (PParabolic.Space n × ℝ)) := by
        intro y hy heq
        exact hzK (by simpa only [mem_singleton_iff] using heq ▸ hy)
      obtain ⟨j,hj⟩ := (hnear ({z}ᶜ) isOpen_compl_singleton hsub).exists
      exact (hj (mem_iInter.mp hz j)) (by simp)
    · intro z hz
      apply mem_iInter.mpr
      intro j
      apply subset_tsupport
      change f j z ≠ 0
      have hz' := interior_subset (hcontact j hz)
      change f j z = h at hz'
      rw [hz']
      exact hh.ne'
end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter Wiener MeasureTheory
open scoped Topology ENNReal ContDiff
private theorem removal_whole_three_compact_approximations_nested {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (tstar eta h : ℝ) (heta : 0 < eta) (hh : 0 < h)
    (E F : Set (PParabolic.Space n × ℝ)) (hE : IsCompact E) (hF : IsCompact F)
    (hFtime : ∀ z ∈ F, z.2 ≤ tstar) :
    ∃ (ψ φ : ℕ → PParabolic.Space n × ℝ → ℝ) (S : Set (PParabolic.Space n × ℝ))
      (R b t₁ t₂ : ℝ), ∃ (_hR : 0 < R) (_hbsource : b < tstar) (_hbt : b < t₁) (_htt : t₁ ≤ t₂),
      IsCompact S ∧ E ∪ F ⊆ S ∧ S ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
        tsupport (ψ j) ⊆ S ∧ E ⊆ interior {z | ψ j z = h} ∧
        ∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j) ∧ HasCompactSupport (φ j) ∧
        tsupport (φ j) ⊆ S ∧ F ⊆ interior {z | φ j z = h} ∧
        (∀ z ∈ tsupport (φ j), z.2 < tstar+eta) ∧
        ∀ z, 0 ≤ φ j z ∧ φ j z ≤ h) ∧
      (∀ z, Antitone (fun j => ψ j z) ∧ Antitone (fun j => φ j z) ∧
        Antitone (fun j => max (ψ j z) (φ j z))) ∧
      ((∀ j, IsCompact (tsupport (ψ j))) ∧ (∀ j, E ⊆ interior (tsupport (ψ j))) ∧
        Antitone (fun j => tsupport (ψ j)) ∧
        (⋂ j, tsupport (ψ j)) = E) ∧
      ((∀ j, IsCompact (tsupport (φ j))) ∧ (∀ j, F ⊆ interior (tsupport (φ j))) ∧
        Antitone (fun j => tsupport (φ j)) ∧
        (⋂ j, tsupport (φ j)) = F) ∧
      ((∀ j, IsCompact (tsupport (fun z => max (ψ j z) (φ j z)))) ∧
        (∀ j, E ∪ F ⊆ interior (tsupport (fun z => max (ψ j z) (φ j z)))) ∧
        Antitone (fun j => tsupport (fun z => max (ψ j z) (φ j z))) ∧
        (⋂ j, tsupport (fun z => max (ψ j z) (φ j z))) = E ∪ F) ∧
      (∀ z, ∀ᶠ j in atTop,
        ψ j z = E.indicator (fun _ => h) z ∧
        φ j z = F.indicator (fun _ => h) z ∧
        max (ψ j z) (φ j z) = (E ∪ F).indicator (fun _ => h) z) ∧
      ∃ hφc : ∀ j, IsCompact (tsupport (φ j)),
        Tendsto (fun j => PParabolic.wholeSpaceCapacity hn p (tsupport (φ j)) h (hφc j) hh)
          atTop (𝓝 (PParabolic.wholeSpaceCapacity hn p F h hF hh)) ∧
      ∀ H : ℝ, t₂+1 < H →
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) h b H + 3
        let Ω := PParabolic.Analysis.Comparison.continuationCylinder L b
        let χ := fun j z => max (ψ j z) (φ j z)
        (0 < L ∧ E ∪ F ⊆ Ω) ∧
        (∀ j L', L ≤ L' → ∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioo b H,
          PParabolic.balayage p.val L b (ψ j) z =
            PParabolic.balayage p.val L' b (ψ j) z ∧
          PParabolic.balayage p.val L b (φ j) z =
            PParabolic.balayage p.val L' b (φ j) z ∧
          PParabolic.balayage p.val L b (χ j) z =
            PParabolic.balayage p.val L' b (χ j) z) ∧
        (∀ z ∈ Ω,
          Tendsto (fun j => PParabolic.balayage p.val L b (ψ j) z) atTop
            (𝓝 (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val Ω (E.indicator (fun _ => h)) z)) ∧
          Tendsto (fun j => PParabolic.balayage p.val L b (φ j) z) atTop
            (𝓝 (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val Ω (F.indicator (fun _ => h)) z)) ∧
          Tendsto (fun j => PParabolic.balayage p.val L b (χ j) z) atTop
            (𝓝 (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val Ω ((E ∪ F).indicator (fun _ => h)) z))) ∧
        (∀ᵐ z ∂volume.restrict Ω,
          Tendsto (fun j => PParabolic.balayage p.val L b (ψ j) z) atTop
            (𝓝 (PParabolic.balayage p.val L b (E.indicator (fun _ => h)) z)) ∧
          Tendsto (fun j => PParabolic.balayage p.val L b (φ j) z) atTop
            (𝓝 (PParabolic.balayage p.val L b (F.indicator (fun _ => h)) z)) ∧
          Tendsto (fun j => PParabolic.balayage p.val L b (χ j) z) atTop
            (𝓝 (PParabolic.balayage p.val L b ((E ∪ F).indicator (fun _ => h)) z))) ∧
        let K : Fin 3 → Set (PParabolic.Space n × ℝ) := ![E,F,E ∪ F]
        let obs : Fin 3 → ℕ → PParabolic.Space n × ℝ → ℝ := ![ψ,φ,χ]
        ∀ i : Fin 3,
          ∃ (U : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
            (Glim : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (ν : ℕ → Measure Ω) (μ : Measure Ω),
            (∀ j z, z ∈ Ω → PParabolic.balayage p.val L b (obs i j) z = (U j z : EReal)) ∧
            (∀ j, PParabolic.IsWeakSupersolutionWith p.val Ω (U j) (G j)) ∧
            (∀ j, IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j)) ∧
            (∀ j, ∀ v : PParabolic.Analysis.smoothTestSubmodule Ω,
              Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val (U j) (G j) v.val) (volume.restrict Ω) ∧
              Integrable (fun z : Ω => v.val z.val) (ν j) ∧
              (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val (U j) (G j) v.val z ∂volume.restrict Ω) =
                ∫ z : Ω, v.val z.val ∂ν j) ∧
            (∀ v : PParabolic.Analysis.smoothTestSubmodule Ω,
              Tendsto (fun j => ∫ z : Ω, v.val z.val ∂ν j) atTop (𝓝 (∫ z : Ω, v.val z.val ∂μ))) ∧
            PParabolic.IsWeakSupersolutionWith p.val Ω
              (fun z => (PParabolic.balayage p.val L b ((K i).indicator (fun _ => h)) z).toReal) Glim ∧
            IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
            (∀ v : PParabolic.Analysis.smoothTestSubmodule Ω,
              Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val
                (fun z => (PParabolic.balayage p.val L b ((K i).indicator (fun _ => h)) z).toReal) Glim v.val)
                  (volume.restrict Ω) ∧
              Integrable (fun z : Ω => v.val z.val) μ ∧
              (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val
                (fun z => (PParabolic.balayage p.val L b ((K i).indicator (fun _ => h)) z).toReal) Glim v.val z
                ∂volume.restrict Ω) = ∫ z : Ω, v.val z.val ∂μ) ∧
            μ.support ⊆ {z : Ω | z.val ∈ K i} := by
  classical
  obtain ⟨R0,b0,_hR0,ψ,φ,S,hS,_hSΩ,hψ,hφ,hdec,hψnear,hφnear,hχ,hχnear,hφc,hcap⟩ :=
    removal_whole_source_paired_cutoffs hn p tstar eta h heta hh E F hE hF hFtime
  let χ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => max (ψ j z) (φ j z)
  have hEFsub : E ∪ F ⊆ S := by
    intro z hz
    rcases hz with hzE | hzF
    · have hzEq := interior_subset ((hψ 0).2.2.2.1 hzE)
      have hzs : z ∈ Function.support (ψ 0) := by
        change ψ 0 z ≠ 0
        change ψ 0 z = h at hzEq
        rw [hzEq]; exact hh.ne'
      exact (hψ 0).2.2.1 (subset_tsupport (f := ψ 0) hzs)
    · have hzEq := interior_subset ((hφ 0).2.2.2.1 hzF)
      have hzs : z ∈ Function.support (φ 0) := by
        change φ 0 z ≠ 0
        change φ 0 z = h at hzEq
        rw [hzEq]; exact hh.ne'
      exact (hφ 0).2.2.1 (subset_tsupport (f := φ 0) hzs)
  obtain ⟨R,b,t₁,t₂,hR,hbstar,hbt,htt,hSbox⟩ := PParabolic.Capacity.Internal.Necessity.compact_source_stabilization_slab S hS tstar
  let b' : ℝ := min b (t₁-2)
  have hbsource : b' < tstar := (min_le_left b (t₁-2)).trans_lt hbstar
  let τ₁ : ℝ := t₁-1
  let τ₂ : ℝ := t₂+1
  have hbτ : b' < τ₁ := by dsimp [b',τ₁]; linarith [min_le_right b (t₁-2)]
  have hτt : τ₁ < t₁ := by dsimp [τ₁]; linarith
  have htτ : t₂ < τ₂ := by dsimp [τ₂]; linarith
  have hSbox' : S ⊆ PParabolic.euclideanBall (R+1) ×ˢ Ioo τ₁ τ₂ := by
    intro z hz
    have hh' := hSbox hz
    refine ⟨?_,?_,?_⟩
    · change PParabolic.spatialLength z.1 < R+1
      have hhR : PParabolic.spatialLength z.1 < R := hh'.1
      linarith
    · dsimp [τ₁]; linarith [hh'.2.1]
    · dsimp [τ₂]; linarith [hh'.2.2]
  have hχdec : ∀ z, Antitone (fun j => χ j z) := by
    intro z i j hij
    exact max_le_max ((hdec z).1 hij) ((hdec z).2 hij)
  have hψnest := removal_decreasing_source_supports h hh E ψ
    (fun j => (hψ j).2.1) (fun j z => ((hψ j).2.2.2.2 z).1)
    (fun z => (hdec z).1) (fun j => (hψ j).2.2.2.1) hψnear
  have hφnest := removal_decreasing_source_supports h hh F φ
    (fun j => (hφ j).2.1) (fun j z => ((hφ j).2.2.2.2.2 z).1)
    (fun z => (hdec z).2) (fun j => (hφ j).2.2.2.1) hφnear
  have hχnest := removal_decreasing_source_supports h hh (E ∪ F) χ
    (fun j => (hχ j).2.1) (fun j z => ((hχ j).2.2.2.2 z).1)
    hχdec (fun j => (hχ j).2.2.2.1) hχnear
  have hψcontact (j : ℕ) : ∃ V, IsOpen V ∧ E ⊆ V ∧ ∀ z ∈ V, ψ j z = h := by
    refine ⟨interior {z | ψ j z = h},isOpen_interior,(hψ j).2.2.2.1,?_⟩
    intro z hz
    exact (show z ∈ {z | ψ j z = h} from interior_subset hz)
  have hφcontact (j : ℕ) : ∃ V, IsOpen V ∧ F ⊆ V ∧ ∀ z ∈ V, φ j z = h := by
    refine ⟨interior {z | φ j z = h},isOpen_interior,(hφ j).2.2.2.1,?_⟩
    intro z hz
    exact (show z ∈ {z | φ j z = h} from interior_subset hz)
  have hχcontact (j : ℕ) : ∃ V, IsOpen V ∧ E ∪ F ⊆ V ∧ ∀ z ∈ V, χ j z = h := by
    refine ⟨interior {z | χ j z = h},isOpen_interior,(hχ j).2.2.2.1,?_⟩
    intro z hz
    exact (show z ∈ {z | χ j z = h} from interior_subset hz)
  have hpoint (z : PParabolic.Space n × ℝ) : ∀ᶠ j in atTop,
      ψ j z = E.indicator (fun _ => h) z ∧
      φ j z = F.indicator (fun _ => h) z ∧
      max (ψ j z) (φ j z) = (E ∪ F).indicator (fun _ => h) z := by
    have hEevent : ∀ᶠ j in atTop, ψ j z = if z ∈ E then h else 0 := by
      by_cases hz : z ∈ E
      · apply Filter.Eventually.of_forall
        intro j
        have hh' := interior_subset ((hψ j).2.2.2.1 hz)
        change ψ j z = h at hh'
        simpa only [if_pos hz] using hh'
      · have hn := hψnear ({z}ᶜ) isClosed_singleton.isOpen_compl (by
          intro y hy
          simpa using (fun h' : y = z => hz (h' ▸ hy)))
        filter_upwards [hn] with j hj
        have hzout : z ∉ tsupport (ψ j) := fun hh' => (hj hh') (by simp)
        have hv : ψ j z = 0 := image_eq_zero_of_notMem_tsupport hzout
        simpa only [if_neg hz] using hv
    have hFevent : ∀ᶠ j in atTop, φ j z = if z ∈ F then h else 0 := by
      by_cases hz : z ∈ F
      · apply Filter.Eventually.of_forall
        intro j
        have hh' := interior_subset ((hφ j).2.2.2.1 hz)
        change φ j z = h at hh'
        simpa only [if_pos hz] using hh'
      · have hn := hφnear ({z}ᶜ) isClosed_singleton.isOpen_compl (by
          intro y hy
          simpa using (fun h' : y = z => hz (h' ▸ hy)))
        filter_upwards [hn] with j hj
        have hzout : z ∉ tsupport (φ j) := fun hh' => (hj hh') (by simp)
        have hv : φ j z = 0 := image_eq_zero_of_notMem_tsupport hzout
        simpa only [if_neg hz] using hv
    filter_upwards [hEevent,hFevent] with j he hf
    by_cases hez : z ∈ E <;> by_cases hfz : z ∈ F <;>
      simp [hez,hfz] at he hf ⊢ <;> simp [he,hf,hh.le]
  refine ⟨ψ,φ,S,R,b',t₁,t₂,hR,hbsource,hbτ.trans hτt,htt,hS,hEFsub,hSbox,hψ,hφ,(fun z => ⟨(hdec z).1,(hdec z).2,hχdec z⟩),hψnest,hφnest,hχnest,hpoint,hφc,hcap,?_⟩
  intro H hH
  have hτH : τ₂ < H := by simpa only [τ₂] using hH
  have hEbox : E ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ := subset_union_left.trans (hEFsub.trans hSbox)
  have hFbox : F ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ := subset_union_right.trans (hEFsub.trans hSbox)
  have hUnionbox : E ∪ F ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ := hEFsub.trans hSbox
  have hSE := PParabolic.Capacity.Internal.Necessity.whole_space_compact_potential_stabilization_lemma hn p R h b' t₁ t₂ τ₁ τ₂ H
    hR hh hbτ hτt htt htτ hτH E hE hEbox S hS hSbox' ψ
    (fun j => (hψ j).1.continuous) (fun j => (hψ j).2.2.1)
    (fun j => (hψ j).2.2.2.2) hψcontact (fun j z => (hdec z).1 (Nat.le_succ j)) hψnear
  have hSF := PParabolic.Capacity.Internal.Necessity.whole_space_compact_potential_stabilization_lemma hn p R h b' t₁ t₂ τ₁ τ₂ H
    hR hh hbτ hτt htt htτ hτH F hF hFbox S hS hSbox' φ
    (fun j => (hφ j).1.continuous) (fun j => (hφ j).2.2.1)
    (fun j => (hφ j).2.2.2.2.2) hφcontact (fun j z => (hdec z).2 (Nat.le_succ j)) hφnear
  have hSU := PParabolic.Capacity.Internal.Necessity.whole_space_compact_potential_stabilization_lemma hn p R h b' t₁ t₂ τ₁ τ₂ H
    hR hh hbτ hτt htt htτ hτH (E ∪ F) (hE.union hF) hUnionbox S hS hSbox' χ
    (fun j => (hχ j).1) (fun j => (hχ j).2.2.1)
    (fun j => (hχ j).2.2.2.2) hχcontact (fun j z => hχdec z (Nat.le_succ j)) hχnear
  have hbH : b' < H := hbτ.trans (hτt.trans (lt_of_le_of_lt htt (htτ.trans hτH)))
  have hr := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property
    (R+1) h b' H hh.le hbH.le
  have hRL : R < PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) h b' H + 3 := by linarith
  have hpos : 0 < PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) h b' H + 3 := hR.trans hRL
  have hΩ : E ∪ F ⊆ PParabolic.Analysis.Comparison.continuationCylinder
      (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) h b' H + 3) b' := by
    intro z hz
    have hz' := hSbox (hEFsub hz)
    exact ⟨hz'.1.trans hRL,(hbτ.trans hτt).trans_le hz'.2.1⟩
  refine ⟨⟨hpos,hΩ⟩,?_,?_,?_,?_⟩
  · intro j L' hLL' z hz
    exact ⟨(hSE.1 j L' hLL').1 z hz,(hSF.1 j L' hLL').1 z hz,(hSU.1 j L' hLL').1 z hz⟩
  · intro z hz
    exact ⟨hSE.2.2.2.1 z hz,hSF.2.2.2.1 z hz,hSU.2.2.2.1 z hz⟩
  · filter_upwards [hSE.2.2.2.2.1,hSF.2.2.2.2.1,hSU.2.2.2.2.1] with z he hf hu
    exact ⟨he,hf,hu⟩
  · dsimp only
    intro i
    fin_cases i
    · obtain ⟨U,G,Glim,ν,μ,hP,hweak,hν,hνrep,hlim,hweakK,hμ,hreg,hμrep,hsupp,_rest⟩ := hSE.2.2.2.2.2
      exact ⟨U,G,Glim,ν,μ,hP,hweak,hν,hνrep,hlim,hweakK,hμ,hreg,hμrep,hsupp⟩
    · obtain ⟨U,G,Glim,ν,μ,hP,hweak,hν,hνrep,hlim,hweakK,hμ,hreg,hμrep,hsupp,_rest⟩ := hSF.2.2.2.2.2
      exact ⟨U,G,Glim,ν,μ,hP,hweak,hν,hνrep,hlim,hweakK,hμ,hreg,hμrep,hsupp⟩
    · obtain ⟨U,G,Glim,ν,μ,hP,hweak,hν,hνrep,hlim,hweakK,hμ,hreg,hμrep,hsupp,_rest⟩ := hSU.2.2.2.2.2
      exact ⟨U,G,Glim,ν,μ,hP,hweak,hν,hνrep,hlim,hweakK,hμ,hreg,hμrep,hsupp⟩

end Wiener.Necessity

namespace Wiener.Necessity
open Set Filter Wiener MeasureTheory
open scoped Topology ENNReal ContDiff
private theorem removal_whole_three_compact_approximations_fixed_start {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) (R0 b tstar eta h : ℝ) (heta : 0 < eta) (hh : 0 < h) (hbstar : b < tstar)
    (E F : Set (PParabolic.Space n × ℝ)) (hE : IsCompact E) (hF : IsCompact F)
    (hFtime : ∀ z ∈ F, z.2 ≤ tstar)
    (hEΩ : E ⊆ PParabolic.Analysis.Comparison.continuationCylinder R0 b)
    (hFΩ : F ⊆ PParabolic.Analysis.Comparison.continuationCylinder R0 b) :
    ∃ (ψ φ : ℕ → PParabolic.Space n × ℝ → ℝ) (S : Set (PParabolic.Space n × ℝ))
      (R t₁ t₂ : ℝ), ∃ (_hR : 0 < R) (_hbsource : b < tstar) (_hbt : b < t₁) (_htt : t₁ ≤ t₂),
      IsCompact S ∧ E ∪ F ⊆ S ∧ S ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
        tsupport (ψ j) ⊆ S ∧ E ⊆ interior {z | ψ j z = h} ∧
        ∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j) ∧ HasCompactSupport (φ j) ∧
        tsupport (φ j) ⊆ S ∧ F ⊆ interior {z | φ j z = h} ∧
        (∀ z ∈ tsupport (φ j), z.2 < tstar+eta) ∧
        ∀ z, 0 ≤ φ j z ∧ φ j z ≤ h) ∧
      (∀ z, Antitone (fun j => ψ j z) ∧ Antitone (fun j => φ j z) ∧
        Antitone (fun j => max (ψ j z) (φ j z))) ∧
      ((∀ j, IsCompact (tsupport (ψ j))) ∧ (∀ j, E ⊆ interior (tsupport (ψ j))) ∧
        Antitone (fun j => tsupport (ψ j)) ∧
        (⋂ j, tsupport (ψ j)) = E) ∧
      ((∀ j, IsCompact (tsupport (φ j))) ∧ (∀ j, F ⊆ interior (tsupport (φ j))) ∧
        Antitone (fun j => tsupport (φ j)) ∧
        (⋂ j, tsupport (φ j)) = F) ∧
      ((∀ j, IsCompact (tsupport (fun z => max (ψ j z) (φ j z)))) ∧
        (∀ j, E ∪ F ⊆ interior (tsupport (fun z => max (ψ j z) (φ j z)))) ∧
        Antitone (fun j => tsupport (fun z => max (ψ j z) (φ j z))) ∧
        (⋂ j, tsupport (fun z => max (ψ j z) (φ j z))) = E ∪ F) ∧
      (∀ z, ∀ᶠ j in atTop,
        ψ j z = E.indicator (fun _ => h) z ∧
        φ j z = F.indicator (fun _ => h) z ∧
        max (ψ j z) (φ j z) = (E ∪ F).indicator (fun _ => h) z) ∧
      ∃ hφc : ∀ j, IsCompact (tsupport (φ j)),
        Tendsto (fun j => PParabolic.wholeSpaceCapacity hn p (tsupport (φ j)) h (hφc j) hh)
          atTop (𝓝 (PParabolic.wholeSpaceCapacity hn p F h hF hh)) ∧
      ∀ H : ℝ, t₂+1 < H →
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) h b H + 3
        let Ω := PParabolic.Analysis.Comparison.continuationCylinder L b
        let χ := fun j z => max (ψ j z) (φ j z)
        (0 < L ∧ E ∪ F ⊆ Ω) ∧
        (∀ j L', L ≤ L' → ∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioo b H,
          PParabolic.balayage p.val L b (ψ j) z =
            PParabolic.balayage p.val L' b (ψ j) z ∧
          PParabolic.balayage p.val L b (φ j) z =
            PParabolic.balayage p.val L' b (φ j) z ∧
          PParabolic.balayage p.val L b (χ j) z =
            PParabolic.balayage p.val L' b (χ j) z) ∧
        (∀ z ∈ Ω,
          Tendsto (fun j => PParabolic.balayage p.val L b (ψ j) z) atTop
            (𝓝 (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val Ω (E.indicator (fun _ => h)) z)) ∧
          Tendsto (fun j => PParabolic.balayage p.val L b (φ j) z) atTop
            (𝓝 (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val Ω (F.indicator (fun _ => h)) z)) ∧
          Tendsto (fun j => PParabolic.balayage p.val L b (χ j) z) atTop
            (𝓝 (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val Ω ((E ∪ F).indicator (fun _ => h)) z))) ∧
        (∀ᵐ z ∂volume.restrict Ω,
          Tendsto (fun j => PParabolic.balayage p.val L b (ψ j) z) atTop
            (𝓝 (PParabolic.balayage p.val L b (E.indicator (fun _ => h)) z)) ∧
          Tendsto (fun j => PParabolic.balayage p.val L b (φ j) z) atTop
            (𝓝 (PParabolic.balayage p.val L b (F.indicator (fun _ => h)) z)) ∧
          Tendsto (fun j => PParabolic.balayage p.val L b (χ j) z) atTop
            (𝓝 (PParabolic.balayage p.val L b ((E ∪ F).indicator (fun _ => h)) z))) ∧
        (∀ L', L ≤ L' →
          ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall L' ×ˢ Ioo b H),
            Tendsto (fun j => PParabolic.balayage p.val L' b (ψ j) z) atTop
              (𝓝 (PParabolic.balayage p.val L' b (E.indicator (fun _ => h)) z)) ∧
            Tendsto (fun j => PParabolic.balayage p.val L' b (χ j) z) atTop
              (𝓝 (PParabolic.balayage p.val L' b ((E ∪ F).indicator (fun _ => h)) z))) ∧
        let K : Fin 3 → Set (PParabolic.Space n × ℝ) := ![E,F,E ∪ F]
        let obs : Fin 3 → ℕ → PParabolic.Space n × ℝ → ℝ := ![ψ,φ,χ]
        ∀ i : Fin 3,
          ∃ (U : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
            (Glim : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (ν : ℕ → Measure Ω) (μ : Measure Ω),
            (∀ j z, z ∈ Ω → PParabolic.balayage p.val L b (obs i j) z = (U j z : EReal)) ∧
            (∀ j, PParabolic.IsWeakSupersolutionWith p.val Ω (U j) (G j)) ∧
            (∀ j, IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j)) ∧
            (∀ j, ∀ v : PParabolic.Analysis.smoothTestSubmodule Ω,
              Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val (U j) (G j) v.val) (volume.restrict Ω) ∧
              Integrable (fun z : Ω => v.val z.val) (ν j) ∧
              (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val (U j) (G j) v.val z ∂volume.restrict Ω) =
                ∫ z : Ω, v.val z.val ∂ν j) ∧
            (∀ v : PParabolic.Analysis.smoothTestSubmodule Ω,
              Tendsto (fun j => ∫ z : Ω, v.val z.val ∂ν j) atTop (𝓝 (∫ z : Ω, v.val z.val ∂μ))) ∧
            PParabolic.IsWeakSupersolutionWith p.val Ω
              (fun z => (PParabolic.balayage p.val L b ((K i).indicator (fun _ => h)) z).toReal) Glim ∧
            IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
            (∀ v : PParabolic.Analysis.smoothTestSubmodule Ω,
              Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val
                (fun z => (PParabolic.balayage p.val L b ((K i).indicator (fun _ => h)) z).toReal) Glim v.val)
                  (volume.restrict Ω) ∧
              Integrable (fun z : Ω => v.val z.val) μ ∧
              (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val
                (fun z => (PParabolic.balayage p.val L b ((K i).indicator (fun _ => h)) z).toReal) Glim v.val z
                ∂volume.restrict Ω) = ∫ z : Ω, v.val z.val ∂μ) ∧
            μ.support ⊆ {z : Ω | z.val ∈ K i} := by
  classical
  obtain ⟨ψ,φ,S,hS,hSΩ,hψ,hφ,hdec,hψnear,hφnear,hχ,hχnear,hφc,hcap⟩ :=
    removal_whole_paired_cutoffs_common_support hn p R0 b tstar eta h heta hh E F hE hF hEΩ hFΩ hFtime
  let χ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => max (ψ j z) (φ j z)
  have hEFsub : E ∪ F ⊆ S := by
    intro z hz
    rcases hz with hzE | hzF
    · have hzEq := interior_subset ((hψ 0).2.2.2.1 hzE)
      have hzs : z ∈ Function.support (ψ 0) := by
        change ψ 0 z ≠ 0
        change ψ 0 z = h at hzEq
        rw [hzEq]; exact hh.ne'
      exact (hψ 0).2.2.1 (subset_tsupport (f := ψ 0) hzs)
    · have hzEq := interior_subset ((hφ 0).2.2.2.1 hzF)
      have hzs : z ∈ Function.support (φ 0) := by
        change φ 0 z ≠ 0
        change φ 0 z = h at hzEq
        rw [hzEq]; exact hh.ne'
      exact (hφ 0).2.2.1 (subset_tsupport (f := φ 0) hzs)
  obtain ⟨R,_b0,_t10,t20,hR,_hb0,_hbt0,_htt0,hSbox0⟩ := PParabolic.Capacity.Internal.Necessity.compact_source_stabilization_slab S hS 0
  let c := max b t20 + 1
  have hbc : b < c := by dsimp [c]; linarith [le_max_left b t20]
  have hSc : S ⊆ {z | b < z.2 ∧ z.2 < c} := by
    intro z hz
    refine ⟨(hSΩ hz).2,?_⟩
    dsimp [c]
    linarith [(hSbox0 hz).2.2,le_max_right b t20]
  obtain ⟨t₁,hbt,htc,hSt⟩ := PParabolic.Capacity.Internal.Necessity.compact_time_margin hbc S hS hSc
  let t₂ := c
  have htt : t₁ ≤ t₂ := htc.le
  have hSbox : S ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ := by
    intro z hz
    exact ⟨(hSbox0 hz).1,(hSt z hz).le,(hSc hz).2.le⟩
  let τ₁ : ℝ := (b+t₁)/2
  let τ₂ : ℝ := t₂+1
  have hbτ : b < τ₁ := by dsimp [τ₁]; linarith
  have hτt : τ₁ < t₁ := by dsimp [τ₁]; linarith
  have htτ : t₂ < τ₂ := by dsimp [τ₂]; linarith
  have hSbox' : S ⊆ PParabolic.euclideanBall (R+1) ×ˢ Ioo τ₁ τ₂ := by
    intro z hz
    have hh' := hSbox hz
    refine ⟨?_,?_,?_⟩
    · change PParabolic.spatialLength z.1 < R+1
      have hhR : PParabolic.spatialLength z.1 < R := hh'.1
      linarith
    · dsimp [τ₁]; linarith [hh'.2.1]
    · dsimp [τ₂]; linarith [hh'.2.2]
  have hχdec : ∀ z, Antitone (fun j => χ j z) := by
    intro z i j hij
    exact max_le_max ((hdec z).1 hij) ((hdec z).2 hij)
  have hψnest := removal_decreasing_source_supports h hh E ψ
    (fun j => (hψ j).2.1) (fun j z => ((hψ j).2.2.2.2 z).1)
    (fun z => (hdec z).1) (fun j => (hψ j).2.2.2.1) hψnear
  have hφnest := removal_decreasing_source_supports h hh F φ
    (fun j => (hφ j).2.1) (fun j z => ((hφ j).2.2.2.2.2 z).1)
    (fun z => (hdec z).2) (fun j => (hφ j).2.2.2.1) hφnear
  have hχnest := removal_decreasing_source_supports h hh (E ∪ F) χ
    (fun j => (hχ j).2.1) (fun j z => ((hχ j).2.2.2.2 z).1)
    hχdec (fun j => (hχ j).2.2.2.1) hχnear
  have hψcontact (j : ℕ) : ∃ V, IsOpen V ∧ E ⊆ V ∧ ∀ z ∈ V, ψ j z = h := by
    refine ⟨interior {z | ψ j z = h},isOpen_interior,(hψ j).2.2.2.1,?_⟩
    intro z hz
    exact (show z ∈ {z | ψ j z = h} from interior_subset hz)
  have hφcontact (j : ℕ) : ∃ V, IsOpen V ∧ F ⊆ V ∧ ∀ z ∈ V, φ j z = h := by
    refine ⟨interior {z | φ j z = h},isOpen_interior,(hφ j).2.2.2.1,?_⟩
    intro z hz
    exact (show z ∈ {z | φ j z = h} from interior_subset hz)
  have hχcontact (j : ℕ) : ∃ V, IsOpen V ∧ E ∪ F ⊆ V ∧ ∀ z ∈ V, χ j z = h := by
    refine ⟨interior {z | χ j z = h},isOpen_interior,(hχ j).2.2.2.1,?_⟩
    intro z hz
    exact (show z ∈ {z | χ j z = h} from interior_subset hz)
  have hpoint (z : PParabolic.Space n × ℝ) : ∀ᶠ j in atTop,
      ψ j z = E.indicator (fun _ => h) z ∧
      φ j z = F.indicator (fun _ => h) z ∧
      max (ψ j z) (φ j z) = (E ∪ F).indicator (fun _ => h) z := by
    have hEevent : ∀ᶠ j in atTop, ψ j z = if z ∈ E then h else 0 := by
      by_cases hz : z ∈ E
      · apply Filter.Eventually.of_forall
        intro j
        have hh' := interior_subset ((hψ j).2.2.2.1 hz)
        change ψ j z = h at hh'
        simpa only [if_pos hz] using hh'
      · have hn := hψnear ({z}ᶜ) isClosed_singleton.isOpen_compl (by
          intro y hy
          simpa using (fun h' : y = z => hz (h' ▸ hy)))
        filter_upwards [hn] with j hj
        have hzout : z ∉ tsupport (ψ j) := fun hh' => (hj hh') (by simp)
        have hv : ψ j z = 0 := image_eq_zero_of_notMem_tsupport hzout
        simpa only [if_neg hz] using hv
    have hFevent : ∀ᶠ j in atTop, φ j z = if z ∈ F then h else 0 := by
      by_cases hz : z ∈ F
      · apply Filter.Eventually.of_forall
        intro j
        have hh' := interior_subset ((hφ j).2.2.2.1 hz)
        change φ j z = h at hh'
        simpa only [if_pos hz] using hh'
      · have hn := hφnear ({z}ᶜ) isClosed_singleton.isOpen_compl (by
          intro y hy
          simpa using (fun h' : y = z => hz (h' ▸ hy)))
        filter_upwards [hn] with j hj
        have hzout : z ∉ tsupport (φ j) := fun hh' => (hj hh') (by simp)
        have hv : φ j z = 0 := image_eq_zero_of_notMem_tsupport hzout
        simpa only [if_neg hz] using hv
    filter_upwards [hEevent,hFevent] with j he hf
    by_cases hez : z ∈ E <;> by_cases hfz : z ∈ F <;>
      simp [hez,hfz] at he hf ⊢ <;> simp [he,hf,hh.le]
  refine ⟨ψ,φ,S,R,t₁,t₂,hR,hbstar,hbτ.trans hτt,htt,hS,hEFsub,hSbox,hψ,hφ,(fun z => ⟨(hdec z).1,(hdec z).2,hχdec z⟩),hψnest,hφnest,hχnest,hpoint,hφc,hcap,?_⟩
  intro H hH
  have hτH : τ₂ < H := by simpa only [τ₂] using hH
  have hEbox : E ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ := subset_union_left.trans (hEFsub.trans hSbox)
  have hFbox : F ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ := subset_union_right.trans (hEFsub.trans hSbox)
  have hUnionbox : E ∪ F ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ := hEFsub.trans hSbox
  have hSE := PParabolic.Capacity.Internal.Necessity.whole_space_compact_potential_stabilization_lemma hn p R h b t₁ t₂ τ₁ τ₂ H
    hR hh hbτ hτt htt htτ hτH E hE hEbox S hS hSbox' ψ
    (fun j => (hψ j).1.continuous) (fun j => (hψ j).2.2.1)
    (fun j => (hψ j).2.2.2.2) hψcontact (fun j z => (hdec z).1 (Nat.le_succ j)) hψnear
  have hSF := PParabolic.Capacity.Internal.Necessity.whole_space_compact_potential_stabilization_lemma hn p R h b t₁ t₂ τ₁ τ₂ H
    hR hh hbτ hτt htt htτ hτH F hF hFbox S hS hSbox' φ
    (fun j => (hφ j).1.continuous) (fun j => (hφ j).2.2.1)
    (fun j => (hφ j).2.2.2.2.2) hφcontact (fun j z => (hdec z).2 (Nat.le_succ j)) hφnear
  have hSU := PParabolic.Capacity.Internal.Necessity.whole_space_compact_potential_stabilization_lemma hn p R h b t₁ t₂ τ₁ τ₂ H
    hR hh hbτ hτt htt htτ hτH (E ∪ F) (hE.union hF) hUnionbox S hS hSbox' χ
    (fun j => (hχ j).1) (fun j => (hχ j).2.2.1)
    (fun j => (hχ j).2.2.2.2) hχcontact (fun j z => hχdec z (Nat.le_succ j)) hχnear
  have hbH : b < H := hbτ.trans (hτt.trans (lt_of_le_of_lt htt (htτ.trans hτH)))
  have hr := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property
    (R+1) h b H hh.le hbH.le
  have hRL : R < PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) h b H + 3 := by linarith
  have hpos : 0 < PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) h b H + 3 := hR.trans hRL
  have hΩ : E ∪ F ⊆ PParabolic.Analysis.Comparison.continuationCylinder
      (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) h b H + 3) b := by
    intro z hz
    have hz' := hSbox (hEFsub hz)
    exact ⟨hz'.1.trans hRL,(hbτ.trans hτt).trans_le hz'.2.1⟩
  refine ⟨⟨hpos,hΩ⟩,?_,?_,?_,?_,?_⟩
  · intro j L' hLL' z hz
    exact ⟨(hSE.1 j L' hLL').1 z hz,(hSF.1 j L' hLL').1 z hz,(hSU.1 j L' hLL').1 z hz⟩
  · intro z hz
    exact ⟨hSE.2.2.2.1 z hz,hSF.2.2.2.1 z hz,hSU.2.2.2.1 z hz⟩
  · filter_upwards [hSE.2.2.2.2.1,hSF.2.2.2.2.1,hSU.2.2.2.2.1] with z he hf hu
    exact ⟨he,hf,hu⟩
  · intro L' hLL'
    filter_upwards [(hSE.2.1 L' hLL').2.2.2,(hSU.2.1 L' hLL').2.2.2] with z he hu
    exact ⟨he,hu⟩
  · dsimp only
    intro i
    fin_cases i
    · obtain ⟨U,G,Glim,ν,μ,hP,hweak,hν,hνrep,hlim,hweakK,hμ,hreg,hμrep,hsupp,_rest⟩ := hSE.2.2.2.2.2
      exact ⟨U,G,Glim,ν,μ,hP,hweak,hν,hνrep,hlim,hweakK,hμ,hreg,hμrep,hsupp⟩
    · obtain ⟨U,G,Glim,ν,μ,hP,hweak,hν,hνrep,hlim,hweakK,hμ,hreg,hμrep,hsupp,_rest⟩ := hSF.2.2.2.2.2
      exact ⟨U,G,Glim,ν,μ,hP,hweak,hν,hνrep,hlim,hweakK,hμ,hreg,hμrep,hsupp⟩
    · obtain ⟨U,G,Glim,ν,μ,hP,hweak,hν,hνrep,hlim,hweakK,hμ,hreg,hμrep,hsupp,_rest⟩ := hSU.2.2.2.2.2
      exact ⟨U,G,Glim,ν,μ,hP,hweak,hν,hνrep,hlim,hweakK,hμ,hreg,hμrep,hsupp⟩

end Wiener.Necessity


namespace Wiener.Necessity
open Set Filter Wiener MeasureTheory Wiener.LocalEnergy.Weak
open Wiener.LocalEnergy.Degenerate Wiener.Comparison
open scoped Topology ENNReal

/-- Whole-space removal estimates for the actual compatible compact-potential
families on each finite horizon. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.removal_whole_compact_horizon_limit_source {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (tstar h : ℝ) (hh : 0 < h)
      (E F : Set (PParabolic.Space n × ℝ)) (hE : IsCompact E) (hF : IsCompact F)
      (_hFtime : ∀ z ∈ F, z.2 ≤ tstar) (T : ℝ) (_htT : tstar < T),
    ∃ (L b H τ : ℝ) (hL : 0 < L) (hbH : b < H)
      (hEFQ : E ∪ F ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H)
      (PE : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p E h hE hh)
      (PV : PParabolic.Capacity.Necessity.WholeSpaceCompactHorizonFamily hn p (E ∪ F) h (hE.union hF) hh),
      b < tstar ∧ T < τ ∧ PE.sourceStart = b ∧ PV.sourceStart = b ∧
      PParabolic.wholeSpaceCapacity hn p F h hF hh =
        PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property)
          ⟨L,b,H,h,F,hL,hbH,hh,hF,subset_union_right.trans hEFQ⟩ ∧
      (∀ z, z.2 ≤ τ →
        ((z.2 ≤ b ∨ z.1 ∉ PParabolic.euclideanBall L) → PE.potential τ z = 0 ∧ PV.potential τ z = 0) ∧
        (b < z.2 → z.1 ∈ PParabolic.euclideanBall L →
          PE.potential τ z = (PParabolic.balayage p.val L b (E.indicator (fun _ => h)) z).toReal ∧
          PV.potential τ z = (PParabolic.balayage p.val L b ((E ∪ F).indicator (fun _ => h)) z).toReal)) ∧
      (∀ z, z.2 ∈ Ioc tstar T →
        0 ≤ PV.potential τ z-PE.potential τ z ∧
        PV.potential τ z-PE.potential τ z ≤ min h
          (C*(PParabolic.wholeSpaceCapacity hn p F h hF hh).toReal^
            (p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val)) *
            (z.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val.val-2)+p.val.val)))) ∧
      ((∀ᵐ t ∂volume.restrict (Ioo b T),
        (∫⁻ x, ENNReal.ofReal (PV.potential τ (x,t)-PE.potential τ (x,t))) ≤
          PParabolic.wholeSpaceCapacity hn p F h hF hh) ∧
       (∀ᵐ t ∂volume.restrict (Ioo b T),
        (∫ x, PV.potential τ (x,t)-PE.potential τ (x,t)) ≤
          (PParabolic.wholeSpaceCapacity hn p F h hF hh).toReal)) ∧
      (∀ (eta : ℝ), 0 < eta →
        ∃ (ψ φ : ℕ → PParabolic.Space n × ℝ → ℝ) (S : Set (PParabolic.Space n × ℝ))
      (R t₁ t₂ : ℝ), ∃ (_hR : 0 < R) (_hbsource : b < tstar) (_hbt : b < t₁) (_htt : t₁ ≤ t₂),
      IsCompact S ∧ E ∪ F ⊆ S ∧ S ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
        tsupport (ψ j) ⊆ S ∧ E ⊆ interior {z | ψ j z = h} ∧
        ∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ h) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j) ∧ HasCompactSupport (φ j) ∧
        tsupport (φ j) ⊆ S ∧ F ⊆ interior {z | φ j z = h} ∧
        (∀ z ∈ tsupport (φ j), z.2 < tstar+eta) ∧
        ∀ z, 0 ≤ φ j z ∧ φ j z ≤ h) ∧
      (∀ z, Antitone (fun j => ψ j z) ∧ Antitone (fun j => φ j z) ∧
        Antitone (fun j => max (ψ j z) (φ j z))) ∧
      ((∀ j, IsCompact (tsupport (ψ j))) ∧ (∀ j, E ⊆ interior (tsupport (ψ j))) ∧
        Antitone (fun j => tsupport (ψ j)) ∧
        (⋂ j, tsupport (ψ j)) = E) ∧
      ((∀ j, IsCompact (tsupport (φ j))) ∧ (∀ j, F ⊆ interior (tsupport (φ j))) ∧
        Antitone (fun j => tsupport (φ j)) ∧
        (⋂ j, tsupport (φ j)) = F) ∧
      ((∀ j, IsCompact (tsupport (fun z => max (ψ j z) (φ j z)))) ∧
        (∀ j, E ∪ F ⊆ interior (tsupport (fun z => max (ψ j z) (φ j z)))) ∧
        Antitone (fun j => tsupport (fun z => max (ψ j z) (φ j z))) ∧
        (⋂ j, tsupport (fun z => max (ψ j z) (φ j z))) = E ∪ F) ∧
      (∀ z, ∀ᶠ j in atTop,
        ψ j z = E.indicator (fun _ => h) z ∧
        φ j z = F.indicator (fun _ => h) z ∧
        max (ψ j z) (φ j z) = (E ∪ F).indicator (fun _ => h) z) ∧
      ∃ hφc : ∀ j, IsCompact (tsupport (φ j)),
        Tendsto (fun j => PParabolic.wholeSpaceCapacity hn p (tsupport (φ j)) h (hφc j) hh)
          atTop (𝓝 (PParabolic.wholeSpaceCapacity hn p F h hF hh)) ∧
      (∀ H : ℝ, t₂+1 < H →
        let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) h b H + 3
        let Ω := PParabolic.Analysis.Comparison.continuationCylinder L b
        let χ := fun j z => max (ψ j z) (φ j z)
        (0 < L ∧ E ∪ F ⊆ Ω) ∧
        (∀ j L', L ≤ L' → ∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioo b H,
          PParabolic.balayage p.val L b (ψ j) z =
            PParabolic.balayage p.val L' b (ψ j) z ∧
          PParabolic.balayage p.val L b (φ j) z =
            PParabolic.balayage p.val L' b (φ j) z ∧
          PParabolic.balayage p.val L b (χ j) z =
            PParabolic.balayage p.val L' b (χ j) z) ∧
        (∀ z ∈ Ω,
          Tendsto (fun j => PParabolic.balayage p.val L b (ψ j) z) atTop
            (𝓝 (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val Ω (E.indicator (fun _ => h)) z)) ∧
          Tendsto (fun j => PParabolic.balayage p.val L b (φ j) z) atTop
            (𝓝 (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val Ω (F.indicator (fun _ => h)) z)) ∧
          Tendsto (fun j => PParabolic.balayage p.val L b (χ j) z) atTop
            (𝓝 (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val Ω ((E ∪ F).indicator (fun _ => h)) z))) ∧
        (∀ᵐ z ∂volume.restrict Ω,
          Tendsto (fun j => PParabolic.balayage p.val L b (ψ j) z) atTop
            (𝓝 (PParabolic.balayage p.val L b (E.indicator (fun _ => h)) z)) ∧
          Tendsto (fun j => PParabolic.balayage p.val L b (φ j) z) atTop
            (𝓝 (PParabolic.balayage p.val L b (F.indicator (fun _ => h)) z)) ∧
          Tendsto (fun j => PParabolic.balayage p.val L b (χ j) z) atTop
            (𝓝 (PParabolic.balayage p.val L b ((E ∪ F).indicator (fun _ => h)) z))) ∧
        (∀ L', L ≤ L' →
          ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall L' ×ˢ Ioo b H),
            Tendsto (fun j => PParabolic.balayage p.val L' b (ψ j) z) atTop
              (𝓝 (PParabolic.balayage p.val L' b (E.indicator (fun _ => h)) z)) ∧
            Tendsto (fun j => PParabolic.balayage p.val L' b (χ j) z) atTop
              (𝓝 (PParabolic.balayage p.val L' b ((E ∪ F).indicator (fun _ => h)) z))) ∧
        let K : Fin 3 → Set (PParabolic.Space n × ℝ) := ![E,F,E ∪ F]
        let obs : Fin 3 → ℕ → PParabolic.Space n × ℝ → ℝ := ![ψ,φ,χ]
        ∀ i : Fin 3,
          ∃ (U : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
            (Glim : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (ν : ℕ → Measure Ω) (μ : Measure Ω),
            (∀ j z, z ∈ Ω → PParabolic.balayage p.val L b (obs i j) z = (U j z : EReal)) ∧
            (∀ j, PParabolic.IsWeakSupersolutionWith p.val Ω (U j) (G j)) ∧
            (∀ j, IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j)) ∧
            (∀ j, ∀ v : PParabolic.Analysis.smoothTestSubmodule Ω,
              Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val (U j) (G j) v.val) (volume.restrict Ω) ∧
              Integrable (fun z : Ω => v.val z.val) (ν j) ∧
              (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val (U j) (G j) v.val z ∂volume.restrict Ω) =
                ∫ z : Ω, v.val z.val ∂ν j) ∧
            (∀ v : PParabolic.Analysis.smoothTestSubmodule Ω,
              Tendsto (fun j => ∫ z : Ω, v.val z.val ∂ν j) atTop (𝓝 (∫ z : Ω, v.val z.val ∂μ))) ∧
            PParabolic.IsWeakSupersolutionWith p.val Ω
              (fun z => (PParabolic.balayage p.val L b ((K i).indicator (fun _ => h)) z).toReal) Glim ∧
            IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
            (∀ v : PParabolic.Analysis.smoothTestSubmodule Ω,
              Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val
                (fun z => (PParabolic.balayage p.val L b ((K i).indicator (fun _ => h)) z).toReal) Glim v.val)
                  (volume.restrict Ω) ∧
              Integrable (fun z : Ω => v.val z.val) μ ∧
              (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val
                (fun z => (PParabolic.balayage p.val L b ((K i).indicator (fun _ => h)) z).toReal) Glim v.val z
                ∂volume.restrict Ω) = ∫ z : Ω, v.val z.val ∂μ) ∧
            μ.support ⊆ {z : Ω | z.val ∈ K i}) ∧
      (∀ H : ℝ, t₂+1 < H → τ < H →
        let L₀ := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) h b H + 3
        ∃ L' : ℝ, L₀ ≤ L' ∧
          (∀ z ∈ PParabolic.euclideanBall L' ×ˢ Ioo b τ,
            (PParabolic.balayage p.val L' b (E.indicator (fun _ => h)) z).toReal = PE.potential τ z ∧
            (PParabolic.balayage p.val L' b ((E ∪ F).indicator (fun _ => h)) z).toReal = PV.potential τ z) ∧
          (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall L' ×ˢ Ioo b τ),
            Tendsto (fun j => PParabolic.balayage p.val L' b (ψ j) z) atTop (𝓝 (PE.potential τ z : EReal)) ∧
            Tendsto (fun j => PParabolic.balayage p.val L' b (fun y => max (ψ j y) (φ j y)) z) atTop
              (𝓝 (PV.potential τ z : EReal))))) := by
  obtain ⟨C,hC,hball⟩ := PParabolic.Boundary.Internal.Necessity.removal_ball_compact_limit hn p.val p.property
  refine ⟨C,hC,?_⟩
  intro tstar h hh E F hE hF hFtime T htT
  obtain ⟨ψ,φ,S,R,b,t₁,t₂,hR,hbstar,hbt,htt,hS,hEF,hSbox,hψ,hφ,hpoint,hφc,hcap,hlim⟩ :=
    Wiener.Necessity.removal_whole_three_compact_approximations_before hn p tstar 1 h (by norm_num) hh E F hE hF hFtime
  have hEbox : E ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ := subset_union_left.trans (hEF.trans hSbox)
  have hUbox : E ∪ F ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ := hEF.trans hSbox
  have hFbox : F ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ := subset_union_right.trans hUbox
  obtain ⟨PE,hPE⟩ := PParabolic.Capacity.Internal.Necessity.compact_wholeSpace_horizon_family_source hn p R h b t₁ t₂ hR hh hbt htt E hE hEbox
  obtain ⟨PV,hPV⟩ := PParabolic.Capacity.Internal.Necessity.compact_wholeSpace_horizon_family_source hn p R h b t₁ t₂ hR hh hbt htt (E ∪ F) (hE.union hF) hUbox
  let τ := max T (t₂+1) + 1
  have hTτ : T < τ := by dsimp [τ]; linarith [le_max_left T (t₂+1)]
  have htoneτ : t₂+1 < τ := by dsimp [τ]; linarith [le_max_right T (t₂+1)]
  have htτ : t₂ < τ := by dsimp [τ]; linarith [le_max_right T (t₂+1)]
  have hEK : ∀ z ∈ E, z.2 < τ := fun z hz => (hEbox hz).2.2.trans_lt htτ
  have hUK : ∀ z ∈ E ∪ F, z.2 < τ := fun z hz => (hUbox hz).2.2.trans_lt htτ
  obtain ⟨LE,hLE⟩ := PE.finite_horizon_stabilization τ hEK
  obtain ⟨LV,hLV⟩ := PV.finite_horizon_stabilization τ hUK
  let H := max τ (tstar+1) + 1
  have hτH : τ < H := by dsimp [H]; linarith [le_max_left τ (tstar+1)]
  have hstarH : tstar+1 < H := by dsimp [H]; linarith [le_max_right τ (tstar+1)]
  have hbH : b < H := by linarith [hbstar,hstarH]
  let L := max (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) h b H + 3) (max LE LV) + 1
  have hrad := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property (R+1) h b H hh.le hbH.le
  have hRL : R < L := by dsimp [L]; linarith [le_max_left (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) h b H + 3) (max LE LV)]
  have hL : 0 < L := hR.trans hRL
  have hLEL : LE ≤ L := by dsimp [L]; linarith [le_max_left LE LV,le_max_right (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) h b H + 3) (max LE LV)]
  have hLVL : LV ≤ L := by dsimp [L]; linarith [le_max_right LE LV,le_max_right (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) h b H + 3) (max LE LV)]
  have hEFQ : E ∪ F ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b H := by
    intro y hy
    have hy' := hUbox hy
    exact ⟨hy'.1.trans hRL,hbt.trans_le hy'.2.1,by linarith [hy'.2.2,htτ,hτH]⟩
  let d : PParabolic.CapacityDatum n := ⟨L,b,H,h,E,hL,hbH,hh,hE,subset_union_left.trans hEFQ⟩
  let dU : PParabolic.CapacityDatum n := ⟨L,b,H,h,E ∪ F,hL,hbH,hh,hE.union hF,hEFQ⟩
  let dF : PParabolic.CapacityDatum n := ⟨L,b,H,h,F,hL,hbH,hh,hF,subset_union_right.trans hEFQ⟩
  have hPEpin := (hLE d rfl rfl (show d.bottom = PE.sourceStart by simpa [d] using hPE.symm) hLEL hτH).1
  have hPVpin := (hLV dU rfl rfl (show dU.bottom = PV.sourceStart by simpa [dU] using hPV.symm) hLVL hτH).1
  obtain ⟨L₀,hL₀,hcapacity⟩ := PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_large_compactData hn p R h b t₁ t₂ hR hh hbt htt F hF hFbox
  have hmono := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_mono p.val p.property (R+1) h b hh.le (show t₂+1 ≤ H by linarith [htoneτ,hτH])
  have hL₀L : L₀ ≤ L := by rw [hL₀]; dsimp [L]; linarith [le_max_left (PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) h b H + 3) (max LE LV)]
  have hcapF := (hcapacity dF rfl rfl rfl hL₀L (by linarith [htτ,hτH])).1
  have hFQ : F ⊆ PParabolic.Capacity.cylinder d := subset_union_right.trans hEFQ
  let dF' : PParabolic.CapacityDatum n := {d with compactSet := F, isCompact := hF, subset := hFQ}
  have hcap' : PParabolic.wholeSpaceCapacity hn p F h hF hh =
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) dF' := by
    simpa only [dF',dF,d] using hcapF
  have hcap'' : PParabolic.wholeSpaceCapacity hn p F h hF hh =
      PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p.val (Or.inr p.property) ⟨L,b,H,h,F,hL,hbH,hh,hF,hFQ⟩ := by
    simpa only [dF',d] using hcap'
  have hball' := hball d F hF hFQ tstar hFtime
  refine ⟨L,b,H,τ,hL,hbH,hEFQ,PE,PV,hbstar,hTτ,hPE,hPV,hcapF,?_,?_,?_,?_⟩
  · intro y hy
    have he := hPEpin y hy
    have hv := hPVpin y hy
    rw [hPE] at he
    rw [hPV] at hv
    exact ⟨fun hzero => ⟨he.1 hzero,hv.1 hzero⟩,
      fun hbt' hx => ⟨by simpa only [d,PParabolic.Capacity.obstacle] using he.2 hbt' hx,
        by simpa only [dU,PParabolic.Capacity.obstacle] using hv.2 hbt' hx⟩⟩
  · intro y hy
    have hyτ : y.2 ≤ τ := (hy.2.trans_lt hTτ).le
    by_cases hx : y.1 ∈ PParabolic.euclideanBall L
    · have hyb : b < y.2 := hbstar.trans hy.1
      have he := (hPEpin y hyτ).2 (hPE ▸ hyb) hx
      have hv := (hPVpin y hyτ).2 (hPV ▸ hyb) hx
      have hest := hball'.1 y ⟨hx,hyb⟩ hy.1
      simp only [d,PParabolic.Capacity.obstacle] at hest
      rw [← hcap''] at hest
      simpa only [d,dU,PParabolic.Capacity.obstacle,he,hv] using hest
    · have he := (hPEpin y hyτ).1 (Or.inr hx)
      have hv := (hPVpin y hyτ).1 (Or.inr hx)
      rw [he,hv,sub_self]
      have hc0 : 0 ≤ C*(PParabolic.wholeSpaceCapacity hn p F h hF hh).toReal^
            (p.val.val/((n:ℝ)*(p.val.val-2)+p.val.val)) *
            (y.2-tstar)^(-(n:ℝ)/((n:ℝ)*(p.val.val-2)+p.val.val)) := by
        exact mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg ENNReal.toReal_nonneg _))
          (Real.rpow_nonneg (sub_nonneg.mpr hy.1.le) _)
      exact ⟨le_rfl,le_min hh.le hc0⟩
  · have hmass : ∀ᵐ t ∂volume.restrict (Ioo b T),
        (∫⁻ x, ENNReal.ofReal (PV.potential τ (x,t)-PE.potential τ (x,t))) ≤
          PParabolic.wholeSpaceCapacity hn p F h hF hh := by
      have hTtop : H < max H (tstar+1) + 1 := by linarith [le_max_left H (tstar+1)]
      have htTop : tstar+1 < max H (tstar+1)+1 := by linarith [le_max_right H (tstar+1)]
      have hm := PParabolic.Boundary.Internal.Necessity.removal_ball_compact_l1_finite hn p.val p.property d F hF hFQ tstar
        (max H (tstar+1)+1) hFtime hTtop htTop
      have hsub : Ioo b T ⊆ Ioo d.bottom (max H (tstar+1)+1) := by
        intro t ht
        refine ⟨ht.1,?_⟩
        have hTH : T < H := hTτ.trans hτH
        exact ht.2.trans (hTH.trans hTtop)
      have hm' := ae_restrict_of_ae_restrict_of_subset hsub hm
      filter_upwards [hm',ae_restrict_mem measurableSet_Ioo] with t ht htI
      have htτ : t ≤ τ := le_of_lt (htI.2.trans hTτ)
      have heq : (∫⁻ x, ENNReal.ofReal (PV.potential τ (x,t)-PE.potential τ (x,t))) =
          ∫⁻ x in PParabolic.euclideanBall L, ENNReal.ofReal
            ((PParabolic.balayage p.val L b ((E ∪ F).indicator (fun _ => h)) (x,t)).toReal -
             (PParabolic.balayage p.val L b (E.indicator (fun _ => h)) (x,t)).toReal) := by
        rw [← lintegral_indicator (PParabolic.Analysis.isOpen_euclideanBall L).measurableSet]
        apply lintegral_congr
        intro x
        by_cases hx : x ∈ PParabolic.euclideanBall L
        · have he := (hPEpin (x,t) htτ).2 (hPE ▸ htI.1) hx
          have hv := (hPVpin (x,t) htτ).2 (hPV ▸ htI.1) hx
          simp only [indicator_of_mem hx,d,dU,PParabolic.Capacity.obstacle] at he hv ⊢
          rw [he,hv]
        · have he := (hPEpin (x,t) htτ).1 (Or.inr hx)
          have hv := (hPVpin (x,t) htτ).1 (Or.inr hx)
          simp [indicator_of_notMem hx,he,hv]
      rw [heq]
      simp only [d,PParabolic.Capacity.obstacle] at ht
      rw [← hcap''] at ht
      exact ht
    refine ⟨hmass,?_⟩
    have hfin : PParabolic.wholeSpaceCapacity hn p F h hF hh ≠ ⊤ :=
      ne_of_lt (PParabolic.Capacity.Internal.Necessity.wholeSpaceCompactCapacity_source hn p F h hF hh).2.2
    filter_upwards [hmass] with t ht
    exact (PParabolic.Boundary.Internal.Necessity.integral_le_positive_lintegral_toReal volume
      (fun x => PV.potential τ (x,t)-PE.potential τ (x,t))).trans (ENNReal.toReal_mono hfin ht)
  · intro eta heta
    have hEΩ : E ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b := by
      intro y hy
      have hy' := hEbox hy
      exact ⟨hy'.1,hbt.trans_le hy'.2.1⟩
    have hFΩ : F ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b := by
      intro y hy
      have hy' := hFbox hy
      exact ⟨hy'.1,hbt.trans_le hy'.2.1⟩
    obtain ⟨ψ',φ',S',R',t₁',t₂',hR',hbstar',hbt',htt',hS',hEF',hbox',hψ',hφ',
      hdec',hψnest',hφnest',hχnest',hpoint',hφc',hcap',hlim'⟩ :=
      Wiener.Necessity.removal_whole_three_compact_approximations_fixed_start hn p R b tstar eta h heta hh hbstar
        E F hE hF hFtime hEΩ hFΩ
    refine ⟨ψ',φ',S',R',t₁',t₂',hR',hbstar',hbt',htt',hS',hEF',hbox',hψ',hφ',
      hdec',hψnest',hφnest',hχnest',hpoint',hφc',hcap',hlim',?_⟩
    intro H' hH' hτH'
    let L₀ := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R'+1) h b H' + 3
    let L' := max (max L₀ LE) LV + 1
    have hL₀ : L₀ ≤ L' := by dsimp [L']; linarith [le_max_left L₀ LE,le_max_left (max L₀ LE) LV]
    have hLE' : LE ≤ L' := by dsimp [L']; linarith [le_max_right L₀ LE,le_max_left (max L₀ LE) LV]
    have hLV' : LV ≤ L' := by dsimp [L']; linarith [le_max_right (max L₀ LE) LV]
    obtain ⟨⟨hL₀pos,hEFΩ'⟩,_hs,_hr,_hae,hlarge,_hmeasure⟩ := hlim' H' hH'
    have hL' : 0 < L' := hL₀pos.trans_le hL₀
    have hbH' : b < H' := by linarith [hbt',htt',hH']
    have hEFQ' : E ∪ F ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L') b H' := by
      intro y hy
      have hyΩ := hEFΩ' hy
      have hybox := hbox' (hEF' hy)
      exact ⟨hyΩ.1.trans_le hL₀,hyΩ.2,by linarith [hybox.2.2,hH']⟩
    let dE' : PParabolic.CapacityDatum n := ⟨L',b,H',h,E,hL',hbH',hh,hE,subset_union_left.trans hEFQ'⟩
    let dU' : PParabolic.CapacityDatum n := ⟨L',b,H',h,E ∪ F,hL',hbH',hh,hE.union hF,hEFQ'⟩
    have hpinE := (hLE dE' rfl rfl (show dE'.bottom = PE.sourceStart by simpa [dE'] using hPE.symm) hLE' hτH').1
    have hpinU := (hLV dU' rfl rfl (show dU'.bottom = PV.sourceStart by simpa [dU'] using hPV.symm) hLV' hτH').1
    have hretained_family_identification : ∀ z ∈ PParabolic.euclideanBall L' ×ˢ Ioo b τ,
        (PParabolic.balayage p.val L' b (E.indicator (fun _ => h)) z).toReal = PE.potential τ z := by
      intro y hy
      symm
      simpa only [dE',PParabolic.Capacity.obstacle] using (hpinE y hy.2.2.le).2 (hPE ▸ hy.2.1) hy.1
    have hunion_family_identification : ∀ z ∈ PParabolic.euclideanBall L' ×ˢ Ioo b τ,
        (PParabolic.balayage p.val L' b ((E ∪ F).indicator (fun _ => h)) z).toReal = PV.potential τ z := by
      intro y hy
      symm
      simpa only [dU',PParabolic.Capacity.obstacle] using (hpinU y hy.2.2.le).2 (hPV ▸ hy.2.1) hy.1
    have hsame : ∀ z ∈ PParabolic.euclideanBall L' ×ˢ Ioo b τ,
        (PParabolic.balayage p.val L' b (E.indicator (fun _ => h)) z).toReal = PE.potential τ z ∧
        (PParabolic.balayage p.val L' b ((E ∪ F).indicator (fun _ => h)) z).toReal = PV.potential τ z :=
      fun y hy => ⟨hretained_family_identification y hy,hunion_family_identification y hy⟩
    refine ⟨L',hL₀,hsame,?_⟩
    have hsub : PParabolic.euclideanBall (n := n) L' ×ˢ Ioo b τ ⊆ PParabolic.euclideanBall L' ×ˢ Ioo b H' := by
      intro y hy
      exact ⟨hy.1,hy.2.1,hy.2.2.trans hτH'⟩
    have hlarge' := ae_restrict_of_ae_restrict_of_subset hsub (hlarge L' hL₀)
    filter_upwards [hlarge',ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall L').measurableSet.prod measurableSet_Ioo)] with y hy hyΩ
    have hrealE := (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p.val dE').2.2.2.1 ⟨y,⟨hyΩ.1,hyΩ.2.1⟩⟩
    have hrealU := (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p.val dU').2.2.2.1 ⟨y,⟨hyΩ.1,hyΩ.2.1⟩⟩
    have heqE : (PE.potential τ y : EReal) = PParabolic.balayage p.val L' b (E.indicator (fun _ => h)) y := by
      rw [← (hsame y hyΩ).1]
      exact EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hrealE.2)
        (ne_of_gt ((EReal.bot_lt_coe 0).trans_le hrealE.1))
    have heqU : (PV.potential τ y : EReal) = PParabolic.balayage p.val L' b ((E ∪ F).indicator (fun _ => h)) y := by
      rw [← (hsame y hyΩ).2]
      exact EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hrealU.2)
        (ne_of_gt ((EReal.bot_lt_coe 0).trans_le hrealU.1))
    simpa only [heqE,heqU] using hy
end Wiener.Necessity
