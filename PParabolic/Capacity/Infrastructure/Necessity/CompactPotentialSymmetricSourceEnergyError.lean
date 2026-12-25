/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialSymmetricCutoffCancellation
public import PParabolic.Capacity.Infrastructure.Necessity.SymmetricTimeConvolutionGradientCongruence
import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonCrossEnergyComposition
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Comparison Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

/-- Both terms of the prescribed time-cutoff pairing are integrable on a finite slab. -/
private theorem compactPotential_symmetric_cutoff_time_integrable
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (N : ℕ) (x0 : Fin N → PParabolic.Space n)
    (r s T : Fin N → ℝ) (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (eps : ℝ) (heps : 0 < eps) (κ : ℝ → ℝ)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκn : ∀ t, 0 ≤ κ t) (hκi : ∫ t, κ t = 1)
    (hκsupp : tsupport κ ⊆ Ioo (-eps) eps)
    (a c : ℝ) (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (C C' : ℝ) (hC : ∀ t, ‖θ t‖ ≤ C) (hC' : ∀ t, ‖deriv θ t‖ ≤ C') :
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall d.radius ×ˢ Ioo a c
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    let V : PParabolic.Space n × ℝ → ℝ := fun z => ∫ t : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ (t-u)) * κ (z.2-t)
    let D : PParabolic.Space n × ℝ → ℝ := fun z => ∫ t : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ (t-u)) * deriv κ (z.2-t)
    Integrable (fun z => θ z.2 * (P z * D z)) (volume.restrict Q) ∧
    Integrable (fun z => deriv θ z.2 * (P z * V z)) (volume.restrict Q) := by
  dsimp only
  let B := PParabolic.euclideanBall (n := n) d.radius
  let Q : Set (PParabolic.Space n × ℝ) := B ×ˢ Ioo a c
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
  let V : PParabolic.Space n × ℝ → ℝ := fun z => ∫ t : ℝ,
    (∫ u : ℝ, E (z.1,u) * κ (t-u)) * κ (z.2-t)
  let D : PParabolic.Space n × ℝ → ℝ := fun z => ∫ t : ℝ,
    (∫ u : ℝ, E (z.1,u) * κ (t-u)) * deriv κ (z.2-t)
  have hQopen : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioo
  have hQbounded : Bornology.IsBounded Q := (PParabolic.Analysis.isBounded_euclideanBall d.radius).prod (Metric.isBounded_Ioo _ _)
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hQbounded.measure_lt_top.ne
  have hcore := PParabolic.Capacity.Internal.Necessity.compactPotential_symmetric_source_core hn p hp d N x0 r s T hr hst hK
    eps heps κ hκ hcκ hκn hκi hκsupp
  dsimp only at hcore
  obtain ⟨_hslice,hVc,hDc,_hder,_H,_hraw,_henergy,_hprofile,_hv,_hg,_hw,_μ,_hμloc,_hμreg,_hsupp,_hfinite,_hrep⟩ := hcore
  have hQsub : Q ⊆ B ×ˢ univ := fun z hz => ⟨hz.1,mem_univ _⟩
  let L : ℝ := ∫ u : ℝ, |deriv κ u|
  have hL : 0 ≤ L := integral_nonneg fun _ => abs_nonneg _
  have hP2 : MemLp P 2 (volume.restrict Q) := by
    apply MemLp.of_bound (PParabolic.Capacity.Internal.Necessity.compactPotential_global_real_measurable p d).aestronglyMeasurable d.height
    filter_upwards [] with z
    have hb := PParabolic.Capacity.Internal.Necessity.compactPotential_global_real_bounds hn p (Or.inr hp) d z
    rw [Real.norm_eq_abs,abs_of_nonneg hb.1]
    exact hb.2
  have hV2 : MemLp V 2 (volume.restrict Q) := by
    apply MemLp.of_bound ((hVc.mono hQsub).aestronglyMeasurable hQopen.measurableSet) d.height
    filter_upwards [ae_restrict_mem hQopen.measurableSet] with z hz
    simpa only [Real.norm_eq_abs] using
      (PParabolic.Capacity.Internal.Necessity.compactPotential_double_kernel_pointwise_bounds hn p hp d κ hκ hcκ hκn hκi z.1 hz.1 z.2).1
  have hD2 : MemLp D 2 (volume.restrict Q) := by
    apply MemLp.of_bound ((hDc.mono hQsub).aestronglyMeasurable hQopen.measurableSet) (d.height * L)
    filter_upwards [ae_restrict_mem hQopen.measurableSet] with z hz
    simpa only [Real.norm_eq_abs] using
      (PParabolic.Capacity.Internal.Necessity.compactPotential_double_kernel_pointwise_bounds hn p hp d κ hκ hcκ hκn hκi z.1 hz.1 z.2).2
  have hQ1 := hP2.integrable_mul hD2
  have hQ2 := hP2.integrable_mul hV2
  have ht : AEStronglyMeasurable (fun z : PParabolic.Space n × ℝ => θ z.2) (volume.restrict Q) :=
    (hθ.continuous.comp continuous_snd).aestronglyMeasurable
  have ht' : AEStronglyMeasurable (fun z : PParabolic.Space n × ℝ => deriv θ z.2) (volume.restrict Q) :=
    ((hθ.continuous_deriv (by simp)).comp continuous_snd).aestronglyMeasurable
  refine ⟨?_,?_⟩
  · have h := hQ1.bdd_mul ht (Eventually.of_forall fun z => hC z.2)
    exact h.congr (Eventually.of_forall fun z => by simp only [Pi.mul_apply]; ring)
  · have h := hQ2.bdd_mul ht' (Eventually.of_forall fun z => hC' z.2)
    exact h.congr (Eventually.of_forall fun z => by simp only [Pi.mul_apply]; ring)
/-- A source zero strip lies strictly below every nondegenerate source box. -/
private theorem compactPotential_zero_strip_below_boxes
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (N : ℕ) (x0 : Fin N → PParabolic.Space n)
    (r s T : Fin N → ℝ) (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j))) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ x ∈ PParabolic.euclideanBall d.radius, ∀ t ∈ Ioo d.bottom (d.bottom+δ),
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,t)).toReal = 0) ∧
      (∀ j, d.bottom+δ ≤ s j) := by
  classical
  obtain ⟨δ,hδ,hzero⟩ := (PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p (Or.inr hp) d).2.2.2.2.1
  have hcontact := (PParabolic.Capacity.Internal.Necessity.finite_cube_union_potential_contact_terminal_mass hn p (Or.inr hp)
    d N x0 r s T hr hst hK).2.2.1
  refine ⟨δ,hδ,hzero,?_⟩
  intro j
  let C := Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j))
  have hx : x0 j ∈ C := by
    intro i _
    exact ⟨le_rfl,by linarith [hr j]⟩
  have hk : (x0 j,s j) ∈ d.compactSet := by
    rw [hK]
    exact mem_iUnion.mpr ⟨j,hx,le_rfl,(hst j).le⟩
  have hb : d.bottom < s j := (d.subset hk).2.1
  by_contra hno
  have hs : s j < d.bottom+δ := lt_of_not_ge hno
  let u := min (T j) (d.bottom+δ)
  have hu : s j < u := lt_min (hst j) hs
  let t := (s j+u)/2
  have hst' : s j < t := by dsimp [t]; linarith
  have htU : t < u := by dsimp [t]; linarith
  have htT : t ≤ T j := (htU.le.trans (min_le_left _ _))
  have htδ : t < d.bottom+δ := htU.trans_le (min_le_right _ _)
  have htb : d.bottom < t := hb.trans hst'
  have hc := congrArg EReal.toReal (hcontact j (x0 j,t) ⟨hx,hst',htT⟩)
  have hz := hzero (x0 j) (d.subset hk).1 t ⟨htb,htδ⟩
  simp only [EReal.toReal_coe] at hc
  change (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x0 j,t)).toReal = 0 at hz
  rw [hz] at hc
  linarith [d.height_pos]

/-- The source time pairing decomposes into its terminal and transition terms. -/
private theorem compactPotential_symmetric_time_cutoff_decomposition
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (N : ℕ) (x0 : Fin N → PParabolic.Space n)
    (r s T : Fin N → ℝ) (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (eps : ℝ) (heps : 0 < eps) (κ : ℝ → ℝ)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκn : ∀ t, 0 ≤ κ t) (hκi : ∫ t, κ t = 1)
    (hκsupp : tsupport κ ⊆ Ioo (-eps) eps) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    let V : PParabolic.Space n × ℝ → ℝ := fun z => ∫ t : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ (t-u)) * κ (z.2-t)
    let D : PParabolic.Space n × ℝ → ℝ := fun z => ∫ t : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ (t-u)) * deriv κ (z.2-t)
    ∃ δ : ℝ, 0 < δ ∧
      (∀ x ∈ PParabolic.euclideanBall d.radius, ∀ t ∈ Ioo d.bottom (d.bottom+δ), P (x,t) = 0) ∧
      (∀ j, d.bottom+δ ≤ s j) ∧ ∀ R : ℝ, d.bottom+δ < R →
      ∀ chi : ℝ → ℝ → ℝ,
      (∀ S, ContDiff ℝ (⊤ : ℕ∞) (chi S)) →
      (∀ S t, t ≤ S → chi S t = 1) →
      (∀ S t, S+1 ≤ t → chi S t = 0) →
      (∀ S t, |deriv (chi S) t| ≤ 2) →
      ∀ θ : ℝ → ℝ, tsupport θ ⊆ Ioo (d.bottom+δ/8) (R+2) →
      (∀ t, d.bottom+δ/2 ≤ t → θ t = chi R t) →
      (∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo (d.bottom+δ/8) (R+2),
        P z * (deriv θ z.2 * V z + θ z.2 * D z)) =
      (∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom (R+1),
        chi R z.2 * (P z * D z)) +
      ∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo R (R+1),
        deriv (chi R) z.2 * (P z * V z) := by
  dsimp only
  obtain ⟨δ,hδ,hzero,hboxes⟩ := compactPotential_zero_strip_below_boxes hn p hp d N x0 r s T hr hst hK
  refine ⟨δ,hδ,hzero,hboxes,?_⟩
  intro R hR chi hχ hleft hright hder θ hθsupp heq
  have hbound := PParabolic.Capacity.Internal.Necessity.terminal_cutoff_abs_le_two chi hχ hleft hright hder
  have hI := compactPotential_symmetric_cutoff_time_integrable hn p hp d N x0 r s T hr hst hK
    eps heps κ hκ hcκ hκn hκi hκsupp (d.bottom+δ/8) (R+2) (chi R) (hχ R)
    2 2 (fun t => by simpa only [Real.norm_eq_abs] using hbound R t)
    (fun t => by simpa only [Real.norm_eq_abs] using hder R t)
  exact PParabolic.Capacity.Internal.Necessity.initial_cutoff_time_integral_decomposition (PParabolic.euclideanBall d.radius)
    (PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet d.bottom δ R hδ hR
    (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal)
    (fun z => ∫ t : ℝ, (∫ u : ℝ,
      (if d.bottom < u then (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (z.1,u)).toReal else 0) * κ (t-u)) * κ (z.2-t))
    (fun z => ∫ t : ℝ, (∫ u : ℝ,
      (if d.bottom < u then (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (z.1,u)).toReal else 0) * κ (t-u)) * deriv κ (z.2-t))
    θ (chi R) hzero hθsupp heq (hχ R) (hleft R) (hright R) hI.1 hI.2
/-- The actual prescribed bottom-and-terminal cutoff has vanishing time pairing. -/
private theorem compactPotential_symmetric_prescribed_time_pairing_limit
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (N : ℕ) (x0 : Fin N → PParabolic.Space n)
    (r s T : Fin N → ℝ) (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (eps : ℝ) (heps : 0 < eps) (κ : ℝ → ℝ)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκn : ∀ t, 0 ≤ κ t) (hκi : ∫ t, κ t = 1)
    (heven : ∀ t, κ (-t) = κ t) (hκsupp : tsupport κ ⊆ Ioo (-eps) eps) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    let V : PParabolic.Space n × ℝ → ℝ := fun z => ∫ t : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ (t-u)) * κ (z.2-t)
    let D : PParabolic.Space n × ℝ → ℝ := fun z => ∫ t : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ (t-u)) * deriv κ (z.2-t)
    ∃ (δ : ℝ) (chi θ : ℝ → ℝ → ℝ), 0 < δ ∧
      (∀ x ∈ PParabolic.euclideanBall d.radius, ∀ t ∈ Ioo d.bottom (d.bottom+δ), P (x,t) = 0) ∧
      (∀ R, ContDiff ℝ (⊤ : ℕ∞) (chi R)) ∧
      (∀ R t, t ≤ R → chi R t = 1) ∧
      (∀ R t, R+1 ≤ t → chi R t = 0) ∧
      (∀ R t, |deriv (chi R) t| ≤ 2) ∧
      (∀ R, d.bottom+δ < R →
        ContDiff ℝ (⊤ : ℕ∞) (θ R) ∧ HasCompactSupport (θ R) ∧
        tsupport (θ R) ⊆ Ioo (d.bottom+δ/8) (R+2) ∧
        (∀ t, d.bottom+δ/2 ≤ t → θ R t = chi R t)) ∧
      (∀ R, d.top < R → d.bottom+δ < R →
        d.compactSet ⊆ PParabolic.euclideanBall d.radius ×ˢ Ioo (d.bottom+δ/8) (R+2)) ∧
      (∀ R, d.top < R → d.bottom+δ < R → ∀ z ∈ d.compactSet, θ R z.2 = 1) ∧
      Tendsto (fun R => ∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo (d.bottom+δ/8) (R+2),
        P z * (deriv (θ R) z.2 * V z + θ R z.2 * D z)) atTop (𝓝 0) := by
  classical
  dsimp only
  obtain ⟨δ,hδ,hzero,hboxes,hdecomp⟩ := compactPotential_symmetric_time_cutoff_decomposition
    hn p hp d N x0 r s T hr hst hK eps heps κ hκ hcκ hκn hκi hκsupp
  obtain ⟨chi,hsm,hleft,hright,hder,hcut,htransition⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_symmetric_terminal_time_terms hn p hp d eps heps κ hκ hcκ hκn hκi heven
      (hκsupp.trans Ioo_subset_Icc_self)
  have hex : ∀ R : ℝ, d.bottom+δ < R → ∃ θ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧
      tsupport θ ⊆ Ioo (d.bottom+δ/8) (R+2) ∧
      (∀ t, d.bottom+δ/2 ≤ t → θ t = chi R t) := by
    intro R hR
    obtain ⟨_a,_c,ha,hc,_hba,_hac,θ,hθ,hθc,hθsupp,_hzero,heq,_hone⟩ :=
      PParabolic.Capacity.Internal.Necessity.terminal_cutoff_with_source_initial_cutoff d.bottom δ R hδ hR chi hsm hleft hright
    subst _a
    subst _c
    exact ⟨θ,hθ,hθc,hθsupp,heq⟩
  choose θ hθ using hex
  let θ' : ℝ → ℝ → ℝ := fun R => if hR : d.bottom+δ < R then θ R hR else 0
  have hθ' : ∀ R, d.bottom+δ < R →
      ContDiff ℝ (⊤ : ℕ∞) (θ' R) ∧ HasCompactSupport (θ' R) ∧
      tsupport (θ' R) ⊆ Ioo (d.bottom+δ/8) (R+2) ∧
      (∀ t, d.bottom+δ/2 ≤ t → θ' R t = chi R t) := by
    intro R hR
    simpa only [θ', dif_pos hR] using hθ R hR
  have hθK : ∀ R, d.top < R → d.bottom+δ < R → ∀ z ∈ d.compactSet, θ' R z.2 = 1 := by
    intro R hRtop hR z hz
    have hz' : z ∈ ⋃ j : Fin N,
        (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)) := by
      rw [← hK]
      exact hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz'
    have hlow : d.bottom+δ/2 ≤ z.2 := by linarith [hboxes j,hj.2.1]
    rw [(hθ' R hR).2.2.2 z.2 hlow, hleft R z.2 (by linarith [(d.subset hz).2.2])]
  have hKQ : ∀ R, d.top < R → d.bottom+δ < R →
      d.compactSet ⊆ PParabolic.euclideanBall d.radius ×ˢ Ioo (d.bottom+δ/8) (R+2) := by
    intro R hRtop _hR z hz
    have hz' : z ∈ ⋃ j : Fin N,
        (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)) := by
      rw [← hK]
      exact hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz'
    refine ⟨(d.subset hz).1, ?_, ?_⟩
    · linarith [hboxes j,hj.2.1]
    · linarith [(d.subset hz).2.2]
  refine ⟨δ,chi,θ',hδ,hzero,hsm,hleft,hright,hder,hθ',hKQ,hθK,?_⟩
  have hsum := hcut.add htransition
  simp only [add_zero] at hsum
  apply hsum.congr'
  filter_upwards [eventually_gt_atTop (d.bottom+δ)] with R hR
  have hprops := hθ' R hR
  exact (hdecomp R hR chi hsm hleft hright hder (θ' R) hprops.2.2.1 hprops.2.2.2).symm
/-- Both prescribed slab pairings converge for one source gradient and measure. -/
private theorem compactPotential_symmetric_prescribed_space_time_limits
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (N : ℕ) (x0 : Fin N → PParabolic.Space n)
    (r s T : Fin N → ℝ) (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (eps : ℝ) (heps : 0 < eps) (κ : ℝ → ℝ)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκn : ∀ t, 0 ≤ κ t) (hκi : ∫ t, κ t = 1)
    (heven : ∀ t, κ (-t) = κ t) (hκsupp : tsupport κ ⊆ Ioo (-eps) eps) :
    let U := PParabolic.Capacity.continuation d
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    let V : PParabolic.Space n × ℝ → ℝ := fun z => ∫ t : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ (t-u)) * κ (z.2-t)
    let D : PParabolic.Space n × ℝ → ℝ := fun z => ∫ t : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ (t-u)) * deriv κ (z.2-t)
    ∃ (δ : ℝ) (chi θ : ℝ → ℝ → ℝ) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (μ : Measure U),
      0 < δ ∧ PParabolic.IsWeakSupersolutionWith p U P H ∧ IsLocallyFiniteMeasure μ ∧ μ.Regular ∧
      μ.support ⊆ {z : U | z.val ∈ d.compactSet} ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val) (volume.restrict U) ∧
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val z) = ∫ z : U, φ.val z.val ∂μ) ∧
      (∀ R, d.bottom+δ < R →
        ContDiff ℝ (⊤ : ℕ∞) (θ R) ∧ HasCompactSupport (θ R) ∧
        tsupport (θ R) ⊆ Ioo (d.bottom+δ/8) (R+2) ∧
        (∀ t, d.bottom+δ/2 ≤ t → θ R t = chi R t)) ∧
      (∀ R, d.top < R → d.bottom+δ < R →
        d.compactSet ⊆ PParabolic.euclideanBall d.radius ×ˢ Ioo (d.bottom+δ/8) (R+2)) ∧
      (∀ R, d.top < R → d.bottom+δ < R → ∀ z ∈ d.compactSet, θ R z.2 = 1) ∧
      let EH : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if d.bottom < z.2 then H z else 0
      let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => ∫ t : ℝ,
        κ (z.2-t) • (∫ u : ℝ, κ (t-u) • EH (z.1,u))
      Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (H z)) (G z)) (volume.restrict U) ∧
      Tendsto (fun R => ∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo (d.bottom+δ/8) (R+2),
        P z * (deriv (θ R) z.2 * V z + θ R z.2 * D z)) atTop (𝓝 0) ∧
      Tendsto (fun R => ∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo (d.bottom+δ/8) (R+2),
        inner ℝ (PParabolic.Equation.pFlux p (H z)) (θ R z.2 • G z)) atTop
        (𝓝 (∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (H z)) (G z))) := by
  dsimp only
  let U := PParabolic.Capacity.continuation d
  let B := PParabolic.euclideanBall (n := n) d.radius
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  obtain ⟨δ,chi,θ,hδ,hzero,hsm,hleft,hright,hder,hθ,hKQ,hθK,htime⟩ :=
    compactPotential_symmetric_prescribed_time_pairing_limit hn p hp d N x0 r s T hr hst hK
      eps heps κ hκ hcκ hκn hκi heven hκsupp
  have hcore := PParabolic.Capacity.Internal.Necessity.compactPotential_symmetric_source_core hn p hp d N x0 r s T hr hst hK
    eps heps κ hκ hcκ hκn hκi hκsupp
  dsimp only at hcore
  obtain ⟨_hslice,_hVc,_hDc,_hderiv,H,hraw,hEnergy,_hprofile,_hV,hG,_hW,μ,hμloc,hμreg,hsupp,_hfinite,hrep⟩ := hcore
  let EH : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if d.bottom < z.2 then H z else 0
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => ∫ t : ℝ,
    κ (z.2-t) • (∫ u : ℝ, κ (t-u) • EH (z.1,u))
  have hH : MemLp H p.q (volume.restrict U) := by
    apply (integrable_norm_rpow_iff hraw.1.2.1 p.q_ne_zero p.q_lt_top.ne).mp
    simpa only [p.q_toReal] using hEnergy
  have hUle : volume.restrict U ≤ (volume.restrict B).prod volume := by
    change volume.restrict (B ×ˢ Ioi d.bottom) ≤ _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  have hGU : MemLp G p.q (volume.restrict U) := hG.mono_measure hUle
  have hint : Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (H z)) (G z)) (volume.restrict U) :=
    PParabolic.Analysis.Internal.integrable_dual_inner p (PParabolic.Equation.Internal.memLp_pFlux p hH) hGU
  have hHstrip := PParabolic.Capacity.Internal.Necessity.source_potential_gradient_zero_on_zero_strip hn p hp d δ hzero H
    hraw.1.hasCoherentSpatialGradient
  have hlimit := PParabolic.Capacity.Internal.Necessity.terminal_cutoff_integrable_pairing_tendsto (volume.restrict U)
    (fun z => inner ℝ (PParabolic.Equation.pFlux p (H z)) (G z)) hint chi hsm hleft hright hder
  have hspace : Tendsto (fun R => ∫ z in B ×ˢ Ioo (d.bottom+δ/8) (R+2),
      inner ℝ (PParabolic.Equation.pFlux p (H z)) (θ R z.2 • G z)) atTop
      (𝓝 (∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (H z)) (G z))) := by
    apply hlimit.congr'
    filter_upwards [eventually_gt_atTop (d.bottom+δ)] with R hR
    have hθR := hθ R hR
    exact (PParabolic.Capacity.Internal.Necessity.initial_cutoff_spatial_integral_eq p B (PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet
      d.bottom δ R hδ H G (θ R) (chi R) hHstrip hθR.2.2.1 hθR.2.2.2).symm
  exact ⟨δ,chi,θ,H,μ,hδ,hraw,hμloc,hμreg,hsupp,hrep,hθ,hKQ,hθK,hint,htime,hspace⟩
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Comparison Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem prescribedCutoff_riesz_original_gradient {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (d : PParabolic.CapacityDatum n)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hRaw : PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d)
      (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) G) :
    let U := PParabolic.Capacity.continuation d
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    ∃ μ : Measure U, IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      μ.support ⊆ {z : U | z.val ∈ d.compactSet} ∧
      μ (Subtype.val ⁻¹' d.compactSet) < ⊤ ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ) (volume.restrict U) ∧
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ z) = ∫ z : U, φ.val z.val ∂μ := by
  let U := PParabolic.Capacity.continuation d
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have hU : IsOpen U := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  obtain ⟨_hweak,_hbound,⟨μ,hμl,hμr,⟨G0,hG0,hμrep⟩,hsupport⟩,_hrest⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p (Or.inr hp) d
  obtain ⟨hi,ν,hνl,hνr,hνrep⟩ := (PParabolic.IsWeakSupersolutionWith.Internal.exists_measure_original_gradient (hu := hRaw) hU)
  obtain ⟨ρ,_hρ,huniq⟩ := PParabolic.existsUnique_rieszMeasure p U hU P (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hRaw))
  have hμeq : μ = ρ := huniq μ ⟨hμl,hμr,G0,hG0,hμrep⟩
  have hνeq : ν = ρ := huniq ν ⟨hνl,hνr,G,hRaw.1.hasCoherentSpatialGradient,
    fun φ => ⟨hi φ,hνrep φ⟩⟩
  have hνμ : ν = μ := hνeq.trans hμeq.symm
  have hKsub : d.compactSet ⊆ U := by
    intro z hz
    exact ⟨(d.subset hz).1,(d.subset hz).2.1⟩
  let e : d.compactSet → U := fun z => ⟨z.val,hKsub z.property⟩
  have he : Continuous e := by fun_prop
  have hrange : Set.range e = (Subtype.val ⁻¹' d.compactSet : Set U) := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact x.property
    · intro hz
      exact ⟨⟨z.val,hz⟩,Subtype.ext rfl⟩
  have hcompact : IsCompact (Subtype.val ⁻¹' d.compactSet : Set U) := by
    rw [← hrange]
    exact @isCompact_range d.compactSet U inferInstance inferInstance
      (isCompact_iff_compactSpace.mp d.isCompact) e he
  let : IsLocallyFiniteMeasure μ := hμl
  have hfinite : μ (Subtype.val ⁻¹' d.compactSet) < ⊤ := hcompact.measure_lt_top
  refine ⟨μ,hμl,hμr,hsupport,hfinite,?_⟩
  intro φ
  exact ⟨hi φ,(hνrep φ).trans (by rw [hνμ])⟩

private theorem prescribedCutoff_tendsto_source_integral {α : Type*}
    [MeasurableSpace α] (μ : Measure α) (K : Set α) (hK : MeasurableSet K)
    (hμ : μ K < ∞) (f : ℕ → α → ℝ) (g : α → ℝ)
    (hfi : ∀ j, Integrable (f j) (μ.restrict K))
    (hgi : Integrable g (μ.restrict K))
    (hconv : TendstoUniformlyOn f g atTop K) :
    Tendsto (fun j => ∫ x, f j x ∂μ.restrict K) atTop
      (𝓝 (∫ x, g x ∂μ.restrict K)) := by
  let ν := μ.restrict K
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hμ.ne
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ : ℝ := ε / (ν.real univ + 1)
  have hν : 0 ≤ ν.real univ := measureReal_nonneg
  have hδ : 0 < δ := div_pos hε (by linarith)
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hconv) δ hδ] with j hj
  have hpoint : ∀ᵐ x ∂ν, ‖f j x-g x‖ ≤ δ := by
    filter_upwards [ae_restrict_mem hK] with x hx
    have h := hj x hx
    rw [Real.dist_eq] at h
    rw [Real.norm_eq_abs,abs_sub_comm]
    exact le_of_lt h
  have hi := norm_integral_le_of_norm_le_const (μ := ν) hpoint
  rw [integral_sub (hfi j) hgi] at hi
  rw [Real.dist_eq]
  calc
    |(∫ x, f j x ∂ν) - (∫ x, g x ∂ν)| =
        ‖(∫ x, f j x ∂ν) - (∫ x, g x ∂ν)‖ := by
          rw [Real.norm_eq_abs]
    _ ≤ δ * ν.real univ := hi
    _ < ε := by
      dsimp [δ]
      have hden : 0 < ν.real univ + 1 := by linarith
      have hrat : ν.real univ / (ν.real univ + 1) < 1 :=
        (div_lt_one hden).2 (by linarith)
      have : (ε / (ν.real univ + 1)) * ν.real univ =
          ε * (ν.real univ / (ν.real univ + 1)) := by ring
      rw [this]
      nlinarith

private theorem prescribedCutoff_uniform_source_pairing {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (d : PParabolic.CapacityDatum n)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hRaw : PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d)
      (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) G)
    (v : PParabolic.Capacity.continuation d → ℝ) (φ : ℕ → PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d))
    (hcont : ContinuousOn v (Subtype.val ⁻¹' d.compactSet))
    (hconv : TendstoUniformlyOn (fun j (z : PParabolic.Capacity.continuation d) => (φ j).val z.val) v
      atTop (Subtype.val ⁻¹' d.compactSet)) :
    ∃ μ : Measure (PParabolic.Capacity.continuation d),
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      μ.support ⊆ {z : PParabolic.Capacity.continuation d | z.val ∈ d.compactSet} ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) G φ)
          (volume.restrict (PParabolic.Capacity.continuation d)) ∧
        (∫ z in PParabolic.Capacity.continuation d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) G φ z) =
          ∫ z : PParabolic.Capacity.continuation d, φ.val z.val ∂μ) ∧
      Integrable v μ ∧
      Tendsto (fun j => ∫ z : PParabolic.Capacity.continuation d, (φ j).val z.val ∂μ)
        atTop (𝓝 (∫ z, v z ∂μ)) := by
  let U := PParabolic.Capacity.continuation d
  let K : Set U := Subtype.val ⁻¹' d.compactSet
  obtain ⟨μ,hμl,hμr,hsupp,hfin,hrep⟩ := prescribedCutoff_riesz_original_gradient hn p hp d G hRaw
  let : IsLocallyFiniteMeasure μ := hμl
  have hKU : d.compactSet ⊆ U := by
    intro z hz
    exact ⟨(d.subset hz).1,(d.subset hz).2.1⟩
  let e : d.compactSet → U := fun z => ⟨z.val,hKU z.property⟩
  have he : Continuous e := by fun_prop
  have hrange : Set.range e = K := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact x.property
    · intro hz
      exact ⟨⟨z.val,hz⟩,Subtype.ext rfl⟩
  have hcompact : IsCompact K := by
    rw [← hrange]
    exact @isCompact_range d.compactSet U inferInstance inferInstance
      (isCompact_iff_compactSpace.mp d.isCompact) e he
  have hmeas : MeasurableSet K := hcompact.isClosed.measurableSet
  have hzero : μ Kᶜ = 0 := by
    apply le_antisymm
    · exact (measure_mono (compl_subset_compl.mpr hsupp)).trans_eq μ.measure_compl_support
    · exact zero_le
  have haek : ∀ᵐ z ∂μ, z ∈ K := by
    have hh := (measure_eq_zero_iff_ae_notMem).mp hzero
    filter_upwards [hh] with z hz
    exact not_not.mp hz
  have hrestrict : μ.restrict K = μ := Measure.restrict_eq_self_of_ae_mem haek
  have hv : Integrable v (μ.restrict K) := hcont.integrableOn_compact hcompact
  have hφ (j : ℕ) : Integrable (fun z : U => (φ j).val z.val) (μ.restrict K) :=
    (PParabolic.Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.integrable_restrictSmoothTest μ (φ j)).restrict
  have hlim := prescribedCutoff_tendsto_source_integral μ K hmeas hfin _ v hφ hv hconv
  rw [hrestrict] at hv hlim
  exact ⟨μ,hμl,hμr,hsupp,hrep,hv,hlim⟩


private theorem prescribedCutoff_weak_pairing_tendsto_of_strong_tests {n : ℕ} (p : PParabolic.Exponent)
    (Q : Set (PParabolic.Space n × ℝ)) (P : PParabolic.Space n × ℝ → ℝ)
    (H L : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (D : PParabolic.Space n × ℝ → ℝ)
    (φ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hP : MemLp P 2 (volume.restrict Q))
    (hH : MemLp H p.q (volume.restrict Q))
    (hL : MemLp L p.q (volume.restrict Q))
    (hD : MemLp D 2 (volume.restrict Q))
    (ht : ∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ j)) 2 (volume.restrict Q))
    (hg : ∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j)) p.q (volume.restrict Q))
    (htlim : Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ j)-D)
      2 (volume.restrict Q)) atTop (𝓝 0))
    (hglim : Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j)-L)
      p.q (volume.restrict Q)) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H (φ j) z) atTop
      (𝓝 (∫ z in Q, -P z*D z + inner ℝ (PParabolic.Equation.pFlux p (H z)) (L z))) := by
  let μ := volume.restrict Q
  have hzero : Tendsto (fun _ : ℕ => eLpNorm (P-P) 2 μ) atTop (𝓝 0) := by
    simp only [sub_self,eLpNorm_zero]
    exact tendsto_const_nhds
  have htime := PParabolic.Analysis.Internal.EnergyDiagonal.tendsto_integral_mul_of_eLpNorm
    (fun _ : ℕ => hP) ht hP hD hzero htlim
  have hflux := PParabolic.Equation.Internal.memLp_pFlux p hH
  have hzeroG : Tendsto (fun _ : ℕ => eLpNorm
      (fun z => PParabolic.Equation.pFlux p (H z)-PParabolic.Equation.pFlux p (H z)) p.dual.q μ) atTop (𝓝 0) := by
    have hz : (fun z => PParabolic.Equation.pFlux p (H z)-PParabolic.Equation.pFlux p (H z)) =
        (0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) := by funext z; exact sub_self _
    rw [hz,eLpNorm_zero]
    exact tendsto_const_nhds
  have hspace := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_integral_dual_inner_of_eLpNorm p hflux hL
    (Eventually.of_forall fun j => ⟨hflux,hg j⟩) hzeroG hglim
  have htimeInt (j : ℕ) : Integrable (fun z => -P z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ j) z) μ :=
    by
      convert (hP.integrable_mul (ht j)).neg using 1
      funext z
      simp only [Pi.neg_apply,Pi.mul_apply,neg_mul]
  have hspaceInt (j : ℕ) : Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (H z))
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j) z)) μ := PParabolic.Analysis.Internal.integrable_dual_inner p hflux (hg j)
  have htimeFinal : Integrable (fun z => -P z * D z) μ :=
    by
      convert (hP.integrable_mul hD).neg using 1
      funext z
      simp only [Pi.neg_apply,Pi.mul_apply,neg_mul]
  have hspaceFinal : Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (H z)) (L z)) μ :=
    PParabolic.Analysis.Internal.integrable_dual_inner p hflux hL
  dsimp only [μ] at htimeInt hspaceInt htimeFinal hspaceFinal
  have hsum := htime.neg.add hspace
  have heq (j : ℕ) : (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H (φ j) z) =
      -(∫ z in Q, P z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ j) z) +
        ∫ z in Q, inner ℝ (PParabolic.Equation.pFlux p (H z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j) z) := by
    change (∫ z in Q, -P z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ j) z +
      inner ℝ (PParabolic.Equation.pFlux p (H z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j) z)) = _
    rw [integral_add (htimeInt j) (hspaceInt j)]
    simp only [neg_mul,integral_neg]
  have heqFinal : (∫ z in Q, -P z*D z + inner ℝ (PParabolic.Equation.pFlux p (H z)) (L z)) =
      -(∫ z in Q, P z*D z) + ∫ z in Q, inner ℝ (PParabolic.Equation.pFlux p (H z)) (L z) := by
    rw [integral_add htimeFinal hspaceFinal]
    simp only [neg_mul,integral_neg]
  simpa only [heq,heqFinal] using hsum

/-- Actual compact Riesz and energy pairings have the same regularized limit. -/
private theorem prescribedCutoff_source_weak_pairing_limit {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (d : PParabolic.CapacityDatum n)
    (Q : Set (PParabolic.Space n × ℝ)) (hQbounded : Bornology.IsBounded Q)
    (hQU : Q ⊆ PParabolic.Capacity.continuation d)
    (H L : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (D : PParabolic.Space n × ℝ → ℝ)
    (hRaw : PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d)
      (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) H)
    (hEnergy : Integrable (fun z => ‖H z‖ ^ p.val) (volume.restrict (PParabolic.Capacity.continuation d)))
    (v : PParabolic.Capacity.continuation d → ℝ) (φ : ℕ → PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d))
    (hcont : ContinuousOn v (Subtype.val ⁻¹' d.compactSet))
    (hconv : TendstoUniformlyOn (fun j (z : PParabolic.Capacity.continuation d) => (φ j).val z.val) v
      atTop (Subtype.val ⁻¹' d.compactSet))
    (hsupport : ∀ j, tsupport (φ j).val ⊆ Q)
    (hL : MemLp L p.q (volume.restrict Q)) (hD : MemLp D 2 (volume.restrict Q))
    (ht : ∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ j).val) 2 (volume.restrict Q))
    (hg : ∀ j, MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val) p.q (volume.restrict Q))
    (htlim : Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ j).val-D)
      2 (volume.restrict Q)) atTop (𝓝 0))
    (hglim : Tendsto (fun j => eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val-L)
      p.q (volume.restrict Q)) atTop (𝓝 0)) :
    let U := PParabolic.Capacity.continuation d
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    ∃ μ : Measure U, IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      μ.support ⊆ {z : U | z.val ∈ d.compactSet} ∧ Integrable v μ ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ z) = ∫ z : U, φ.val z.val ∂μ) ∧
      Tendsto (fun j => ∫ z : U, (φ j).val z.val ∂μ) atTop (𝓝 (∫ z, v z ∂μ)) ∧
      Tendsto (fun j => ∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H (φ j).val z) atTop
        (𝓝 (∫ z in Q, -P z*D z + inner ℝ (PParabolic.Equation.pFlux p (H z)) (L z))) ∧
      (∫ z, v z ∂μ) = ∫ z in Q, -P z*D z + inner ℝ (PParabolic.Equation.pFlux p (H z)) (L z) := by
  let U := PParabolic.Capacity.continuation d
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hQbounded.measure_lt_top.ne
  have hPmeas : AEStronglyMeasurable P (volume.restrict Q) :=
    hRaw.1.1.mono_measure (Measure.restrict_mono hQU le_rfl)
  have hP : MemLp P 2 (volume.restrict Q) := by
    apply MemLp.of_bound hPmeas d.height
    filter_upwards [ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi).measurableSet |>.filter_mono
      (ae_mono (Measure.restrict_mono hQU le_rfl))] with z hz
    have hb := (PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p (Or.inr hp) d).2.1 z hz
    change ‖P z‖ ≤ d.height
    rw [Real.norm_eq_abs,abs_of_nonneg hb.1]
    exact hb.2
  have hHm : MemLp H p.q (volume.restrict U) := by
    apply (integrable_norm_rpow_iff hRaw.1.2.1 p.q_ne_zero p.q_lt_top.ne).mp
    simpa only [p.q_toReal] using hEnergy
  have hHQ := hHm.mono_measure (Measure.restrict_mono hQU le_rfl)
  obtain ⟨μ,hμl,hμr,hsupp,hrep,hvi,hsource⟩ :=
    prescribedCutoff_uniform_source_pairing hn p hp d H hRaw v φ hcont hconv
  have henergy := prescribedCutoff_weak_pairing_tendsto_of_strong_tests p Q P H L D
    (fun j => (φ j).val) hP hHQ hL hD ht hg htlim hglim
  have heq (j : ℕ) : (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H (φ j).val z) =
      ∫ z : U, (φ j).val z.val ∂μ := by
    calc
      _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H (φ j).val z :=
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun z hz => PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p P H (φ j).val
            (fun hzφ => hz (hsupport j hzφ)))
      _ = ∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H (φ j).val z :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun z hz => PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p P H (φ j).val
            (fun hzφ => hz (hQU (hsupport j hzφ))))).symm
      _ = _ := (hrep (φ j)).2
  have hsource' : Tendsto (fun j => ∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H (φ j).val z)
      atTop (𝓝 (∫ z : U, v z ∂μ)) := by
    simpa only [heq] using hsource
  have hidentity := tendsto_nhds_unique hsource' henergy
  exact ⟨μ,hμl,hμr,hsupp,hvi,fun φ => (hrep φ).2,hsource,henergy,hidentity⟩

/-- The symmetric regularization satisfies the source identity with a prescribed cutoff. -/
private theorem compactPotential_symmetric_prescribed_cutoff_pairing
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (N : ℕ) (x0 : Fin N → PParabolic.Space n)
    (r s T : Fin N → ℝ) (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (ε : ℝ) (hε : 0 < ε) (κ : ℝ → ℝ)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκnonneg : ∀ t, 0 ≤ κ t) (hκmass : ∫ t, κ t = 1)
    (hκsupp : tsupport κ ⊆ Ioo (-ε) ε)
    (a c : ℝ) (hba : d.bottom < a) (hac : a < c)
    (hKQ : d.compactSet ⊆ PParabolic.euclideanBall d.radius ×ˢ Ioo a c)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ)
    (hsθ : tsupport θ ⊆ Ioo a c) :
    let U := PParabolic.Capacity.continuation d
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall d.radius ×ˢ Ioo a c
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    let V : PParabolic.Space n × ℝ → ℝ := fun z => ∫ t : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ (t-u)) * κ (z.2-t)
    let Dt : PParabolic.Space n × ℝ → ℝ := fun z => ∫ t : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ (t-u)) * deriv κ (z.2-t)
    ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (μ : Measure U),
      PParabolic.IsWeakSupersolutionWith p U P H ∧ IsLocallyFiniteMeasure μ ∧ μ.Regular ∧
      μ.support ⊆ {z : U | z.val ∈ d.compactSet} ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ z) = ∫ z : U, φ.val z.val ∂μ) ∧
      let EH : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if d.bottom < z.2 then H z else 0
      let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => θ z.2 •
        (∫ t : ℝ, κ (z.2-t) • (∫ u : ℝ, κ (t-u) • EH (z.1,u)))
      let D : PParabolic.Space n × ℝ → ℝ := fun z => deriv θ z.2 * V z + θ z.2 * Dt z
      Integrable (fun z : U => θ z.val.2 * V z.val) μ ∧
      (∫ z : U, θ z.val.2 * V z.val ∂μ) =
        ∫ z in Q, -P z * D z + inner ℝ (PParabolic.Equation.pFlux p (H z)) (G z) := by
  dsimp only
  let U := PParabolic.Capacity.continuation d
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall d.radius ×ˢ Ioo a c
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
  let V : PParabolic.Space n × ℝ → ℝ := fun z => ∫ t : ℝ,
    (∫ u : ℝ, E (z.1,u) * κ (t-u)) * κ (z.2-t)
  let Dt : PParabolic.Space n × ℝ → ℝ := fun z => ∫ t : ℝ,
    (∫ u : ℝ, E (z.1,u) * κ (t-u)) * deriv κ (z.2-t)
  have hQbounded : Bornology.IsBounded Q := (PParabolic.Analysis.isBounded_euclideanBall d.radius).prod (Metric.isBounded_Ioo _ _)
  have hQU : Q ⊆ U := fun _ hz => ⟨hz.1,hba.trans hz.2.1⟩
  have happ := PParabolic.Capacity.Internal.Necessity.compactPotential_symmetric_smooth_approximation hn p hp d N x0 r s T hr hst hK
    ε hε κ hκ hcκ hκnonneg hκmass hκsupp a c hba hac hKQ θ hθ hcθ hsθ
  dsimp only at happ
  obtain ⟨_hslice,_hVc,_hDtc,_hder,H,hRaw,hEnergy,_hprofile,_hW,hvcont,hD,hG,ψ,hSupp,hUni,hDt,hDx,hDconv,hGconv,_hVconv⟩ := happ
  let EH : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if d.bottom < z.2 then H z else 0
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => θ z.2 •
    (∫ t : ℝ, κ (z.2-t) • (∫ u : ℝ, κ (t-u) • EH (z.1,u)))
  let D : PParabolic.Space n × ℝ → ℝ := fun z => deriv θ z.2 * V z + θ z.2 * Dt z
  obtain ⟨μ,hμl,hμr,hμsupp,hvint,hμrep,_hμlim,_hElim,hEeq⟩ :=
    prescribedCutoff_source_weak_pairing_limit hn p hp d Q hQbounded hQU
      H G D hRaw hEnergy (fun z : U => θ z.val.2 * V z.val) ψ
      hvcont hUni hSupp hG hD hDt hDx hDconv hGconv
  exact ⟨H,μ,hRaw,hμl,hμr,hμsupp,hμrep,hvint,hEeq⟩
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Comparison Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

/-- On a source-support cutoff the finite-slab pairing uses the uncut source. -/
private theorem compactPotential_symmetric_prescribed_cutoff_source_identity
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (N : ℕ) (x0 : Fin N → PParabolic.Space n)
    (r s T : Fin N → ℝ) (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (ε : ℝ) (hε : 0 < ε) (κ : ℝ → ℝ)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκnonneg : ∀ t, 0 ≤ κ t) (hκmass : ∫ t, κ t = 1)
    (hκsupp : tsupport κ ⊆ Ioo (-ε) ε)
    (a c : ℝ) (hba : d.bottom < a) (hac : a < c)
    (hKQ : d.compactSet ⊆ PParabolic.euclideanBall d.radius ×ˢ Ioo a c)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ)
    (hsθ : tsupport θ ⊆ Ioo a c) (hθone : ∀ z ∈ d.compactSet, θ z.2 = 1) :
    let U := PParabolic.Capacity.continuation d
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall d.radius ×ˢ Ioo a c
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    let V : PParabolic.Space n × ℝ → ℝ := fun z => ∫ t : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ (t-u)) * κ (z.2-t)
    let Dt : PParabolic.Space n × ℝ → ℝ := fun z => ∫ t : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ (t-u)) * deriv κ (z.2-t)
    ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (μ : Measure U),
      PParabolic.IsWeakSupersolutionWith p U P H ∧ IsLocallyFiniteMeasure μ ∧ μ.Regular ∧
      μ.support ⊆ {z : U | z.val ∈ d.compactSet} ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ z) = ∫ z : U, φ.val z.val ∂μ) ∧
      let EH : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if d.bottom < z.2 then H z else 0
      let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => θ z.2 •
        (∫ t : ℝ, κ (z.2-t) • (∫ u : ℝ, κ (t-u) • EH (z.1,u)))
      let D : PParabolic.Space n × ℝ → ℝ := fun z => deriv θ z.2 * V z + θ z.2 * Dt z
      Integrable (fun z : U => V z.val) (μ.restrict (Subtype.val ⁻¹' d.compactSet)) ∧
      (∫ z : U, V z.val ∂μ.restrict (Subtype.val ⁻¹' d.compactSet)) =
        ∫ z in Q, -P z * D z + inner ℝ (PParabolic.Equation.pFlux p (H z)) (G z) := by
  dsimp only
  let U := PParabolic.Capacity.continuation d
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
  let V : PParabolic.Space n × ℝ → ℝ := fun z => ∫ t : ℝ,
    (∫ u : ℝ, E (z.1,u) * κ (t-u)) * κ (z.2-t)
  obtain ⟨H,μ,hraw,hμloc,hμreg,hsupp,hrep,hint,hpair⟩ :=
    compactPotential_symmetric_prescribed_cutoff_pairing hn p hp d N x0 r s T hr hst hK
      ε hε κ hκ hcκ hκnonneg hκmass hκsupp a c hba hac hKQ θ hθ hcθ hsθ
  let : μ.Regular := hμreg
  have haek : ∀ᵐ z ∂μ, z.val ∈ d.compactSet := by
    have hz : μ (Subtype.val ⁻¹' d.compactSet)ᶜ = 0 := by
      apply le_antisymm
      · exact (measure_mono (compl_subset_compl.mpr hsupp)).trans_eq μ.measure_compl_support
      · exact zero_le
    have hh := (measure_eq_zero_iff_ae_notMem).mp hz
    filter_upwards [hh] with z hz
    exact not_not.mp hz
  have hrestrict : μ.restrict (Subtype.val ⁻¹' d.compactSet) = μ :=
    Measure.restrict_eq_self_of_ae_mem haek
  have heq : (fun z : U => θ z.val.2 * V z.val) =ᵐ[μ] (fun z : U => V z.val) := by
    filter_upwards [haek] with z hz
    rw [hθone z.val hz, one_mul]
  refine ⟨H,μ,hraw,hμloc,hμreg,hsupp,hrep,?_,?_⟩
  · rw [hrestrict]
    exact hint.congr heq
  · rw [hrestrict, ← integral_congr_ae heq]
    exact hpair
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Comparison Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity
/-- The prescribed slab pairing uses the unique source measure and its unique gradient. -/
private theorem compactPotential_prescribed_fixed_source_pairing
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (N : ℕ) (x0 : Fin N → PParabolic.Space n)
    (r s T : Fin N → ℝ) (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (ε : ℝ) (hε : 0 < ε) (κ : ℝ → ℝ)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκnonneg : ∀ t, 0 ≤ κ t) (hκmass : ∫ t, κ t = 1)
    (hκsupp : tsupport κ ⊆ Ioo (-ε) ε)
    (a c : ℝ) (hba : d.bottom < a) (hac : a < c)
    (hKQ : d.compactSet ⊆ PParabolic.euclideanBall d.radius ×ˢ Ioo a c)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ)
    (hsθ : tsupport θ ⊆ Ioo a c) (hθone : ∀ z ∈ d.compactSet, θ z.2 = 1)
    (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (μ : Measure (PParabolic.Capacity.continuation d))
    (hraw : PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d)
      (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) H)
    (hμloc : IsLocallyFiniteMeasure μ) (hμreg : μ.Regular)
    (hrep : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
      (∫ z in PParabolic.Capacity.continuation d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
        (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) H φ.val z) =
        ∫ z : PParabolic.Capacity.continuation d, φ.val z.val ∂μ) :
    let U := PParabolic.Capacity.continuation d
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall d.radius ×ˢ Ioo a c
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    let V : PParabolic.Space n × ℝ → ℝ := fun z => ∫ t : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ (t-u)) * κ (z.2-t)
    let Dt : PParabolic.Space n × ℝ → ℝ := fun z => ∫ t : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ (t-u)) * deriv κ (z.2-t)
    ∃ J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p U P J ∧ H =ᵐ[volume.restrict U] J ∧
      let EJ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if d.bottom < z.2 then J z else 0
      let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => θ z.2 •
        (∫ t : ℝ, κ (z.2-t) • (∫ u : ℝ, κ (t-u) • EJ (z.1,u)))
      let D : PParabolic.Space n × ℝ → ℝ := fun z => deriv θ z.2 * V z + θ z.2 * Dt z
      (∫ z : U, V z.val ∂μ.restrict (Subtype.val ⁻¹' d.compactSet)) =
        ∫ z in Q, -P z * D z + inner ℝ (PParabolic.Equation.pFlux p (J z)) (G z) := by
  dsimp only
  let U := PParabolic.Capacity.continuation d
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have hU : IsOpen U := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  obtain ⟨J,ν,hJ,hνloc,hνreg,_hsupp,hνrep,_hv,hpair⟩ :=
    compactPotential_symmetric_prescribed_cutoff_source_identity hn p hp d N x0 r s T hr hst hK
      ε hε κ hκ hcκ hκnonneg hκmass hκsupp a c hba hac hKQ θ hθ hcθ hsθ hθone
  obtain ⟨hiH,_νH,_hνHloc,_hνHreg,_hνHrep⟩ := (PParabolic.IsWeakSupersolutionWith.Internal.exists_measure_original_gradient (hu := hraw) hU)
  obtain ⟨hiJ,_νJ,_hνJloc,_hνJreg,_hνJrep⟩ := (PParabolic.IsWeakSupersolutionWith.Internal.exists_measure_original_gradient (hu := hJ) hU)
  obtain ⟨σ,_hσ,huniq⟩ := PParabolic.existsUnique_rieszMeasure p U hU P (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hraw))
  have hμeq : μ = σ := huniq μ ⟨hμloc,hμreg,H,hraw.1.hasCoherentSpatialGradient,
    fun φ => ⟨hiH φ,hrep φ⟩⟩
  have hνeq : ν = σ := huniq ν ⟨hνloc,hνreg,J,hJ.1.hasCoherentSpatialGradient,
    fun φ => ⟨hiJ φ,hνrep φ⟩⟩
  have hνμ : ν = μ := hνeq.trans hμeq.symm
  obtain ⟨_,_,_,_,hgraduniq⟩ := PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hU P
    hraw.1.localBochnerSobolev
  have hHJ : H =ᵐ[volume.restrict U] J :=
    (hgraduniq H hraw.1.coherent.1 hraw.1.coherent.2).1.symm.trans
      (hgraduniq J hJ.1.coherent.1 hJ.1.coherent.2).1
  refine ⟨J,hJ,hHJ,?_⟩
  rw [← hνμ]
  exact hpair
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Comparison Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity
/-- The two standard literal formulas for double temporal averaging agree. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.double_time_convolution_literal_shift
    {n : ℕ} (κ : ℝ → ℝ) (F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) :
    (fun z : PParabolic.Space n × ℝ => ∫ t : ℝ, κ (z.2-t) • (∫ u : ℝ, κ (t-u) • F (z.1,u))) =
    (fun z => ∫ s : ℝ, κ s • (∫ t : ℝ, κ t • F (z.1,z.2-s-t))) := by
  have hshift (f : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) :
      (fun z : PParabolic.Space n × ℝ => ∫ u : ℝ, κ (z.2-u) • f (z.1,u)) =
        (fun z : PParabolic.Space n × ℝ => ∫ u : ℝ, κ u • f (z.1,z.2-u)) := by
    funext z
    simpa only [sub_sub_cancel] using
      (MeasureTheory.integral_sub_left_eq_self
        (fun u : ℝ => κ u • f (z.1,z.2-u)) volume z.2)
  let A : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => ∫ u : ℝ, κ (z.2-u) • F (z.1,u)
  change (fun z : PParabolic.Space n × ℝ => ∫ t : ℝ, κ (z.2-t) • A (z.1,t)) = _
  rw [hshift A]
  funext z
  apply integral_congr_ae
  filter_upwards [] with s
  have h := congrFun (hshift F) (z.1,z.2-s)
  change A (z.1,z.2-s) = _ at h
  rw [h]
/-- A symmetric source pairing equals the global fixed-gradient flux pairing. -/
private theorem compactPotential_symmetric_source_global_pairing
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (N : ℕ) (x0 : Fin N → PParabolic.Space n)
    (r s T : Fin N → ℝ) (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (eps : ℝ) (heps : 0 < eps) (κ : ℝ → ℝ)
    (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκn : ∀ t, 0 ≤ κ t) (hκi : ∫ t, κ t = 1)
    (heven : ∀ t, κ (-t) = κ t) (hκsupp : tsupport κ ⊆ Ioo (-eps) eps) :
    let U := PParabolic.Capacity.continuation d
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    let V : PParabolic.Space n × ℝ → ℝ := fun z => ∫ t : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ (t-u)) * κ (z.2-t)
    ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (μ : Measure U),
      PParabolic.IsWeakSupersolutionWith p U P H ∧ IsLocallyFiniteMeasure μ ∧ μ.Regular ∧
      μ.support ⊆ {z : U | z.val ∈ d.compactSet} ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val z) = ∫ z : U, φ.val z.val ∂μ) ∧
      let EH : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if d.bottom < z.2 then H z else 0
      let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => ∫ t : ℝ,
        κ (z.2-t) • (∫ u : ℝ, κ (t-u) • EH (z.1,u))
      (∫ z : U, V z.val ∂μ.restrict (Subtype.val ⁻¹' d.compactSet)) =
        ∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (H z)) (G z) := by
  classical
  dsimp only
  let U := PParabolic.Capacity.continuation d
  let B := PParabolic.euclideanBall (n := n) d.radius
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
  let V : PParabolic.Space n × ℝ → ℝ := fun z => ∫ t : ℝ,
    (∫ u : ℝ, E (z.1,u) * κ (t-u)) * κ (z.2-t)
  let D : PParabolic.Space n × ℝ → ℝ := fun z => ∫ t : ℝ,
    (∫ u : ℝ, E (z.1,u) * κ (t-u)) * deriv κ (z.2-t)
  obtain ⟨δ,chi,θ,H,μ,hδ,hraw,hμloc,hμreg,hsupp,hrep,hθ,hKQ,hθK,hint,htime,hspace⟩ :=
    compactPotential_symmetric_prescribed_space_time_limits hn p hp d N x0 r s T hr hst hK
      eps heps κ hκ hcκ hκn hκi heven hκsupp
  let EH : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if d.bottom < z.2 then H z else 0
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => ∫ t : ℝ,
    κ (z.2-t) • (∫ u : ℝ, κ (t-u) • EH (z.1,u))
  refine ⟨H,μ,hraw,hμloc,hμreg,hsupp,(fun φ => (hrep φ).2),?_⟩
  have hsum := hspace.sub htime
  simp only [sub_zero] at hsum
  have hevent : ∀ᶠ R : ℝ in atTop,
      (∫ z : U, V z.val ∂μ.restrict (Subtype.val ⁻¹' d.compactSet)) =
      (∫ z in B ×ˢ Ioo (d.bottom+δ/8) (R+2),
        inner ℝ (PParabolic.Equation.pFlux p (H z)) (θ R z.2 • G z)) -
      ∫ z in B ×ˢ Ioo (d.bottom+δ/8) (R+2),
        P z * (deriv (θ R) z.2 * V z + θ R z.2 * D z) := by
    filter_upwards [eventually_gt_atTop (d.bottom+δ),eventually_gt_atTop d.top] with R hR hRt
    let Q : Set (PParabolic.Space n × ℝ) := B ×ˢ Ioo (d.bottom+δ/8) (R+2)
    have ha : d.bottom < d.bottom+δ/8 := by linarith
    have hac : d.bottom+δ/8 < R+2 := by linarith
    have ht := hθ R hR
    obtain ⟨J,hrawJ,hHJ,hpair⟩ := compactPotential_prescribed_fixed_source_pairing
      hn p hp d N x0 r s T hr hst hK eps heps κ hκ hcκ hκn hκi hκsupp
      (d.bottom+δ/8) (R+2) ha hac (hKQ R hRt hR) (θ R) ht.1 ht.2.1 ht.2.2.1
      (hθK R hRt hR) H μ hraw hμloc hμreg (fun φ => (hrep φ).2)
    let EJ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if d.bottom < z.2 then J z else 0
    let GJ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => ∫ t : ℝ,
      κ (z.2-t) • (∫ u : ℝ, κ (t-u) • EJ (z.1,u))
    have hQsub : Q ⊆ U := by intro z hz; exact ⟨hz.1,ha.trans hz.2.1⟩
    have hQle : volume.restrict Q ≤ (volume.restrict B).prod volume := by
      rw [show Q = B ×ˢ Ioo (d.bottom+δ/8) (R+2) from rfl,
        Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact Measure.prod_mono le_rfl Measure.restrict_le_self
    have hGJ : G =ᵐ[volume.restrict Q] GJ := by
      have he := PParabolic.Capacity.Internal.Necessity.zeroExtended_double_time_gradient_congr_ae B d.bottom H J hHJ κ
      have he' := he.filter_mono (ae_mono hQle)
      rw [← PParabolic.Capacity.Internal.Necessity.double_time_convolution_literal_shift κ EH, ← PParabolic.Capacity.Internal.Necessity.double_time_convolution_literal_shift κ EJ] at he'
      exact he'
    have hHQ : H =ᵐ[volume.restrict Q] J := hHJ.filter_mono (ae_mono (Measure.restrict_mono hQsub le_rfl))
    have heq : (fun z => inner ℝ (PParabolic.Equation.pFlux p (J z)) (θ R z.2 • GJ z)) =ᵐ[volume.restrict Q]
        fun z => inner ℝ (PParabolic.Equation.pFlux p (H z)) (θ R z.2 • G z) := by
      filter_upwards [hHQ,hGJ] with z hz hg
      rw [← hz, ← hg]
    obtain ⟨C,hC⟩ := ht.1.continuous.norm.bddAbove_range_of_hasCompactSupport ht.2.1.norm
    obtain ⟨C',hC'⟩ := (ht.1.continuous_deriv (by simp)).norm.bddAbove_range_of_hasCompactSupport ht.2.1.deriv.norm
    have hI := compactPotential_symmetric_cutoff_time_integrable hn p hp d N x0 r s T hr hst hK
      eps heps κ hκ hcκ hκn hκi hκsupp (d.bottom+δ/8) (R+2) (θ R) ht.1 C C'
      (fun t => hC (mem_range_self t)) (fun t => hC' (mem_range_self t))
    have htimeInt : Integrable (fun z => -P z * (deriv (θ R) z.2 * V z + θ R z.2 * D z))
        (volume.restrict Q) := by
      have hi := hI.1.add hI.2
      have he : (fun z => -P z * (deriv (θ R) z.2 * V z + θ R z.2 * D z)) =
          (fun z => -(θ R z.2 * (P z * D z) + deriv (θ R) z.2 * (P z * V z))) := by
        funext z; ring
      rw [he]
      exact hi.neg
    have hspaceInt : Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (H z)) (θ R z.2 • G z))
        (volume.restrict Q) := by
      have hi := (hint.mono_measure (Measure.restrict_mono hQsub le_rfl)).bdd_mul
        ((ht.1.continuous.comp continuous_snd).aestronglyMeasurable)
        (Eventually.of_forall fun z => hC (mem_range_self z.2))
      convert hi using 1
      funext z
      change inner ℝ (PParabolic.Equation.pFlux p (H z)) (θ R z.2 • G z) =
        θ R z.2 * inner ℝ (PParabolic.Equation.pFlux p (H z)) (G z)
      rw [inner_smul_right]
    have hpair' : (∫ z : U, V z.val ∂μ.restrict (Subtype.val ⁻¹' d.compactSet)) =
        ∫ z in Q, -P z * (deriv (θ R) z.2 * V z + θ R z.2 * D z) +
          inner ℝ (PParabolic.Equation.pFlux p (H z)) (θ R z.2 • G z) := by
      trans ∫ z in Q, -P z * (deriv (θ R) z.2 * V z + θ R z.2 * D z) +
          inner ℝ (PParabolic.Equation.pFlux p (J z)) (θ R z.2 • GJ z)
      · exact hpair
      · apply integral_congr_ae
        filter_upwards [heq] with z hz
        rw [hz]
    rw [integral_add htimeInt hspaceInt] at hpair'
    simpa only [neg_mul,integral_neg,sub_eq_add_neg,add_comm] using hpair'
  have hfinal := hsum.congr' (hevent.mono fun _ h => h.symm)
  exact tendsto_nhds_unique tendsto_const_nhds hfinal
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak ContinuousLinearMap
open scoped ENNReal Topology Convolution
namespace Wiener.Necessity

private theorem filter_vector_joint_convolution_sub_le {n : ℕ} (p : PParabolic.Exponent)
    {μ : Measure (PParabolic.Space n)} [SFinite μ]
    {f g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (hf : MemLp f p.q (μ.prod volume))
    (hg : MemLp g p.q (μ.prod volume)) {κ : ℝ → ℝ}
    (hc : Continuous κ) (hs : HasCompactSupport κ)
    (hn : ∀ s, 0 ≤ κ s) (hi : ∫ s, κ s = 1) :
    eLpNorm (fun z : PParabolic.Space n × ℝ => (∫ s : ℝ, κ s • f (z.1,z.2-s)) -
      (∫ s : ℝ, κ s • g (z.1,z.2-s))) p.q (μ.prod volume) ≤
      eLpNorm (f-g) p.q (μ.prod volume) := by
  have hx : ∀ᵐ x ∂μ, ∀ t : ℝ,
      (∫ s : ℝ, κ s • (f (x,t-s)-g (x,t-s))) =
        (∫ s : ℝ, κ s • f (x,t-s))-(∫ s : ℝ, κ s • g (x,t-s)) := by
    filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.ae_memLp_time_fibers μ p hf, PParabolic.Equation.Internal.LocalEnergy.Weak.ae_memLp_time_fibers μ p hg] with x hfx hgx
    intro t
    have hIf : Integrable (fun s : ℝ => κ s • f (x,t-s)) volume :=
      hs.convolutionExists_left (lsmul ℝ ℝ) hc (hfx.locallyIntegrable Fact.out) t
    have hIg : Integrable (fun s : ℝ => κ s • g (x,t-s)) volume :=
      hs.convolutionExists_left (lsmul ℝ ℝ) hc (hgx.locallyIntegrable Fact.out) t
    simp_rw [smul_sub]
    exact integral_sub hIf hIg
  have hz := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := (volume : Measure ℝ))).ae hx
  have he : (fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, κ s • (f (z.1,z.2-s)-g (z.1,z.2-s))) =ᵐ[μ.prod volume]
      (fun z => (∫ s : ℝ, κ s • f (z.1,z.2-s))-(∫ s : ℝ, κ s • g (z.1,z.2-s))) := by
    filter_upwards [hz] with z hz
    exact hz z.2
  have hb := (PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution μ p (hf.sub hg) hc hs hn hi).2
  exact (eLpNorm_congr_ae he).symm.trans_le hb
/-- Double time averaging converges in the right-hand filter for a fixed gradient. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.double_time_convolution_strong_right
    {n : ℕ} (p : PParabolic.Exponent) {μ : Measure (PParabolic.Space n)} [SFinite μ]
    (F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hF : MemLp F p.q (μ.prod volume))
    (κ : ℝ → ℝ → ℝ)
    (hc : ∀ h, 0 < h → Continuous (κ h))
    (hs : ∀ h, 0 < h → HasCompactSupport (κ h))
    (hpos : ∀ h, 0 < h → ∀ t, 0 ≤ κ h t)
    (hmass : ∀ h, 0 < h → ∫ t, κ h t = 1)
    (hsupp : ∀ h, 0 < h → ∀ t, κ h t ≠ 0 → |t| ≤ h) :
    Tendsto (fun h : ℝ => eLpNorm (fun z : PParabolic.Space n × ℝ =>
      (∫ s, κ h s • (∫ t, κ h t • F (z.1,z.2-s-t))) - F z)
      p.q (μ.prod volume)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_right_of_positive_sequences
  intro ρ hρ hρlim
  let A : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j z => ∫ s, κ (ρ j) s • F (z.1,z.2-s)
  let D : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j z => ∫ s, κ (ρ j) s • A j (z.1,z.2-s)
  have hA (j : ℕ) : MemLp (A j) p.q (μ.prod volume) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution μ p hF (hc (ρ j) (hρ j)) (hs (ρ j) (hρ j))
      (hpos (ρ j) (hρ j)) (hmass (ρ j) (hρ j))).1
  have hD (j : ℕ) : MemLp (D j) p.q (μ.prod volume) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution μ p (hA j) (hc (ρ j) (hρ j)) (hs (ρ j) (hρ j))
      (hpos (ρ j) (hρ j)) (hmass (ρ j) (hρ j))).1
  have hsingle : Tendsto (fun j => eLpNorm (A j-F) p.q (μ.prod volume)) atTop (𝓝 0) :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.tendsto_eLpNorm_joint_time_convolution_sub μ p hF
      (fun j => hc (ρ j) (hρ j)) (fun j => hs (ρ j) (hρ j))
      (fun j => hpos (ρ j) (hρ j)) (fun j => hmass (ρ j) (hρ j)) hρlim
      (fun j => hsupp (ρ j) (hρ j))
  have hsum : Tendsto (fun j => eLpNorm (A j-F) p.q (μ.prod volume) +
      eLpNorm (A j-F) p.q (μ.prod volume)) atTop (𝓝 0) := by
    simpa only [add_zero] using hsingle.add hsingle
  have hdouble : Tendsto (fun j => eLpNorm (D j-F) p.q (μ.prod volume)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    intro j
    have htri := eLpNorm_add_le (μ := μ.prod volume) (f := D j - A j) (g := A j - F)
      (show 1 ≤ p.q from Fact.out)
    have hident : (D j-F) = (D j-A j)+(A j-F) := by ext z; simp only [Pi.sub_apply,Pi.add_apply]; abel
    have hcont := Wiener.Necessity.filter_vector_joint_convolution_sub_le p (hA j) hF
      (hc (ρ j) (hρ j)) (hs (ρ j) (hρ j)) (hpos (ρ j) (hρ j)) (hmass (ρ j) (hρ j))
    change eLpNorm (D j-A j) p.q (μ.prod volume) ≤ eLpNorm (A j-F) p.q (μ.prod volume) at hcont
    change eLpNorm (D j-F) p.q (μ.prod volume) ≤ _
    change eLpNorm ((D j-A j)+(A j-F)) p.q (μ.prod volume) ≤
      eLpNorm (D j-A j) p.q (μ.prod volume) + eLpNorm (A j-F) p.q (μ.prod volume) at htri
    calc
      _ = eLpNorm ((D j-A j)+(A j-F)) p.q (μ.prod volume) := congrArg (fun f => eLpNorm f p.q (μ.prod volume)) hident
      _ ≤ eLpNorm (D j-A j) p.q (μ.prod volume) + eLpNorm (A j-F) p.q (μ.prod volume) := htri
      _ ≤ eLpNorm (A j-F) p.q (μ.prod volume) + eLpNorm (A j-F) p.q (μ.prod volume) :=
        add_le_add_left hcont (eLpNorm (A j-F) p.q (μ.prod volume))
  exact hdouble
/-- Flux pairing of the double time average converges to the energy. -/
private theorem double_time_convolution_energy_pairing_right
    {n : ℕ} (p : PParabolic.Exponent) {μ : Measure (PParabolic.Space n)} [SFinite μ]
    (F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hF : MemLp F p.q (μ.prod volume))
    (κ : ℝ → ℝ → ℝ)
    (hc : ∀ h, 0 < h → Continuous (κ h))
    (hs : ∀ h, 0 < h → HasCompactSupport (κ h))
    (hpos : ∀ h, 0 < h → ∀ t, 0 ≤ κ h t)
    (hmass : ∀ h, 0 < h → ∫ t, κ h t = 1)
    (hsupp : ∀ h, 0 < h → ∀ t, κ h t ≠ 0 → |t| ≤ h) :
    Tendsto (fun h : ℝ => ∫ z : PParabolic.Space n × ℝ,
      inner ℝ (PParabolic.Equation.pFlux p (F z))
        (∫ s, κ h s • (∫ t, κ h t • F (z.1,z.2-s-t))) ∂(μ.prod volume))
      (𝓝[>] (0:ℝ)) (𝓝 (∫ z : PParabolic.Space n × ℝ, ‖F z‖ ^ p.val ∂(μ.prod volume))) := by
  apply PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_right_of_positive_sequences
  intro ρ hρ hρlim
  let A : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j z => ∫ s, κ (ρ j) s • F (z.1,z.2-s)
  let D : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j z => ∫ s, κ (ρ j) s • A j (z.1,z.2-s)
  have hA (j : ℕ) : MemLp (A j) p.q (μ.prod volume) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution μ p hF (hc (ρ j) (hρ j)) (hs (ρ j) (hρ j))
      (hpos (ρ j) (hρ j)) (hmass (ρ j) (hρ j))).1
  have hD (j : ℕ) : MemLp (D j) p.q (μ.prod volume) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Weak.memLp_joint_time_convolution μ p (hA j) (hc (ρ j) (hρ j)) (hs (ρ j) (hρ j))
      (hpos (ρ j) (hρ j)) (hmass (ρ j) (hρ j))).1
  have hρwithin : Tendsto ρ atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hρlim, Eventually.of_forall hρ⟩
  have hlim := (PParabolic.Capacity.Internal.Necessity.double_time_convolution_strong_right p F hF κ hc hs hpos hmass hsupp).comp hρwithin
  have hflux := PParabolic.Equation.Internal.memLp_pFlux p hF
  have hzero : Tendsto (fun _ : ℕ => eLpNorm
      (fun z => PParabolic.Equation.pFlux p (F z)-PParabolic.Equation.pFlux p (F z)) p.dual.q (μ.prod volume)) atTop (𝓝 0) := by
    have hz : (fun z => PParabolic.Equation.pFlux p (F z)-PParabolic.Equation.pFlux p (F z)) =
        (0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) := by funext z; exact sub_self _
    rw [hz,eLpNorm_zero]
    exact tendsto_const_nhds
  have hpair := PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.tendsto_integral_dual_inner_of_eLpNorm p hflux hF
    (Filter.Eventually.of_forall fun j => ⟨hflux,hD j⟩) hzero hlim
  have hEq : (∫ z, inner ℝ (PParabolic.Equation.pFlux p (F z)) (F z) ∂(μ.prod volume)) =
      ∫ z, ‖F z‖ ^ p.val ∂(μ.prod volume) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      change inner ℝ (PParabolic.Equation.pFlux p (F z)) (F z) = ‖F z‖ ^ p.val
      rw [real_inner_comm,PParabolic.Equation.Internal.inner_self_pFlux]
  change Tendsto (fun j => ∫ z, inner ℝ (PParabolic.Equation.pFlux p (F z)) (D j z) ∂(μ.prod volume)) atTop
    (𝓝 (∫ z, ‖F z‖ ^ p.val ∂(μ.prod volume)))
  rw [← hEq]
  exact hpair
/-- The source gradient's symmetric pairing converges to its continuation energy. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_double_time_energy_pairing_right
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (κ : ℝ → ℝ → ℝ)
    (hc : ∀ h, 0 < h → Continuous (κ h))
    (hs : ∀ h, 0 < h → HasCompactSupport (κ h))
    (hpos : ∀ h, 0 < h → ∀ t, 0 ≤ κ h t)
    (hmass : ∀ h, 0 < h → ∫ t, κ h t = 1)
    (hsupp : ∀ h, 0 < h → ∀ t, κ h t ≠ 0 → |t| ≤ h) :
    let U := PParabolic.Capacity.continuation d
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p U P H ∧
      let EH : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if d.bottom < z.2 then H z else 0
      Tendsto (fun h : ℝ => ∫ z : PParabolic.Space n × ℝ,
        inner ℝ (PParabolic.Equation.pFlux p (EH z))
          (∫ s, κ h s • (∫ t, κ h t • EH (z.1,z.2-s-t)))
          ∂((volume.restrict (PParabolic.euclideanBall d.radius)).prod volume))
        (𝓝[>] (0:ℝ)) (𝓝 (∫ z in U, ‖H z‖ ^ p.val)) := by
  let B := PParabolic.euclideanBall (n := n) d.radius
  let μ : Measure (PParabolic.Space n × ℝ) := (volume.restrict B).prod volume
  obtain ⟨H,hraw,_w,_hw,_hval,_hgrad,_hP,hH⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_zeroExtended_globalLp hn p hp d
  let EH : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if d.bottom < z.2 then H z else 0
  let S : Set (PParabolic.Space n × ℝ) := univ ×ˢ Ioi d.bottom
  have hS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Ioi
  have hmeasure : μ.restrict S = volume.restrict (PParabolic.Capacity.continuation d) := by
    have h1 : μ.restrict S = (volume.restrict B).prod (volume.restrict (Ioi d.bottom)) := by
      dsimp only [μ,S]
      rw [← Measure.prod_restrict (μ := (volume.restrict B))
        (ν := (volume : Measure ℝ)) (s := univ) (t := Ioi d.bottom)]
      simp only [Measure.restrict_univ]
    rw [h1, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hpoint : (fun z => ‖EH z‖ ^ p.val) = S.indicator (fun z => ‖H z‖ ^ p.val) := by
    funext z
    by_cases hz : d.bottom < z.2
    · have hzS : z ∈ S := ⟨trivial,hz⟩
      rw [indicator_of_mem hzS]
      simp only [EH,if_pos hz]
    · have hzS : z ∉ S := fun h => hz h.2
      rw [indicator_of_notMem hzS]
      simp only [EH,if_neg hz,norm_zero,Real.zero_rpow p.pos.ne']
  have hEnergy : (∫ z, ‖EH z‖ ^ p.val ∂μ) = ∫ z in PParabolic.Capacity.continuation d, ‖H z‖ ^ p.val := by
    rw [hpoint,integral_indicator hS]
    change (∫ z, ‖H z‖ ^ p.val ∂μ.restrict S) = _
    rw [hmeasure]
  refine ⟨H,hraw,?_⟩
  change Tendsto (fun h : ℝ => ∫ z, inner ℝ (PParabolic.Equation.pFlux p (EH z))
    (∫ s, κ h s • (∫ t, κ h t • EH (z.1,z.2-s-t))) ∂μ)
    (𝓝[>] (0:ℝ)) (𝓝 (∫ z in PParabolic.Capacity.continuation d, ‖H z‖ ^ p.val))
  rw [← hEnergy]
  exact Wiener.Necessity.double_time_convolution_energy_pairing_right p EH hH κ hc hs hpos hmass hsupp
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Comparison Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity
/-- The symmetrically time-smoothed pairing against the source measure is bounded by the
gradient energy plus an error tending to zero with the smoothing width. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_symmetric_source_energy_error
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (N : ℕ) (x0 : Fin N → PParabolic.Space n)
    (r s T : Fin N → ℝ) (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (κ : ℝ → ℝ → ℝ)
    (hk : ∀ h, 0 < h → ContDiff ℝ (⊤ : ℕ∞) (κ h))
    (hkc : ∀ h, 0 < h → HasCompactSupport (κ h))
    (hkn : ∀ h, 0 < h → ∀ t, 0 ≤ κ h t)
    (hkm : ∀ h, 0 < h → ∫ t, κ h t = 1)
    (hke : ∀ h, 0 < h → ∀ t, κ h (-t) = κ h t)
    (hks : ∀ h, 0 < h → tsupport (κ h) ⊆ Ioo (-h) h) :
    let U := PParabolic.Capacity.continuation d
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
    let V : ℝ → PParabolic.Space n × ℝ → ℝ := fun h z => ∫ t : ℝ,
      (∫ u : ℝ, E (z.1,u) * κ h (t-u)) * κ h (z.2-t)
    ∃ (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (μ : Measure U),
      PParabolic.IsWeakSupersolutionWith p U P H ∧ IsLocallyFiniteMeasure μ ∧ μ.Regular ∧
      μ.support ⊆ {z : U | z.val ∈ d.compactSet} ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val z) = ∫ z : U, φ.val z.val ∂μ) ∧
      ∃ err : ℝ → ℝ, Tendsto err (𝓝[>] (0:ℝ)) (𝓝 0) ∧
        (∀ᶠ h in 𝓝[>] (0:ℝ),
          (∫ z : U, V h z.val ∂μ.restrict (Subtype.val ⁻¹' d.compactSet)) ≤
            (∫ z in U, ‖H z‖ ^ p.val) + err h) := by
  classical
  dsimp only
  let U := PParabolic.Capacity.continuation d
  let B := PParabolic.euclideanBall (n := n) d.radius
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  let E : PParabolic.Space n × ℝ → ℝ := fun z => if d.bottom < z.2 then P z else 0
  let V : ℝ → PParabolic.Space n × ℝ → ℝ := fun h z => ∫ t : ℝ,
    (∫ u : ℝ, E (z.1,u) * κ h (t-u)) * κ h (z.2-t)
  have hsupp : ∀ h, 0 < h → ∀ t, κ h t ≠ 0 → |t| ≤ h := by
    intro h hh t ht
    have hts := hks h hh (subset_tsupport (κ h) (Function.mem_support.mpr ht))
    exact (abs_lt.mpr ⟨hts.1,hts.2⟩).le
  obtain ⟨H,hraw,henergy⟩ := PParabolic.Capacity.Internal.Necessity.compactPotential_double_time_energy_pairing_right hn p hp d κ
    (fun h hh => (hk h hh).continuous) hkc hkn hkm hsupp
  obtain ⟨μ,hμloc,hμreg,hsupport,_hfinite,hrep⟩ :=
    Wiener.Necessity.prescribedCutoff_riesz_original_gradient hn p hp d H hraw
  let EH : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if d.bottom < z.2 then H z else 0
  let G : ℝ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun h z => ∫ s : ℝ,
    κ h s • (∫ t : ℝ, κ h t • EH (z.1,z.2-s-t))
  let F : ℝ → ℝ := fun h => ∫ z : PParabolic.Space n × ℝ,
    inner ℝ (PParabolic.Equation.pFlux p (EH z)) (G h z) ∂((volume.restrict B).prod volume)
  let A : ℝ := ∫ z in U, ‖H z‖ ^ p.val
  have hF : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 A) := henergy
  have hsource (h : ℝ) (hh : 0 < h) :
      (∫ z : U, V h z.val ∂μ.restrict (Subtype.val ⁻¹' d.compactSet)) = F h := by
    obtain ⟨J,ν,hrawJ,hνloc,hνreg,_hνsupp,hνrep,hpair⟩ :=
      Wiener.Necessity.compactPotential_symmetric_source_global_pairing hn p hp d N x0 r s T hr hst hK
        h hh (κ h) (hk h hh) (hkc h hh) (hkn h hh) (hkm h hh) (hke h hh) (hks h hh)
    have hUopen : IsOpen U := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
    obtain ⟨hiJ,_νJ,_locJ,_regJ,_repJ⟩ := (PParabolic.IsWeakSupersolutionWith.Internal.exists_measure_original_gradient (hu := hrawJ) hUopen)
    obtain ⟨σ,_hσ,huniq⟩ := PParabolic.existsUnique_rieszMeasure p U hUopen P (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hraw))
    have hμeq : μ = σ := huniq μ ⟨hμloc,hμreg,H,hraw.1.hasCoherentSpatialGradient,hrep⟩
    have hνeq : ν = σ := huniq ν ⟨hνloc,hνreg,J,hrawJ.1.hasCoherentSpatialGradient,
      fun φ => ⟨hiJ φ,hνrep φ⟩⟩
    have hνμ : ν = μ := hνeq.trans hμeq.symm
    obtain ⟨_,_,_,_,hgraduniq⟩ := PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hUopen P
      hraw.1.localBochnerSobolev
    have hHJ : H =ᵐ[volume.restrict U] J :=
      (hgraduniq H hraw.1.coherent.1 hraw.1.coherent.2).1.symm.trans
        (hgraduniq J hrawJ.1.coherent.1 hrawJ.1.coherent.2).1
    let EJ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if d.bottom < z.2 then J z else 0
    let GJ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => ∫ s : ℝ,
      κ h s • (∫ t : ℝ, κ h t • EJ (z.1,z.2-s-t))
    let S : Set (PParabolic.Space n × ℝ) := univ ×ˢ Ioi d.bottom
    let M : Measure (PParabolic.Space n × ℝ) := (volume.restrict B).prod volume
    have hSm : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Ioi
    have hmeasure : M.restrict S = volume.restrict U := by
      have h1 : M.restrict S = (volume.restrict B).prod (volume.restrict (Ioi d.bottom)) := by
        dsimp only [M,S]
        rw [← Measure.prod_restrict (μ := (volume.restrict B))
          (ν := (volume : Measure ℝ)) (s := univ) (t := Ioi d.bottom)]
        simp only [Measure.restrict_univ]
      rw [h1, Measure.prod_restrict, ← Measure.volume_eq_prod]
      rfl
    have hUle : volume.restrict U ≤ M := by rw [← hmeasure]; exact Measure.restrict_le_self
    have hconv : G h =ᵐ[volume.restrict U] GJ := by
      have he := PParabolic.Capacity.Internal.Necessity.zeroExtended_double_time_gradient_congr_ae B d.bottom H J hHJ (κ h)
      exact he.filter_mono (ae_mono hUle)
    have hfluxEq : (∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (J z)) (GJ z)) =
        ∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (H z)) (G h z) := by
      apply integral_congr_ae
      filter_upwards [hHJ,hconv] with z hz hg
      rw [← hz, ← hg]
    have hpoint : (fun z => inner ℝ (PParabolic.Equation.pFlux p (EH z)) (G h z)) =
        S.indicator (fun z => inner ℝ (PParabolic.Equation.pFlux p (H z)) (G h z)) := by
      funext z
      by_cases hz : d.bottom < z.2
      · rw [indicator_of_mem (show z ∈ S from ⟨trivial,hz⟩)]
        simp only [EH,if_pos hz]
      · rw [indicator_of_notMem (show z ∉ S from fun hS => hz hS.2)]
        simp [EH,hz,PParabolic.Equation.Internal.pFlux_zero]
    have hproduct : F h = ∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (H z)) (G h z) := by
      dsimp only [F]
      rw [hpoint,integral_indicator hSm]
      change (∫ z, inner ℝ (PParabolic.Equation.pFlux p (H z)) (G h z) ∂M.restrict S) = _
      rw [hmeasure]
    change (∫ z : U, V h z.val ∂ν.restrict (Subtype.val ⁻¹' d.compactSet)) =
      ∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (J z))
        ((fun z : PParabolic.Space n × ℝ => ∫ t : ℝ, κ h (z.2-t) •
          (∫ u : ℝ, κ h (t-u) • EJ (z.1,u))) z) at hpair
    rw [hνμ, PParabolic.Capacity.Internal.Necessity.double_time_convolution_literal_shift (κ h) EJ] at hpair
    exact hpair.trans (hfluxEq.trans hproduct.symm)
  refine ⟨H,μ,hraw,hμloc,hμreg,hsupport,(fun φ => (hrep φ).2), (fun h => F h-A), ?_, ?_⟩
  · simpa only [sub_self] using hF.sub
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => A) (𝓝[>] (0:ℝ)) (𝓝 A))
  · filter_upwards [self_mem_nhdsWithin] with h hh
    rw [hsource h hh]
    dsimp only [A]
    linarith
end Wiener.Necessity
