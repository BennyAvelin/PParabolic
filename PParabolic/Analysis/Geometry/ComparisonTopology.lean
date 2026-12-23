/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Geometry.ComparisonGeometry

/-! Order and locality results for lower regularizations on open spacetime sets. -/

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Comparison
@[expose] def _root_.PParabolic.Analysis.Internal.Comparison.spaceTimeEuclideanHomeomorph (n : ℕ) :
    (PParabolic.Space n × ℝ) ≃ₜ WithLp 2 (PParabolic.HilbertVec n × ℝ) :=
  ((PParabolic.HilbertVec.continuousLinearEquivVec n).symm.toHomeomorph.prodCongr
    (Homeomorph.refl ℝ)).trans (WithLp.homeomorphProd 2 (PParabolic.HilbertVec n) ℝ).symm

theorem _root_.PParabolic.Analysis.Internal.Comparison.spaceTimeBall_eq_preimage {n : ℕ} (z : PParabolic.Space n × ℝ) (r : ℝ) :
    PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r = (PParabolic.Analysis.Internal.Comparison.spaceTimeEuclideanHomeomorph n) ⁻¹'
      Metric.ball (PParabolic.Analysis.Internal.Comparison.spaceTimeEuclideanHomeomorph n z) r := by
  ext y
  change _ < r ↔ dist _ _ < r
  rw [WithLp.prod_dist_eq_of_L2]
  change _ < r ↔ Real.sqrt (dist (PParabolic.HilbertVec.ofVec y.1) (PParabolic.HilbertVec.ofVec z.1) ^ 2 + dist y.2 z.2 ^ 2) < r
  rw [dist_eq_norm, Real.dist_eq, sq_abs, PParabolic.Analysis.spatialLength_eq_norm]
  rfl

private theorem spaceTimeBall_basis {n : ℕ} (z : PParabolic.Space n × ℝ) :
    (𝓝 z).HasBasis (fun r : ℝ => 0 < r) (PParabolic.Analysis.Internal.Comparison.spaceTimeBall z) := by
  rw [(PParabolic.Analysis.Internal.Comparison.spaceTimeEuclideanHomeomorph n).nhds_eq_comap]
  simpa only [← PParabolic.Analysis.Internal.Comparison.spaceTimeBall_eq_preimage] using
    ((Metric.nhds_basis_ball (x := PParabolic.Analysis.Internal.Comparison.spaceTimeEuclideanHomeomorph n z)).comap (PParabolic.Analysis.Internal.Comparison.spaceTimeEuclideanHomeomorph n))

theorem _root_.PParabolic.Analysis.Internal.Comparison.mem_spaceTimeBall_self {n : ℕ} (z : PParabolic.Space n × ℝ) {r : ℝ} (hr : 0 < r) :
    z ∈ PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r := by
  rw [PParabolic.Analysis.Internal.Comparison.spaceTimeBall_eq_preimage]
  exact Metric.mem_ball_self hr

theorem _root_.PParabolic.Analysis.Internal.Comparison.isOpen_spaceTimeBall {n : ℕ} (z : PParabolic.Space n × ℝ) (r : ℝ) :
    IsOpen (PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r) := by
  rw [PParabolic.Analysis.Internal.Comparison.spaceTimeBall_eq_preimage]
  exact Metric.isOpen_ball.preimage (PParabolic.Analysis.Internal.Comparison.spaceTimeEuclideanHomeomorph n).continuous

theorem _root_.PParabolic.Analysis.Internal.Comparison.spaceTimeBall_small {n : ℕ} (z : PParabolic.Space n × ℝ) {V : Set (PParabolic.Space n × ℝ)}
    (hV : V ∈ 𝓝 z) : ∃ r : ℝ, 0 < r ∧ PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r ⊆ V :=
  (Wiener.Comparison.spaceTimeBall_basis z).mem_iff.mp hV

/-- The infimum over a spacetime ball is antitone in its radius. -/
theorem ballInfimum_radius_antitone {n : ℕ} (u : PParabolic.Space n × ℝ → EReal)
    (z : PParabolic.Space n × ℝ) (ρ σ : ℝ) (h : ρ ≤ σ) :
    PParabolic.Analysis.Internal.Comparison.ballInfimum u z σ ≤ PParabolic.Analysis.Internal.Comparison.ballInfimum u z ρ := by
  refine le_iInf fun y => ?_
  exact iInf_le_of_le ⟨y.val, lt_of_lt_of_le y.property h⟩ le_rfl

theorem _root_.PParabolic.Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → EReal) :
    LowerSemicontinuousOn (PParabolic.Analysis.Comparison.lowerRegularization U u) U ∧
    (∀ z ∈ U, PParabolic.Analysis.Comparison.lowerRegularization U u z ≤ u z) ∧
    (∀ g : PParabolic.Space n × ℝ → EReal, LowerSemicontinuousOn g U →
      (∀ z ∈ U, g z ≤ u z) → ∀ z ∈ U, g z ≤ PParabolic.Analysis.Comparison.lowerRegularization U u z) := by
  have hminor (z : PParabolic.Space n × ℝ) : PParabolic.Analysis.Comparison.lowerRegularization U u z ≤ u z := by
    refine iSup_le fun r => ?_
    exact iInf_le_of_le ⟨z, PParabolic.Analysis.Internal.Comparison.mem_spaceTimeBall_self z r.property.1⟩ le_rfl
  refine ⟨?_, fun z _ => hminor z, ?_⟩
  · intro z hz a ha
    obtain ⟨r, har⟩ := lt_iSup_iff.mp ha
    have hball : PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r.val ∈ 𝓝 z :=
      (PParabolic.Analysis.Internal.Comparison.isOpen_spaceTimeBall z r.val).mem_nhds (PParabolic.Analysis.Internal.Comparison.mem_spaceTimeBall_self z r.property.1)
    apply Filter.mem_of_superset (mem_nhdsWithin_of_mem_nhds hball)
    intro y hy
    obtain ⟨s, hs, hsub⟩ := PParabolic.Analysis.Internal.Comparison.spaceTimeBall_small y
      ((PParabolic.Analysis.Internal.Comparison.isOpen_spaceTimeBall z r.val).mem_nhds hy)
    have hsu : PParabolic.Analysis.Internal.Comparison.spaceTimeBall y s ⊆ U := hsub.trans r.property.2
    apply lt_of_lt_of_le har
    refine le_trans ?_ (le_iSup (fun q : {r : ℝ // 0 < r ∧ PParabolic.Analysis.Internal.Comparison.spaceTimeBall y r ⊆ U} => PParabolic.Analysis.Internal.Comparison.ballInfimum u y q) ⟨s, hs, hsu⟩)
    refine le_iInf fun w => ?_
    exact iInf_le_of_le ⟨w.val, hsub w.property⟩ le_rfl
  · intro g hg hgu z hz
    apply le_of_forall_lt_imp_le_of_dense
    intro a ha
    have hev : ∀ᶠ y in 𝓝 z, a < g y := by
      simpa only [hU.nhdsWithin_eq hz] using hg z hz a ha
    obtain ⟨r, hr, hsub⟩ := PParabolic.Analysis.Internal.Comparison.spaceTimeBall_small z
      (Filter.inter_mem hev (hU.mem_nhds hz))
    have hru : PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r ⊆ U := fun y hy => (hsub hy).2
    refine le_trans ?_ (le_iSup (fun q : {r : ℝ // 0 < r ∧ PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r ⊆ U} => PParabolic.Analysis.Internal.Comparison.ballInfimum u z q) ⟨r, hr, hru⟩)
    refine le_iInf fun y => ?_
    exact (hsub y.property).1.le.trans (hgu y.val (hru y.property))
end Wiener.Comparison


namespace PParabolic.Internal.TierC

/-- (arXiv:2610.26466v1, `lem:capacity-time-slice`): Pointwise domination of every
genuine majorant implies domination of the literal lower regularization of
their pointwise infimum. -/
theorem _root_.PParabolic.Analysis.Comparison.le_lowerRegularization_iInf_of_le {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (M : Set (PParabolic.Space n × ℝ → EReal))
    (u : PParabolic.Space n × ℝ → EReal)
    (hu : LowerSemicontinuousOn u U)
    (hmin : ∀ w ∈ M, ∀ z ∈ U, u z ≤ w z) :
    ∀ z ∈ U, u z ≤
      PParabolic.Analysis.Comparison.lowerRegularization U
        (fun y => ⨅ w ∈ M, w y) z := by
  have henv := PParabolic.Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope
    U hU (fun y => ⨅ w ∈ M, w y)
  have hle : ∀ z ∈ U, u z ≤ (fun y => ⨅ w ∈ M, w y) z := by
    intro z hz
    change u z ≤ ⨅ w ∈ M, w z
    refine le_iInf fun w => le_iInf fun hw => hmin w hw z hz
  exact henv.2.2 u hu hle


/-- Pointwise order is preserved by lower regularization over an open set. -/
theorem _root_.PParabolic.Analysis.Comparison.lowerRegularization_mono {n : ℕ}
    (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (f g : Space n × ℝ → EReal) (hfg : ∀ z ∈ U, f z ≤ g z) :
    ∀ z ∈ U,
      Analysis.Comparison.lowerRegularization U f z ≤
        Analysis.Comparison.lowerRegularization U g z := by
  have hf := Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope U hU f
  have hg := Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope U hU g
  intro z hz
  exact hg.2.2 (Analysis.Comparison.lowerRegularization U f) hf.1
    (fun y hy => (hf.2.1 y hy).trans (hfg y hy)) z hz

/-- A continuous minorant on the open set `V` remains below the lower
regularization over the larger carrier `Q` at every point of `V`. -/
theorem _root_.PParabolic.Analysis.Comparison.le_lowerRegularization_of_continuousOn {n : ℕ}
    (Q V : Set (Space n × ℝ)) (hVopen : IsOpen V) (hVQ : V ⊆ Q)
    (u : Space n × ℝ → EReal) (w : Space n × ℝ → ℝ)
    (hwcont : ContinuousOn w V)
    (hbelow : ∀ z ∈ V, (w z : EReal) ≤ u z) :
    ∀ z ∈ V, (w z : EReal) ≤ Analysis.Comparison.lowerRegularization Q u z := by
  have hwcontE : ContinuousOn (fun z => (w z : EReal)) V :=
    continuous_coe_real_ereal.comp_continuousOn hwcont
  intro z hz
  apply le_of_forall_lt_imp_le_of_dense
  intro a ha
  have hevWithin : ∀ᶠ y in 𝓝[V] z, a < (w y : EReal) :=
    (hwcontE z hz).eventually (Ioi_mem_nhds ha)
  have hev : ∀ᶠ y in 𝓝 z, a < (w y : EReal) := by
    simpa only [hVopen.nhdsWithin_eq hz] using hevWithin
  have hnear : {y | a < (w y : EReal)} ∩ V ∈ 𝓝 z :=
    Filter.inter_mem hev (hVopen.mem_nhds hz)
  obtain ⟨r, hr, hball⟩ := Analysis.Internal.Comparison.spaceTimeBall_small z hnear
  have hballV : Analysis.Internal.Comparison.spaceTimeBall z r ⊆ V :=
    fun y hy => (hball hy).2
  have hballQ : Analysis.Internal.Comparison.spaceTimeBall z r ⊆ Q := hballV.trans hVQ
  have hinf : a ≤ Analysis.Internal.Comparison.ballInfimum u z r := by
    change a ≤ ⨅ y : Analysis.Internal.Comparison.spaceTimeBall z r, u y
    apply le_iInf
    intro y
    have hy := hball y.property
    exact (le_of_lt hy.1).trans (hbelow y.val hy.2)
  change a ≤ Analysis.Comparison.lowerRegularization Q u z
  exact le_iSup_of_le ⟨r, hr, hballQ⟩ hinf


/-- Pointwise function order gives order of lower regularizations. -/
theorem _root_.PParabolic.Analysis.Comparison.lowerRegularization_mono_on {n : ℕ}
    (U : Set (Space n × ℝ)) (f g : Space n × ℝ → EReal)
    (hfg : ∀ z ∈ U, f z ≤ g z) (z : Space n × ℝ) :
    Analysis.Comparison.lowerRegularization U f z ≤
      Analysis.Comparison.lowerRegularization U g z := by
  unfold Analysis.Comparison.lowerRegularization
  apply iSup_le
  intro ρ
  apply le_iSup_of_le ρ
  unfold Analysis.Internal.Comparison.ballInfimum
  apply le_iInf
  intro y
  exact (iInf_le (fun y : Analysis.Internal.Comparison.spaceTimeBall z ρ.val => f y.val) y).trans
    (hfg y.val (ρ.property.2 y.property))


/-- Enlarging the carrier can only increase the lower regularization. -/
theorem _root_.PParabolic.Analysis.Comparison.lowerRegularization_mono_domain {n : ℕ}
    (V U : Set (Space n × ℝ)) (f : Space n × ℝ → EReal)
    (hVU : V ⊆ U) (z : Space n × ℝ) :
    Analysis.Comparison.lowerRegularization V f z ≤
      Analysis.Comparison.lowerRegularization U f z := by
  unfold Analysis.Comparison.lowerRegularization
  apply iSup_le
  intro ρ
  apply le_iSup_of_le ⟨ρ.val, ρ.property.1, ρ.property.2.trans hVU⟩
  rfl

end PParabolic.Internal.TierC

namespace PParabolic.Internal.TierD

private theorem _root_.PParabolic.Analysis.Internal.Comparison.spaceTimeBall_mono {n : ℕ} (z : Space n × ℝ)
    {r s : ℝ} (hrs : r ≤ s) :
    Analysis.Internal.Comparison.spaceTimeBall z r ⊆
      Analysis.Internal.Comparison.spaceTimeBall z s := by
  intro y hy
  change Real.sqrt (spatialLength (y.1 - z.1) ^ 2 + (y.2 - z.2) ^ 2) < r at hy
  change Real.sqrt (spatialLength (y.1 - z.1) ^ 2 + (y.2 - z.2) ^ 2) < s
  exact lt_of_lt_of_le hy hrs


/-- If an open neighborhood `G` of `z` lies in `U`, then the lower regularization
over `U` at `z` is unchanged when its radii are restricted to balls contained
in `G` (equivalently, it equals the regularization over `G`). -/
theorem _root_.PParabolic.Analysis.Internal.Comparison.lowerRegularization_eq_of_open_subset {n : ℕ}
    {G U : Set (Space n × ℝ)} (hG : IsOpen G) (hGU : G ⊆ U)
    (u : Space n × ℝ → EReal) {z : Space n × ℝ} (hz : z ∈ G) :
    Analysis.Comparison.lowerRegularization U u z =
      Analysis.Comparison.lowerRegularization G u z := by
  unfold Analysis.Comparison.lowerRegularization
  apply le_antisymm
  · refine iSup_le fun r => ?_
    obtain ⟨s, hs, hsmall⟩ :=
      Analysis.Internal.Comparison.spaceTimeBall_small z (hG.mem_nhds hz)
    let q : {r : ℝ // 0 < r ∧
        Analysis.Internal.Comparison.spaceTimeBall z r ⊆ G} :=
      ⟨min s r, lt_min hs r.property.1,
        (PParabolic.Analysis.Internal.Comparison.spaceTimeBall_mono z (min_le_left s r)).trans hsmall⟩
    calc
      Analysis.Internal.Comparison.ballInfimum u z r.val ≤
          Analysis.Internal.Comparison.ballInfimum u z q.val :=
        Wiener.Comparison.ballInfimum_radius_antitone u z q.val r.val
          (min_le_right s r)
      _ ≤ ⨆ q : {r : ℝ // 0 < r ∧
          Analysis.Internal.Comparison.spaceTimeBall z r ⊆ G},
          Analysis.Internal.Comparison.ballInfimum u z q :=
        le_iSup (fun q : {r : ℝ // 0 < r ∧
          Analysis.Internal.Comparison.spaceTimeBall z r ⊆ G} =>
            Analysis.Internal.Comparison.ballInfimum u z q) q
  · refine iSup_le fun r => ?_
    exact le_iSup_of_le
      ⟨r.val, r.property.1, r.property.2.trans hGU⟩ le_rfl


end PParabolic.Internal.TierD
