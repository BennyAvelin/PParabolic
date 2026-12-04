/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Supersolutions.Classes
public import PParabolic.Supersolutions.Comparison.BoundaryMetricMinorants
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Order.LiminfLimsup
import PParabolic.Perron.Perron.InfConvolution
import PParabolic.Obstacle.Resolutivity.Perron.BoundedMonotoneSolutionLimit
import PParabolic.Perron.Perron.LocalBoxPoissonModification
import PParabolic.Supersolutions.Resolutivity.Perron.CanonicalRepresentativeSuprema
import PParabolic.Obstacle.Resolutivity.Perron.ContinuousDirichletInterface
import PParabolic.Perron.Perron.ReplacementLimit
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Perron
end Wiener.Resolutivity.Perron

public section
noncomputable section

open Set Filter Wiener Wiener.Comparison Wiener.LocalEnergy.Weak
open scoped Topology

namespace Wiener.Resolutivity.Perron

/-- The source replacement on its open spatial box through the interior top. -/
@[expose] def _root_.PParabolic.Perron.Internal.Resolutivity.Perron.replacementPatch {n : ℕ} (a d : PParabolic.Space n) (s b : ℝ)
    (h u : PParabolic.Space n × ℝ → ℝ) (z : PParabolic.Space n × ℝ) : ℝ :=
  @ite ℝ (z ∈ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b)
    (Classical.propDecidable _) (h z) (u z)

private theorem dp11Replacement_eq_replacementPatch {n : ℕ}
    (a d : PParabolic.Space n) (s b : ℝ) (h u : PParabolic.Space n × ℝ → ℝ)
    (z : PParabolic.Space n × ℝ) :
    PParabolic.Perron.Internal.Resolutivity.Perron.dp11Replacement a d s b h u z = PParabolic.Perron.Internal.Resolutivity.Perron.replacementPatch a d s b h u z := by
  classical
  by_cases hz : z ∈ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b
  · simp [PParabolic.Perron.Internal.Resolutivity.Perron.dp11Replacement, PParabolic.Perron.Internal.Resolutivity.Perron.replacementPatch, hz]
  · simp [PParabolic.Perron.Internal.Resolutivity.Perron.dp11Replacement, PParabolic.Perron.Internal.Resolutivity.Perron.replacementPatch, hz]

private theorem replacement_patch_boundary_unchanged {n : ℕ}
    (U K : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (hK : IsClosed K)
    (hKU : K ⊆ U) (v w : PParabolic.Space n × ℝ → EReal)
    (heq : ∀ z ∈ U, z ∉ K → v z = w z) :
    ∀ ζ ∈ frontier U,
      v =ᶠ[𝓝[U] ζ] w ∧
      Filter.liminf v (𝓝[U] ζ) = Filter.liminf w (𝓝[U] ζ) ∧
      Filter.limsup v (𝓝[U] ζ) = Filter.limsup w (𝓝[U] ζ) := by
  intro ζ hζ
  have hnotU : (ζ : PParabolic.Space n × ℝ) ∉ U := by
    rw [hU.frontier_eq] at hζ
    exact hζ.2
  have hnotK : (ζ : PParabolic.Space n × ℝ) ∉ K := fun hz => hnotU (hKU hz)
  have hnear : ∀ᶠ z in 𝓝 (ζ : PParabolic.Space n × ℝ), z ∉ K :=
    hK.isOpen_compl.mem_nhds hnotK
  have hevent : v =ᶠ[𝓝[U] (ζ : PParabolic.Space n × ℝ)] w := by
    filter_upwards [self_mem_nhdsWithin,
      hnear.filter_mono nhdsWithin_le_nhds] with z hzU hzK
    exact heq z hzU hzK
  exact ⟨hevent, Filter.liminf_congr hevent, Filter.limsup_congr hevent⟩

private theorem replacement_patch_active_subset {n : ℕ} (a d : PParabolic.Space n)
    {s b c : ℝ} (hbc : b < c) :
    PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b ⊆ PParabolic.Analysis.Comparison.comparisonBox a d s c := by
  intro z hz
  exact ⟨hz.1, hz.2.1, hz.2.2.trans_lt hbc⟩

private theorem replacement_patch_active_closed {n : ℕ} (a d : PParabolic.Space n)
    (s b : ℝ) :
    PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b ⊆ closure (PParabolic.Analysis.Comparison.spatialBox a d) ×ˢ Icc s b := by
  intro z hz
  exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2⟩

private theorem replacement_patch_closed_subset {n : ℕ} (a d : PParabolic.Space n)
    {s b c : ℝ} (hsc : s < c) (hbc : b < c) :
    closure (PParabolic.Analysis.Comparison.spatialBox a d) ×ˢ Icc s b ⊆ closure (PParabolic.Analysis.Comparison.comparisonBox a d s c) := by
  rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a d hsc]
  exact prod_mono Subset.rfl (Icc_subset_Icc_right hbc.le)

private theorem replacement_patch_closed_inactive_boundary {n : ℕ}
    (a d : PParabolic.Space n) {s b c : ℝ} (hbc : b < c) (z : PParabolic.Space n × ℝ)
    (hz : z ∈ closure (PParabolic.Analysis.Comparison.spatialBox a d) ×ˢ Icc s b)
    (ha : z ∉ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b) :
    z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c := by
  by_cases hx : z.1 ∈ PParabolic.Analysis.Comparison.spatialBox a d
  · have hts : z.2 = s := le_antisymm
      (le_of_not_gt (fun ht => ha ⟨hx, ht, hz.2.2⟩)) hz.2.1
    exact Or.inl ⟨hz.1, hts⟩
  · exact Or.inr ⟨by rw [(PParabolic.Equation.Internal.Comparison.spatialBox_isOpen a d).frontier_eq]; exact ⟨hz.1, hx⟩,
      hz.2.1, hz.2.2.trans hbc.le⟩

private theorem replacement_patch_boundary_subset_closure {n : ℕ}
    (a d : PParabolic.Space n) {s t : ℝ} (hst : s < t) :
    PParabolic.Analysis.Comparison.comparisonBoundary a d s t ⊆ closure (PParabolic.Analysis.Comparison.comparisonBox a d s t) := by
  rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a d hst]
  intro z hz
  rcases hz with hz | hz
  · exact ⟨hz.1, by simpa only [mem_singleton_iff.mp hz.2, mem_Icc] using
      (show s ≤ s ∧ s ≤ t from ⟨le_rfl, hst.le⟩)⟩
  · exact ⟨frontier_subset_closure hz.1, hz.2⟩

private theorem replacement_patch_supremum_on_closed {n : ℕ}
    (p : PParabolic.Exponent) (a d : PParabolic.Space n) (s b c : ℝ) (had : ∀ i, a i < d i)
    (hsc : s < c) (hbc : b < c)
    (hne : (PParabolic.Analysis.Comparison.comparisonBoundary a d s c).Nonempty)
    (u : PParabolic.Space n × ℝ → ℝ) (hlower : BddBelow (u '' PParabolic.Analysis.Comparison.comparisonBoundary a d s c))
    (hls : LowerSemicontinuousOn u (PParabolic.Analysis.Comparison.comparisonBoundary a d s c))
    (seq : ℕ → PParabolic.Space n × ℝ → ℝ) (h : PParabolic.Space n × ℝ → ℝ)
    (hdata : ∀ k, ContinuousOn (seq k) (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) ∧
      PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s c) (seq k) ∧
      ∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c,
        seq k ζ = PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k ζ)
    (hmono : ∀ z ∈ closure (PParabolic.Analysis.Comparison.comparisonBox a d s c),
      Monotone (fun k => seq k z))
    (hsup : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c,
      (h z : EReal) = ⨆ k : ℕ, (seq k z : EReal)) :
    ∀ z ∈ closure (PParabolic.Analysis.Comparison.spatialBox a d) ×ˢ Icc s b,
      (PParabolic.Perron.Internal.Resolutivity.Perron.replacementPatch a d s b h u z : EReal) =
        ⨆ k : ℕ, (seq k z : EReal) := by
  intro z hz
  by_cases ha : z ∈ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b
  · simpa only [PParabolic.Perron.Internal.Resolutivity.Perron.replacementPatch, if_pos ha] using
      hsup z (replacement_patch_active_subset a d hbc ha)
  · have hbdy := replacement_patch_closed_inactive_boundary a d hbc z hz ha
    have ht : Tendsto (fun k => seq k z) atTop (𝓝 (u z)) := by
      have heq : (fun k => seq k z) =
          (fun k => PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k z) :=
        funext (fun k => (hdata k).2.2 z hbdy)
      rw [heq]
      exact PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_tendsto a d s c had hsc hne u hlower hls z hbdy
    simp only [PParabolic.Perron.Internal.Resolutivity.Perron.replacementPatch, if_neg ha]
    symm
    exact iSup_eq_of_tendsto
      (fun j k hjk => EReal.coe_le_coe_iff.mpr
        (hmono z (replacement_patch_closed_subset a d hsc hbc hz) hjk))
      (EReal.tendsto_coe.mpr ht)

private theorem replacement_patch_lowerSemicontinuous {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (a d : PParabolic.Space n) (s b c : ℝ)
    (had : ∀ i, a i < d i) (hsc : s < c) (hbc : b < c)
    (hne : (PParabolic.Analysis.Comparison.comparisonBoundary a d s c).Nonempty)
    (_hCU : closure (PParabolic.Analysis.Comparison.comparisonBox a d s c) ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)))
    (hlower : BddBelow (u '' PParabolic.Analysis.Comparison.comparisonBoundary a d s c))
    (hls : LowerSemicontinuousOn u (PParabolic.Analysis.Comparison.comparisonBoundary a d s c))
    (seq : ℕ → PParabolic.Space n × ℝ → ℝ) (h : PParabolic.Space n × ℝ → ℝ)
    (hdata : ∀ k, ContinuousOn (seq k) (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) ∧
      PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s c) (seq k) ∧
      ∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c,
        seq k ζ = PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k ζ)
    (hmono : ∀ z ∈ closure (PParabolic.Analysis.Comparison.comparisonBox a d s c),
      Monotone (fun k => seq k z))
    (hsup : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c,
      (h z : EReal) = ⨆ k : ℕ, (seq k z : EReal))
    (hle : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c, h z ≤ u z) :
    LowerSemicontinuousOn
      (fun z => (PParabolic.Perron.Internal.Resolutivity.Perron.replacementPatch a d s b h u z : EReal)) U ∧
    ∀ z ∈ U, PParabolic.Perron.Internal.Resolutivity.Perron.replacementPatch a d s b h u z ≤ u z := by
  classical
  let K := closure (PParabolic.Analysis.Comparison.spatialBox a d) ×ˢ Icc s b
  have hK : IsClosed K := isClosed_closure.prod isClosed_Icc
  have hpatchle (z : PParabolic.Space n × ℝ) : PParabolic.Perron.Internal.Resolutivity.Perron.replacementPatch a d s b h u z ≤ u z := by
    by_cases ha : z ∈ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b
    · simpa only [PParabolic.Perron.Internal.Resolutivity.Perron.replacementPatch, if_pos ha] using
        hle z (replacement_patch_active_subset a d hbc ha)
    · simp only [PParabolic.Perron.Internal.Resolutivity.Perron.replacementPatch, if_neg ha, le_rfl]
  refine ⟨?_, fun z _ => hpatchle z⟩
  intro z hz r hr
  change r < (PParabolic.Perron.Internal.Resolutivity.Perron.replacementPatch a d s b h u z : EReal) at hr
  have huw := hu.1 z hz r (hr.trans_le (EReal.coe_le_coe_iff.mpr (hpatchle z)))
  by_cases hzK : z ∈ K
  · have hsp := replacement_patch_supremum_on_closed p a d s b c had hsc hbc
      hne u hlower hls seq h hdata hmono hsup z hzK
    rw [hsp] at hr
    obtain ⟨k, hk⟩ := lt_iSup_iff.mp hr
    have ht : Tendsto (fun y => (seq k y : EReal))
        (𝓝[closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)] z) (𝓝 (seq k z : EReal)) :=
      EReal.tendsto_coe.mpr
        ((hdata k).1 z (replacement_patch_closed_subset a d hsc hbc hzK))
    have hnear : ∀ᶠ y in 𝓝 z,
        y ∈ closure (PParabolic.Analysis.Comparison.comparisonBox a d s c) → r < (seq k y : EReal) :=
      eventually_nhdsWithin_iff.mp (ht.eventually (eventually_gt_nhds hk))
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, huw] with y hy hyu
    by_cases ha : y ∈ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b
    · have hyC := replacement_patch_active_subset a d hbc ha
      have hkh : (seq k y : EReal) ≤ (h y : EReal) := by
        rw [hsup y hyC]
        exact le_iSup (fun j => (seq j y : EReal)) k
      simpa only [PParabolic.Perron.Internal.Resolutivity.Perron.replacementPatch, if_pos ha] using
        (hy (subset_closure hyC)).trans_le hkh
    · simpa only [PParabolic.Perron.Internal.Resolutivity.Perron.replacementPatch, if_neg ha] using hyu
  · have hnear : ∀ᶠ y in 𝓝[U] z, y ∉ K :=
      ((show ∀ᶠ y in 𝓝 z, y ∉ K from hK.isOpen_compl.mem_nhds hzK)
        ).filter_mono nhdsWithin_le_nhds
    filter_upwards [hnear, huw] with y hy hyu
    have ha : y ∉ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b :=
      fun ha => hy (replacement_patch_active_closed a d s b ha)
    simpa only [PParabolic.Perron.Internal.Resolutivity.Perron.replacementPatch, if_neg ha] using hyu

private theorem replacement_patch_extended_boundary_subset {n : ℕ}
    (a d : PParabolic.Space n) {s b c : ℝ} (hbc : b < c) :
    PParabolic.Analysis.Comparison.comparisonBoundary a d s b ⊆ PParabolic.Analysis.Comparison.comparisonBoundary a d s c := by
  intro z hz
  rcases hz with hz | hz
  · exact Or.inl hz
  · exact Or.inr ⟨hz.1, hz.2.1, hz.2.2.trans hbc.le⟩

private theorem replacement_patch_boundary_liminf {n : ℕ}
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (a d : PParabolic.Space n)
    (s b c : ℝ) (had : ∀ i, a i < d i)
    (hsc : s < c) (hsb : s < b) (hbc : b < c)
    (hCU : closure (PParabolic.Analysis.Comparison.comparisonBox a d s c) ⊆ U)
    (hne : (PParabolic.Analysis.Comparison.comparisonBoundary a d s c).Nonempty)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)))
    (hlower : BddBelow (u '' PParabolic.Analysis.Comparison.comparisonBoundary a d s c))
    (seq : ℕ → PParabolic.Space n × ℝ → ℝ) (h : PParabolic.Space n × ℝ → ℝ)
    (hdata : ∀ k, ContinuousOn (seq k) (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) ∧
      PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s c) (seq k) ∧
      ∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c,
        seq k ζ = PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k ζ)
    (hsup : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c,
      (h z : EReal) = ⨆ k : ℕ, (seq k z : EReal)) :
    ∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s b,
      (∀ k, (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k ζ : EReal) ≤
        Filter.liminf (fun z => (h z : EReal)) (𝓝[PParabolic.Analysis.Comparison.comparisonBox a d s b] ζ)) ∧
      (u ζ : EReal) ≤
        Filter.liminf (fun z => (h z : EReal)) (𝓝[PParabolic.Analysis.Comparison.comparisonBox a d s b] ζ) := by
  have hBU : PParabolic.Analysis.Comparison.comparisonBoundary a d s c ⊆ U :=
    (replacement_patch_boundary_subset_closure a d hsc).trans hCU
  have hls : LowerSemicontinuousOn u (PParabolic.Analysis.Comparison.comparisonBoundary a d s c) := by
    intro z hz r hr
    have he := hu.1 z (hBU hz) (r : EReal) (EReal.coe_lt_coe_iff.mpr hr)
    exact (he.filter_mono (nhdsWithin_mono z hBU)).mono
      (fun _ hh => EReal.coe_lt_coe_iff.mp hh)
  have hminorantLimit (ζ : PParabolic.Space n × ℝ)
      (hζ : ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c) :
      Tendsto (fun k => PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k ζ)
        atTop (𝓝 (u ζ)) :=
    PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_tendsto a d s c had hsc hne u hlower hls ζ hζ
  have hQsubOpen : PParabolic.Analysis.Comparison.comparisonBox a d s b ⊆ PParabolic.Analysis.Comparison.comparisonBox a d s c := by
    intro z hz
    exact ⟨hz.1, hz.2.1, hz.2.2.trans hbc⟩
  have hQsubC : PParabolic.Analysis.Comparison.comparisonBox a d s b ⊆ closure (PParabolic.Analysis.Comparison.comparisonBox a d s c) :=
    hQsubOpen.trans subset_closure
  have hbdryC := replacement_patch_extended_boundary_subset a d (s := s) hbc
  have hbdryCclosure := replacement_patch_boundary_subset_closure a d hsc
  have hbdryQclosure := replacement_patch_boundary_subset_closure a d hsb
  intro ζ hζ
  have hζclosure : ζ ∈ closure (PParabolic.Analysis.Comparison.comparisonBox a d s b) :=
    hbdryQclosure hζ
  have hζC : ζ ∈ closure (PParabolic.Analysis.Comparison.comparisonBox a d s c) :=
    hbdryCclosure (hbdryC hζ)
  have hnebot : NeBot (𝓝[PParabolic.Analysis.Comparison.comparisonBox a d s b] ζ) :=
    mem_closure_iff_nhdsWithin_neBot.mp hζclosure
  have hminor (k : ℕ) :
      (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k ζ : EReal) ≤
        Filter.liminf (fun z => (h z : EReal)) (𝓝[PParabolic.Analysis.Comparison.comparisonBox a d s b] ζ) := by
    have htReal : Tendsto (fun z => seq k z)
        (𝓝[PParabolic.Analysis.Comparison.comparisonBox a d s b] ζ)
        (𝓝 (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k ζ)) := by
      have ht := ((hdata k).1 ζ hζC).mono hQsubC
      change Tendsto (fun z => seq k z)
        (𝓝[PParabolic.Analysis.Comparison.comparisonBox a d s b] ζ) (𝓝 (seq k ζ)) at ht
      rw [(hdata k).2.2 ζ (hbdryC hζ)] at ht
      exact ht
    have htE : Tendsto (fun z => (seq k z : EReal))
        (𝓝[PParabolic.Analysis.Comparison.comparisonBox a d s b] ζ)
        (𝓝 (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k ζ : EReal)) :=
      EReal.tendsto_coe.mpr htReal
    have hseqLe : ∀ᶠ z in 𝓝[PParabolic.Analysis.Comparison.comparisonBox a d s b] ζ,
        (seq k z : EReal) ≤ (h z : EReal) := by
      filter_upwards [eventually_mem_nhdsWithin] with z hz
      rw [hsup z (hQsubOpen hz)]
      exact le_iSup (fun j => (seq j z : EReal)) k
    have hlimEq : Filter.liminf (fun z => (seq k z : EReal))
        (𝓝[PParabolic.Analysis.Comparison.comparisonBox a d s b] ζ) =
          (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k ζ : EReal) :=
      @Filter.Tendsto.liminf_eq EReal _ _ _ _ _ _ _ hnebot htE
    calc
      (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k ζ : EReal) =
          Filter.liminf (fun z => (seq k z : EReal))
            (𝓝[PParabolic.Analysis.Comparison.comparisonBox a d s b] ζ) := hlimEq.symm
      _ ≤ Filter.liminf (fun z => (h z : EReal))
            (𝓝[PParabolic.Analysis.Comparison.comparisonBox a d s b] ζ) := Filter.liminf_le_liminf hseqLe
  have hbound : (u ζ : EReal) ≤
      Filter.liminf (fun z => (h z : EReal)) (𝓝[PParabolic.Analysis.Comparison.comparisonBox a d s b] ζ) := by
    have hconv := hminorantLimit ζ (hbdryC hζ)
    apply le_of_forall_lt
    intro r hr
    obtain ⟨r0, hr0, hr0u⟩ := EReal.exists_between_coe_real hr
    have hev := hconv.eventually
      (eventually_gt_nhds (EReal.coe_lt_coe_iff.mp hr0u))
    obtain ⟨k, hk⟩ := Filter.eventually_atTop.1 hev
    have hr0minor : (r0 : EReal) <
        (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k ζ : EReal) :=
      EReal.coe_lt_coe_iff.mpr (hk k le_rfl)
    exact (hr0.trans hr0minor).trans_le (hminor k)
  exact ⟨fun k => hminor k, hbound⟩

/- This abbreviation is the one-box specialization of the continuous Dirichlet interface. -/

private abbrev replacementPatchDD6Export {n : ℕ} (p : PParabolic.Exponent)
    (a d : PParabolic.Space n) (s c : ℝ) : Prop :=
  let lo : Fin 1 → PParabolic.Space n := fun _ => a
  let hi : Fin 1 → PParabolic.Space n := fun _ => d
  let D : Set (PParabolic.Space n) := ⋃ j : Fin 1, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
  let Pdd : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ ({s} : Set ℝ)) ∪ (frontier D ×ˢ Icc s c)
  let Kdd : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc s c
  let Udd : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo s c
  ∀ f : PParabolic.Space n × ℝ → ℝ, ContinuousOn f Pdd →
    (∃ v : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn v Kdd ∧ PParabolic.IsWeakSolution p Udd v ∧
      (∀ z, z ∈ Pdd → v z = f z) ∧
      ∀ w : PParabolic.Space n × ℝ → ℝ, ContinuousOn w Kdd →
        PParabolic.IsWeakSolution p Udd w →
        (∀ z, z ∈ Pdd → w z = f z) →
        ∀ z, z ∈ Kdd → v z = w z) ∧
    ∀ g : PParabolic.Space n × ℝ → ℝ, ContinuousOn g Pdd →
      (∀ z, z ∈ Pdd → f z ≤ g z) →
      ∀ v w : PParabolic.Space n × ℝ → ℝ,
        (ContinuousOn v Kdd ∧ PParabolic.IsWeakSolution p Udd v ∧
          (∀ z, z ∈ Pdd → v z = f z)) →
        (ContinuousOn w Kdd ∧ PParabolic.IsWeakSolution p Udd w ∧
          (∀ z, z ∈ Pdd → w z = g z)) →
        ∀ z, z ∈ Kdd → v z ≤ w z

private abbrev replacementPatchLimitResult {n : ℕ} (p : PParabolic.Exponent)
    (a d : PParabolic.Space n) (s c : ℝ) (had : ∀ i, a i < d i) (hsc : s < c)
    (hne : (PParabolic.Analysis.Comparison.comparisonBoundary a d s c).Nonempty)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hlower : BddBelow (u '' PParabolic.Analysis.Comparison.comparisonBoundary a d s c)) : Prop :=
  ∃ seq : ℕ → PParabolic.Space n × ℝ → ℝ, ∃ h : PParabolic.Space n × ℝ → ℝ,
    (∀ k, ContinuousOn (seq k) (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) ∧
      PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox a d s c) (seq k) ∧
      ∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c,
        seq k ζ = PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k ζ) ∧
    (∀ k v, ContinuousOn v (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) →
      PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox a d s c) v →
      (∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c,
        v ζ = PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne u hlower k ζ) →
      ∀ z ∈ closure (PParabolic.Analysis.Comparison.comparisonBox a d s c), v z = seq k z) ∧
    (∀ z ∈ closure (PParabolic.Analysis.Comparison.comparisonBox a d s c),
      Monotone (fun k => seq k z)) ∧
    (∀ k z, z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c → seq k z ≤ u z) ∧
    (∃ M : ℝ,
      (∀ k z, z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c → |seq k z| ≤ M) ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c, |h z| ≤ M)) ∧
    PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s c) h ∧
    (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c,
      (h z : EReal) = ⨆ k : ℕ, (seq k z : EReal)) ∧
    (∀ E : Set (PParabolic.Space n × ℝ), IsCompact E →
      E ⊆ PParabolic.Analysis.Comparison.comparisonBox a d s c → TendstoUniformlyOn seq h atTop E)

private theorem tendsto_pointwise_of_uniformlyOn {n : ℕ}
    {V : Set (PParabolic.Space n × ℝ)} {seq : ℕ → PParabolic.Space n × ℝ → ℝ}
    {h : PParabolic.Space n × ℝ → ℝ}
    (huniform : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ V →
      TendstoUniformlyOn seq h atTop E) :
    ∀ z, z ∈ V → Tendsto (fun k => seq k z) atTop (𝓝 (h z)) := by
  intro z hz
  have hUni := huniform {z} isCompact_singleton (singleton_subset_iff.mpr hz)
  rw [Metric.tendstoUniformlyOn_iff] at hUni
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [hUni ε hε] with k hk
  have hkz := hk z (by simp)
  calc
    dist (seq k z) (h z) = dist (h z) (seq k z) := dist_comm _ _
    _ < ε := hkz

private abbrev replacementPatchDD6Comparison {n : ℕ} (p : PParabolic.Exponent)
    (a d : PParabolic.Space n) (s c : ℝ) : Prop :=
  ∀ f : PParabolic.Space n × ℝ → ℝ, ContinuousOn f (PParabolic.Analysis.Comparison.comparisonBoundary a d s c) →
    (∃ v : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn v (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) ∧
      PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox a d s c) v ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c, v z = f z) ∧
      ∀ w : PParabolic.Space n × ℝ → ℝ, ContinuousOn w (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) →
        PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox a d s c) w →
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c, w z = f z) →
        ∀ z ∈ closure (PParabolic.Analysis.Comparison.comparisonBox a d s c), v z = w z) ∧
    ∀ g : PParabolic.Space n × ℝ → ℝ, ContinuousOn g (PParabolic.Analysis.Comparison.comparisonBoundary a d s c) →
      (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c, f z ≤ g z) →
      ∀ v w : PParabolic.Space n × ℝ → ℝ,
        (ContinuousOn v (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) ∧
          PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox a d s c) v ∧
          ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c, v z = f z) →
        (ContinuousOn w (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) ∧
          PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox a d s c) w ∧
          ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c, w z = g z) →
        ∀ z ∈ closure (PParabolic.Analysis.Comparison.comparisonBox a d s c), v z ≤ w z

private theorem replacement_patch_dd6_compare {n : ℕ} (p : PParabolic.Exponent)
    (a d : PParabolic.Space n) (s c : ℝ) (hsc : s < c)
    (hDD6 : replacementPatchDD6Export p a d s c) :
    replacementPatchDD6Comparison p a d s c := by
  let lo : Fin 1 → PParabolic.Space n := fun _ => a
  let hi : Fin 1 → PParabolic.Space n := fun _ => d
  let D : Set (PParabolic.Space n) := ⋃ j : Fin 1, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
  let Pdd : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ ({s} : Set ℝ)) ∪ (frontier D ×ˢ Icc s c)
  let Kdd : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc s c
  let Udd : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo s c
  have hD : D = PParabolic.Analysis.Comparison.spatialBox a d := by
    ext x
    constructor
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨j, hj⟩
      simpa only [lo, hi] using hj
    · intro hx
      exact Set.mem_iUnion.mpr ⟨0, by simpa only [lo, hi] using hx⟩
  have hP : Pdd = PParabolic.Analysis.Comparison.comparisonBoundary a d s c := by
    change (closure D ×ˢ ({s} : Set ℝ)) ∪ (frontier D ×ˢ Icc s c) = _
    rw [hD]
    rfl
  have hPExp :
      (closure (⋃ j : Fin 1, PParabolic.Analysis.Comparison.spatialBox a d) ×ˢ ({s} : Set ℝ)) ∪
        (frontier (⋃ j : Fin 1, PParabolic.Analysis.Comparison.spatialBox a d) ×ˢ Icc s c) =
          PParabolic.Analysis.Comparison.comparisonBoundary a d s c := by
    simpa only [Pdd, D, lo, hi] using hP
  have hK : Kdd = closure (PParabolic.Analysis.Comparison.comparisonBox a d s c) := by
    change closure D ×ˢ Icc s c = _
    rw [hD, ← PParabolic.Equation.Internal.Comparison.comparisonBox_closure a d hsc]
  have hKExp :
      closure (⋃ j : Fin 1, PParabolic.Analysis.Comparison.spatialBox a d) ×ˢ Icc s c =
        closure (PParabolic.Analysis.Comparison.comparisonBox a d s c) := by
    simpa only [Kdd, D, lo, hi] using hK
  have hU : Udd = PParabolic.Analysis.Comparison.comparisonBox a d s c := by
    change D ×ˢ Ioo s c = _
    rw [hD]
    ext z
    rcases z with ⟨x, t⟩
    simp [PParabolic.Analysis.Comparison.comparisonBox, PParabolic.Analysis.Comparison.spatialBox, Ioo]
  have hUExp :
      (⋃ j : Fin 1, PParabolic.Analysis.Comparison.spatialBox a d) ×ˢ Ioo s c =
        PParabolic.Analysis.Comparison.comparisonBox a d s c := by
    simpa only [Udd, D, lo, hi] using hU
  intro f hf
  have hfRaw : ContinuousOn f Pdd := by simpa only [hP, hPExp] using hf
  rcases hDD6 f hfRaw with ⟨hExist, hOrder⟩
  constructor
  · rcases hExist with ⟨v, hvC, hvW, hvTrace, hvUnique⟩
    have hvC' : ContinuousOn v (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) := by
      simpa only [hK, hKExp] using hvC
    have hvW' : PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox a d s c) v := by
      simpa only [hU, hUExp] using hvW
    have hvTrace' : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c, v z = f z := by
      simpa only [hP, hPExp] using hvTrace
    refine ⟨v, hvC', hvW', hvTrace', ?_⟩
    intro w hwC hwW hwTrace z hz
    have hwC' : ContinuousOn w Kdd := by simpa only [hK, hKExp] using hwC
    have hwW' : PParabolic.IsWeakSolution p Udd w := by simpa only [hU, hUExp] using hwW
    have hwTrace' : ∀ z ∈ Pdd, w z = f z := by
      simpa only [hP, hPExp] using hwTrace
    have hz' : z ∈ Kdd := by simpa only [hK, hKExp] using hz
    have hvz := hvUnique w hwC' hwW' hwTrace' z hz'
    simpa only [hK] using hvz
  · intro g hg hfg v w hv hw
    have hgRaw : ContinuousOn g Pdd := by simpa only [hP, hPExp] using hg
    have hfgRaw : ∀ z ∈ Pdd, f z ≤ g z := by
      simpa only [hP, hPExp] using hfg
    have hvRaw : ContinuousOn v Kdd ∧ PParabolic.IsWeakSolution p Udd v ∧
        (∀ z ∈ Pdd, v z = f z) := by
      refine ⟨?_, ?_, ?_⟩
      · simpa only [hK, hKExp] using hv.1
      · simpa only [hU, hUExp] using hv.2.1
      · simpa only [hP, hPExp] using hv.2.2
    have hwRaw : ContinuousOn w Kdd ∧ PParabolic.IsWeakSolution p Udd w ∧
        (∀ z ∈ Pdd, w z = g z) := by
      refine ⟨?_, ?_, ?_⟩
      · simpa only [hK, hKExp] using hw.1
      · simpa only [hU, hUExp] using hw.2.1
      · simpa only [hP, hPExp] using hw.2.2
    intro z hz
    have hz' : z ∈ Kdd := by simpa only [hK, hKExp] using hz
    have hvw := hOrder g hgRaw hfgRaw v w hvRaw hwRaw z hz'
    simpa only [hK] using hvw

private theorem replacement_patch_boundary_nonempty {n : ℕ}
    (a d : PParabolic.Space n) (had : ∀ i, a i < d i) (s c : ℝ) (_hsc : s < c) :
    (PParabolic.Analysis.Comparison.comparisonBoundary a d s c).Nonempty := by
  have hmid : (fun i => (a i + d i) / 2) ∈ PParabolic.Analysis.Comparison.spatialBox a d := by
    intro i
    exact ⟨left_lt_add_div_two.mpr (had i), add_div_two_lt_right.mpr (had i)⟩
  exact ⟨((fun i => (a i + d i) / 2), s), Or.inl ⟨subset_closure hmid, rfl⟩⟩

/-- The source replacement operator from the fixed enlargement, its ordered
continuous Dirichlet solutions, and their pointwise supremum. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Perron.replacement_patch_operator
    {n : ℕ} {hn : 1 ≤ n} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (a d : PParabolic.Space n) (had : ∀ i, a i < d i)
    (s b : ℝ) (hsb : s < b)
    (hQ : closure (PParabolic.Analysis.Comparison.comparisonBox a d s b) ⊆ U)
    : ∃ c : ℝ, ∃ _hbc : b < c, ∃ hsc : s < c,
      ∃ _hCU : closure (PParabolic.Analysis.Comparison.comparisonBox a d s c) ⊆ U,
      ∃ hne : (PParabolic.Analysis.Comparison.comparisonBoundary a d s c).Nonempty,
      ∃ P : {u : PParabolic.Space n × ℝ → ℝ //
          PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)) ∧
          (∃ M : ℝ, ∀ z ∈ U, |u z| ≤ M)} → PParabolic.Space n × ℝ → ℝ,
        (∀ w, ∃ hlower : BddBelow (w.val '' PParabolic.Analysis.Comparison.comparisonBoundary a d s c),
          ∃ seq : ℕ → PParabolic.Space n × ℝ → ℝ, ∃ h : PParabolic.Space n × ℝ → ℝ,
            (∀ k, ContinuousOn (seq k) (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) ∧
              PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox a d s c) (seq k) ∧
              ∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c,
                seq k ζ = PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne
                  w.val hlower k ζ) ∧
            (∀ k v, ContinuousOn v (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) →
              PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox a d s c) v →
              (∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c,
                v ζ = PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne
                  w.val hlower k ζ) →
              ∀ z ∈ closure (PParabolic.Analysis.Comparison.comparisonBox a d s c), v z = seq k z) ∧
            PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s c) h ∧
            (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c,
              (h z : EReal) = ⨆ k : ℕ, (seq k z : EReal)) ∧
            (∀ k z, z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c → seq k z ≤ w.val z) ∧
            (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c, h z ≤ w.val z) ∧
            (∀ z, P w z = PParabolic.Perron.Internal.Resolutivity.Perron.replacementPatch a d s b h w.val z) ∧
            (∀ x ∈ PParabolic.Analysis.Comparison.spatialBox a d, h (x, b) ≤ w.val (x, b)) ∧
            (∀ x ∈ PParabolic.Analysis.Comparison.spatialBox a d, (x, b) ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c) ∧
            (∀ k x, x ∈ PParabolic.Analysis.Comparison.spatialBox a d →
              seq k (x, b) ≤ w.val (x, b)) ∧
            (∀ x ∈ PParabolic.Analysis.Comparison.spatialBox a d,
              ContinuousWithinAt h (PParabolic.Analysis.Comparison.comparisonBox a d s c) (x, b)) ∧
            (∀ x ∈ PParabolic.Analysis.Comparison.spatialBox a d, P w (x, b) ≤ w.val (x, b)) ∧
            (∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s b,
              (∀ k, (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne
                  w.val hlower k ζ : EReal) ≤
                Filter.liminf (fun z => (h z : EReal))
                  (𝓝[PParabolic.Analysis.Comparison.comparisonBox a d s b] ζ)) ∧
              (w.val ζ : EReal) ≤ Filter.liminf (fun z => (h z : EReal))
                (𝓝[PParabolic.Analysis.Comparison.comparisonBox a d s b] ζ)) ∧
            LowerSemicontinuousOn (fun z => (P w z : EReal)) U ∧
            PParabolic.IsSuperparabolic p U (fun z => (P w z : EReal)) ∧
            (∀ f : ContinuousMap (frontier U) ℝ,
              (PParabolic.IsSuperparabolic p U (fun z => (w.val z : EReal)) ∧
                (∃ m : ℝ, ∀ z ∈ U, (m : EReal) ≤ (w.val z : EReal)) ∧
                ∀ ζ : frontier U,
                  Filter.liminf (fun z : PParabolic.Space n × ℝ => (w.val z : EReal))
                    (𝓝[U] (ζ : PParabolic.Space n × ℝ)) ≥ (f ζ : EReal)) →
              PParabolic.IsSuperparabolic p U (fun z => (P w z : EReal)) ∧
                (∃ m : ℝ, ∀ z ∈ U, (m : EReal) ≤ (P w z : EReal)) ∧
                ∀ ζ : frontier U,
                  Filter.liminf (fun z : PParabolic.Space n × ℝ => (P w z : EReal))
                    (𝓝[U] (ζ : PParabolic.Space n × ℝ)) ≥ (f ζ : EReal)) ∧
            (∃ M : ℝ, ∀ z ∈ U, |P w z| ≤ M) ∧
            (∀ ζ ∈ frontier U,
              (P w : PParabolic.Space n × ℝ → ℝ) =ᶠ[𝓝[U] ζ] w.val ∧
              Filter.liminf (fun z => (P w z : EReal)) (𝓝[U] ζ) =
                Filter.liminf (fun z => (w.val z : EReal)) (𝓝[U] ζ) ∧
              Filter.limsup (fun z => (P w z : EReal)) (𝓝[U] ζ) =
                Filter.limsup (fun z => (w.val z : EReal)) (𝓝[U] ζ)) ∧
            (∀ f : PParabolic.Space n × ℝ → ℝ,
              (∀ ζ ∈ frontier U,
                (f ζ : EReal) ≤ Filter.liminf (fun z => (w.val z : EReal))
                  (𝓝[U] ζ)) →
              ∀ ζ ∈ frontier U,
                (f ζ : EReal) ≤
                  Filter.liminf (fun z => (P w z : EReal)) (𝓝[U] ζ))) ∧
        (∀ w v, (∀ z ∈ U, w.val z ≤ v.val z) →
          (∀ (hlowerW : BddBelow (w.val '' PParabolic.Analysis.Comparison.comparisonBoundary a d s c))
              (hlowerV : BddBelow (v.val '' PParabolic.Analysis.Comparison.comparisonBoundary a d s c)),
            (∀ k ζ, ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c →
              PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne w.val hlowerW k ζ ≤
                PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne v.val hlowerV k ζ)) ∧
          (∀ z ∈ U, P w z ≤ P v z)) := by
  have hReplacementLimit := PParabolic.Perron.Internal.Resolutivity.Perron.replacement_limit hn p U hU a d s b had hsb hQ
  let c : ℝ := Classical.choose hReplacementLimit
  have hlimitSpec := Classical.choose_spec hReplacementLimit
  rcases hlimitSpec with ⟨hbc, _hcompact, hCU, hForallInputs⟩
  have hsc : s < c := hsb.trans hbc
  have hne := Wiener.Resolutivity.Perron.replacement_patch_boundary_nonempty a d had s c hsc
  let lo : Fin 1 → PParabolic.Space n := fun _ => a
  let hi : Fin 1 → PParabolic.Space n := fun _ => d
  have hbox : ∀ j i, lo j i < hi j i := by
    intro j i
    exact had i
  have hfaces : ∀ i, Function.Injective (fun q : Fin 1 × Bool =>
      if q.2 then hi q.1 i else lo q.1 i) := by
    intro i q r hqr
    rcases q with ⟨qj, qb⟩
    rcases r with ⟨rj, rb⟩
    have hj : qj = rj := Subsingleton.elim _ _
    subst rj
    cases qb <;> cases rb
    · rfl
    · simp only [lo, hi] at hqr
      exact False.elim ((ne_of_lt (had i)) hqr)
    · simp only [lo, hi] at hqr
      exact False.elim ((ne_of_lt (had i)).symm hqr)
    · rfl
  have hDPDD6 : Wiener.Resolutivity.Perron.replacementPatchDD6Export p a d s c := by
    exact PParabolic.Obstacle.Internal.Resolutivity.Perron.dd6_continuous_dirichlet_interface hn p lo hi hbox hfaces s c hsc
  let S : Type := {u : PParabolic.Space n × ℝ → ℝ //
    PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)) ∧
    (∃ M : ℝ, ∀ z ∈ U, |u z| ≤ M)}
  have hBU : PParabolic.Analysis.Comparison.comparisonBoundary a d s c ⊆ U :=
    (Wiener.Resolutivity.Perron.replacement_patch_boundary_subset_closure a d hsc).trans hCU
  let sourceStage (w : S) :
      ∃ hlower : BddBelow (w.val '' PParabolic.Analysis.Comparison.comparisonBoundary a d s c),
        Wiener.Resolutivity.Perron.replacementPatchLimitResult p a d s c had hsc hne w.val hlower := by
    obtain ⟨M, _hMnonneg, _hMU, _hscw, _hnew, hlower, _hminorantLe,
      hseq, hseqData, hseqUnique, hseqStep, hseqLe, hseqBound, hlimData⟩ :=
      hForallInputs w.val w.property.1 w.property.2
    rcases hlimData with ⟨h, hpar, hsup, hlimBound, huniform⟩
    have hseqMono : ∀ z ∈ closure (PParabolic.Analysis.Comparison.comparisonBox a d s c),
        Monotone (fun k => hseq k z) := by
      intro z hz j k hjk
      induction k with
      | zero =>
          have : j = 0 := by omega
          subst j
          exact le_rfl
      | succ k ih =>
          by_cases hjk' : j ≤ k
          · exact (ih hjk').trans (hseqStep k z hz)
          · have : j = k + 1 := by omega
            subst j
            exact le_rfl
    have hsupE : ∀ z, z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c →
        (h z : EReal) = ⨆ k : ℕ, (hseq k z : EReal) := by
      intro z hz
      have hrealSup : h z = sSup (Set.range fun k : ℕ => hseq k z) := by
        simpa only [iSup] using hsup z hz
      have hupper : ∀ k : ℕ, hseq k z ≤ M := by
        intro k
        exact (abs_le.mp (hseqBound k z hz)).2
      rw [hrealSup]
      exact PParabolic.Supersolutions.Internal.LocalEnergy.Weak.coe_sSup_range_eq_iSup (fun k : ℕ => hseq k z) M hupper
    have hseqDataOuter :
        ∀ k, ContinuousOn (hseq k) (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) ∧
          PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox a d s c) (hseq k) ∧
          ∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c,
            hseq k ζ = PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne
              w.val hlower k ζ := by
      intro k
      refine ⟨(hseqData k).1, (hseqData k).2.1, ?_⟩
      intro ζ hζ
      exact (hseqData k).2.2 ζ hζ
    have hseqUniqueOuter :
        ∀ k v, ContinuousOn v (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) →
          PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox a d s c) v →
          (∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c,
            v ζ = PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne
              w.val hlower k ζ) →
          ∀ z ∈ closure (PParabolic.Analysis.Comparison.comparisonBox a d s c), v z = hseq k z := by
      intro k v hvC hvW hvTrace z hz
      apply hseqUnique k v hvC hvW ?_ z hz
      intro ζ hζ
      exact hvTrace ζ hζ
    exact ⟨hlower, hseq, h,
      hseqDataOuter, hseqUniqueOuter, hseqMono, hseqLe, ⟨M, hseqBound, hlimBound⟩,
      hpar, hsupE, huniform⟩
  let lower (w : S) : BddBelow (w.val '' PParabolic.Analysis.Comparison.comparisonBoundary a d s c) :=
    Classical.choose (sourceStage w)
  let stage (w : S) : Wiener.Resolutivity.Perron.replacementPatchLimitResult p a d s c had hsc hne
      w.val (lower w) := Classical.choose_spec (sourceStage w)
  let seq (w : S) : ℕ → PParabolic.Space n × ℝ → ℝ := Classical.choose (stage w)
  let lim (w : S) : PParabolic.Space n × ℝ → ℝ :=
    Classical.choose (Classical.choose_spec (stage w))
  let P : S → PParabolic.Space n × ℝ → ℝ := fun w z =>
    PParabolic.Perron.Internal.Resolutivity.Perron.replacementPatch a d s b (lim w) w.val z
  refine ⟨c, hbc, hsc, hCU, hne, P, ?_, ?_⟩
  · intro w
    let seqw := seq w
    let hw := lim w
    have hstage := Classical.choose_spec (Classical.choose_spec (stage w))
    rcases hstage with ⟨hdata, hseqUnique, hmono, hseqle, hseqbound,
      hpar, hsup, huniform⟩
    have hdataPar : ∀ k,
        ContinuousOn (seqw k) (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) ∧
          PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a d s c) (seqw k) ∧
          ∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c,
            seqw k ζ = PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne
              w.val (lower w) k ζ := by
      intro k
      refine ⟨(hdata k).1, ?_, (hdata k).2.2⟩
      rw [PParabolic.IsPParabolic]
      exact ⟨(hdata k).1.mono subset_closure, (hdata k).2.1⟩
    have hls : LowerSemicontinuousOn w.val (PParabolic.Analysis.Comparison.comparisonBoundary a d s c) := by
      intro z hz r hr
      have he := w.property.1.1 z (hBU hz) (r : EReal)
        (EReal.coe_lt_coe_iff.mpr hr)
      exact (he.filter_mono (nhdsWithin_mono z hBU)).mono
        (fun _ hh => EReal.coe_lt_coe_iff.mp hh)
    have hle : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c, hw z ≤ w.val z := by
      intro z hz
      apply EReal.coe_le_coe_iff.mp
      rw [hsup z hz]
      exact iSup_le (fun k => EReal.coe_le_coe_iff.mpr (hseqle k z hz))
    have htop : ∀ x ∈ PParabolic.Analysis.Comparison.spatialBox a d, hw (x, b) ≤ w.val (x, b) := by
      intro x hx
      have hz : (x, b) ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c := ⟨hx, hsb, hbc⟩
      exact hle (x, b) hz
    have htopMem : ∀ x ∈ PParabolic.Analysis.Comparison.spatialBox a d,
        (x, b) ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c := by
      intro x hx
      exact ⟨hx, hsb, hbc⟩
    have hseqTop : ∀ k x, x ∈ PParabolic.Analysis.Comparison.spatialBox a d →
        seqw k (x, b) ≤ w.val (x, b) := by
      intro k x hx
      exact hseqle k (x, b) (htopMem x hx)
    have hcontinuousTop : ∀ x ∈ PParabolic.Analysis.Comparison.spatialBox a d,
        ContinuousWithinAt hw (PParabolic.Analysis.Comparison.comparisonBox a d s c) (x, b) := by
      intro x hx
      exact hpar.1 (x, b) (htopMem x hx)
    have hpatchTop : ∀ x ∈ PParabolic.Analysis.Comparison.spatialBox a d,
        P w (x, b) ≤ w.val (x, b) := by
      intro x hx
      change PParabolic.Perron.Internal.Resolutivity.Perron.replacementPatch a d s b hw w.val (x, b) ≤ w.val (x, b)
      have htopPatchMem : (x, b) ∈ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b :=
        ⟨hx, hsb, le_rfl⟩
      rw [PParabolic.Perron.Internal.Resolutivity.Perron.replacementPatch, if_pos htopPatchMem]
      exact htop x hx
    have hboundary := Wiener.Resolutivity.Perron.replacement_patch_boundary_liminf p U a d s b c had
      hsc hsb hbc hCU hne w.val w.property.1 (lower w) seqw hw hdataPar hsup
    have hlsPatch := Wiener.Resolutivity.Perron.replacement_patch_lowerSemicontinuous p U a d s b c had
      hsc hbc hne hCU w.val w.property.1 (lower w) hls seqw hw hdataPar hmono
      hsup hle
    have hBcl : closure (PParabolic.Analysis.Comparison.spatialBox a d) ×ˢ Icc s c ⊆ U := by
      rw [← PParabolic.Equation.Internal.Comparison.comparisonBox_closure a d hsc]
      exact hCU
    have hpointwise := Wiener.Resolutivity.Perron.tendsto_pointwise_of_uniformlyOn huniform
    have hPatchSuper :
        PParabolic.IsSuperparabolic p U (fun z => (P w z : EReal)) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa only [P] using hlsPatch.1
      · intro z hz
        simp
      · intro z hz
        apply subset_closure
        exact ⟨hz, by simp⟩
      · intro rlo rhi rs rt hrbox hrtime hRcl q hqC hqW hqbd z hz
        have hqbd' : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary rlo rhi rs rt,
            q y ≤ PParabolic.Perron.Internal.Resolutivity.Perron.dp11Replacement a d s b hw w.val y := by
          intro y hy
          have hqbdCast : (q y : EReal) ≤ (PParabolic.Perron.Internal.Resolutivity.Perron.dp11Replacement a d s b hw w.val y : EReal) := by
            rw [Wiener.Resolutivity.Perron.dp11Replacement_eq_replacementPatch]
            exact hqbd y hy
          exact EReal.coe_le_coe_iff.mp hqbdCast
        have hboxcmp := PParabolic.Perron.Internal.Resolutivity.Perron.perron_DP11 p hn U hU w.val w.property.1 w.property.2
          a d had s b c hsb hbc hBcl seqw
          (fun k y => PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne w.val
            (lower w) k y)
          (by
            intro k
            rw [← PParabolic.Equation.Internal.Comparison.comparisonBox_closure a d hsc]
            exact (hdata k).1)
          (fun k => (hdata k).2.1)
          (by
            intro k y hy
            exact hmono y (subset_closure hy) (Nat.le_succ k))
          hseqle
          (fun k => (PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_continuous a d s c had hsc hne
            w.val (lower w) k).continuousOn)
          (by
            intro k y hy
            exact PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_monotone a d s c had hsc hne
              w.val (lower w) y (Nat.le_succ k))
          (by
            intro k y hy
            exact (hdata k).2.2 y hy)
          (by
            intro y hy
            exact PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_tendsto a d s c had hsc hne
              w.val (lower w) hls y hy)
          hw hpar.1 hpointwise rlo rhi rs rt hrbox hrtime hRcl q hqC hqW.2 hqbd'
        have hboxcmp' : q z ≤ PParabolic.Perron.Internal.Resolutivity.Perron.replacementPatch a d s b hw w.val z := by
          calc
            q z ≤ PParabolic.Perron.Internal.Resolutivity.Perron.dp11Replacement a d s b hw w.val z := hboxcmp z hz
            _ = PParabolic.Perron.Internal.Resolutivity.Perron.replacementPatch a d s b hw w.val z :=
              Wiener.Resolutivity.Perron.dp11Replacement_eq_replacementPatch a d s b hw w.val z
        exact EReal.coe_le_coe_iff.mpr hboxcmp'
    have hMsource := w.property.2
    obtain ⟨Mu, hMu⟩ := hMsource
    obtain ⟨Mh, _hseqMh, hMh⟩ := hseqbound
    let M := max Mu Mh
    have hbounded : ∀ z ∈ U, |P w z| ≤ M := by
      intro z hz
      by_cases ha : z ∈ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b
      · have hzC := Wiener.Resolutivity.Perron.replacement_patch_active_subset a d hbc ha
        have h := hMh z hzC
        simpa only [P, PParabolic.Perron.Internal.Resolutivity.Perron.replacementPatch, if_pos ha] using h.trans (le_max_right _ _)
      · have h := hMu z hz
        simpa only [P, PParabolic.Perron.Internal.Resolutivity.Perron.replacementPatch, if_neg ha] using h.trans (le_max_left _ _)
    have hKclosed : IsClosed (closure (PParabolic.Analysis.Comparison.spatialBox a d) ×ˢ Icc s b) :=
      isClosed_closure.prod isClosed_Icc
    have hKsubset : closure (PParabolic.Analysis.Comparison.spatialBox a d) ×ˢ Icc s b ⊆ U := by
      rw [← PParabolic.Equation.Internal.Comparison.comparisonBox_closure a d hsb]
      exact hQ
    have heq : ∀ z ∈ U, z ∉ closure (PParabolic.Analysis.Comparison.spatialBox a d) ×ˢ Icc s b →
        (P w z : EReal) = (w.val z : EReal) := by
      intro z hz hzK
      have hnot : z ∉ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b :=
        fun ha => hzK (Wiener.Resolutivity.Perron.replacement_patch_active_closed a d s b ha)
      simp only [P, PParabolic.Perron.Internal.Resolutivity.Perron.replacementPatch, if_neg hnot]
    have hpres := Wiener.Resolutivity.Perron.replacement_patch_boundary_unchanged U
      (closure (PParabolic.Analysis.Comparison.spatialBox a d) ×ˢ Icc s b) hU hKclosed hKsubset
      (fun z => (P w z : EReal)) (fun z => (w.val z : EReal)) heq
    have hpresReal : ∀ ζ ∈ frontier U,
        (P w : PParabolic.Space n × ℝ → ℝ) =ᶠ[𝓝[U] ζ] w.val ∧
        Filter.liminf (fun z => ((P w z : ℝ) : EReal)) (𝓝[U] ζ) =
          Filter.liminf (fun z => (w.val z : EReal)) (𝓝[U] ζ) ∧
        Filter.limsup (fun z => ((P w z : ℝ) : EReal)) (𝓝[U] ζ) =
          Filter.limsup (fun z => (w.val z : EReal)) (𝓝[U] ζ) := by
      intro ζ hζ
      have hevent : (P w : PParabolic.Space n × ℝ → ℝ) =ᶠ[𝓝[U] ζ] w.val := by
        filter_upwards [hpres ζ hζ |>.1] with z hz
        exact EReal.coe_injective hz
      exact ⟨hevent, hpres ζ hζ |>.2⟩
    have hpresLower : ∀ f : PParabolic.Space n × ℝ → ℝ,
        (∀ ζ ∈ frontier U,
          (f ζ : EReal) ≤ Filter.liminf (fun z => (w.val z : EReal)) (𝓝[U] ζ)) →
        ∀ ζ ∈ frontier U,
          (f ζ : EReal) ≤
            Filter.liminf (fun z => ((P w z : ℝ) : EReal)) (𝓝[U] ζ) := by
      intro f hf ζ hζ
      calc
        (f ζ : EReal) ≤ Filter.liminf (fun z => (w.val z : EReal)) (𝓝[U] ζ) := hf ζ hζ
        _ = Filter.liminf (fun z => ((P w z : ℝ) : EReal)) (𝓝[U] ζ) :=
          (hpresReal ζ hζ).2.1.symm
    have hupperClass : ∀ f : ContinuousMap (frontier U) ℝ,
        (PParabolic.IsSuperparabolic p U (fun z => (w.val z : EReal)) ∧
          (∃ m : ℝ, ∀ z ∈ U, (m : EReal) ≤ (w.val z : EReal)) ∧
          ∀ ζ : frontier U,
            Filter.liminf (fun z : PParabolic.Space n × ℝ => (w.val z : EReal))
              (𝓝[U] (ζ : PParabolic.Space n × ℝ)) ≥ (f ζ : EReal)) →
        (PParabolic.IsSuperparabolic p U (fun z => (P w z : EReal)) ∧
          (∃ m : ℝ, ∀ z ∈ U, (m : EReal) ≤ (P w z : EReal)) ∧
          ∀ ζ : frontier U,
            Filter.liminf (fun z : PParabolic.Space n × ℝ => (P w z : EReal))
              (𝓝[U] (ζ : PParabolic.Space n × ℝ)) ≥ (f ζ : EReal)) := by
      intro f hmem
      rcases hmem with ⟨_, hmemRest⟩
      rcases hmemRest with ⟨⟨m, hm⟩, hboundaryW⟩
      refine ⟨hPatchSuper, ?_⟩
      refine ⟨⟨-M, ?_⟩, ?_⟩
      · intro z hz
        exact EReal.coe_le_coe_iff.mpr (abs_le.mp (hbounded z hz)).1
      · intro ζ
        calc
          (f ζ : EReal) ≤ Filter.liminf (fun z => (w.val z : EReal))
              (𝓝[U] (ζ : PParabolic.Space n × ℝ)) := hboundaryW ζ
          _ = Filter.liminf (fun z => (P w z : EReal))
              (𝓝[U] (ζ : PParabolic.Space n × ℝ)) :=
            (hpresReal ζ.1 ζ.property).2.1.symm
    refine ⟨lower w, seqw, hw, hdata, hseqUnique, hpar, hsup,
      hseqle, hle, ?_, htop, htopMem, hseqTop, hcontinuousTop,
      hpatchTop, hboundary, hlsPatch.1, hPatchSuper,
      hupperClass, ?_, hpresReal, hpresLower⟩
    · intro z
      rfl
    · exact ⟨M, hbounded⟩
  · intro w v huv
    let seqw := seq w
    let seqv := seq v
    let hw := lim w
    let hv := lim v
    have hstagew := Classical.choose_spec (Classical.choose_spec (stage w))
    have hstagev := Classical.choose_spec (Classical.choose_spec (stage v))
    rcases hstagew with ⟨hdataw, _huniquew, _hmonow, hseqlew, _hbw,
      _hparw, hsupw, _huniformw⟩
    rcases hstagev with ⟨hdatav, _huniquev, _hmonov, hseqlev, _hbv,
      _hparv, hsupv, _huniformv⟩
    have hwBU : PParabolic.Analysis.Comparison.comparisonBoundary a d s c ⊆ U := hBU
    have hminorantOrder (k : ℕ) (ζ : PParabolic.Space n × ℝ)
        (hζ : ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c) :
        PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne w.val (lower w) k ζ ≤
          PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne v.val (lower v) k ζ :=
      PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant_mono_data a d s c had hsc hne w.val v.val
        (lower w) (lower v) (fun y hy => huv y (hwBU hy)) k ζ
    have hminorantContinuousW (k : ℕ) :
        ContinuousOn
          (fun ζ => PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne w.val
            (lower w) k ζ) (PParabolic.Analysis.Comparison.comparisonBoundary a d s c) := by
      apply ContinuousOn.congr ((hdataw k).1.mono
        (Wiener.Resolutivity.Perron.replacement_patch_boundary_subset_closure a d hsc))
      intro ζ hζ
      exact (hdataw k).2.2 ζ hζ |>.symm
    have hminorantContinuousV (k : ℕ) :
        ContinuousOn
          (fun ζ => PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne v.val
            (lower v) k ζ) (PParabolic.Analysis.Comparison.comparisonBoundary a d s c) := by
      apply ContinuousOn.congr ((hdatav k).1.mono
        (Wiener.Resolutivity.Perron.replacement_patch_boundary_subset_closure a d hsc))
      intro ζ hζ
      exact (hdatav k).2.2 ζ hζ |>.symm
    have hsolOrder (k : ℕ) :
        ∀ y ∈ closure (PParabolic.Analysis.Comparison.comparisonBox a d s c), seqw k y ≤ seqv k y := by
      let f : PParabolic.Space n × ℝ → ℝ := fun ζ =>
        PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne w.val (lower w) k ζ
      let g : PParabolic.Space n × ℝ → ℝ := fun ζ =>
        PParabolic.Supersolutions.Internal.Comparison.boundaryMetricMinorant a d s c had hsc hne v.val (lower v) k ζ
      have hDD6cmp := Wiener.Resolutivity.Perron.replacement_patch_dd6_compare p a d s c hsc
        hDPDD6
      have hcmp := (hDD6cmp f (hminorantContinuousW k)).2 g
        (hminorantContinuousV k) (fun ζ hζ => hminorantOrder k ζ hζ)
      have hsolw : ContinuousOn (seqw k) (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) ∧
          PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox a d s c) (seqw k) ∧
          (∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c, seqw k ζ = f ζ) := by
        refine ⟨(hdataw k).1, (hdataw k).2.1, ?_⟩
        intro ζ hζ
        exact (hdataw k).2.2 ζ hζ
      have hsolv : ContinuousOn (seqv k) (closure (PParabolic.Analysis.Comparison.comparisonBox a d s c)) ∧
          PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox a d s c) (seqv k) ∧
          (∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a d s c, seqv k ζ = g ζ) := by
        refine ⟨(hdatav k).1, (hdatav k).2.1, ?_⟩
        intro ζ hζ
        exact (hdatav k).2.2 ζ hζ
      exact hcmp (seqw k) (seqv k) hsolw hsolv
    have hlimOrder : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBox a d s c, hw y ≤ hv y := by
      intro y hy
      apply EReal.coe_le_coe_iff.mp
      rw [hsupw y hy, hsupv y hy]
      exact iSup_mono (fun k => EReal.coe_le_coe_iff.mpr (hsolOrder k y (subset_closure hy)))
    refine ⟨?_, ?_⟩
    · intro hlowerW hlowerV k ζ hζ
      exact hminorantOrder k ζ hζ
    · intro z hz
      by_cases ha : z ∈ PParabolic.Analysis.Comparison.spatialBox a d ×ˢ Ioc s b
      · simpa only [P, PParabolic.Perron.Internal.Resolutivity.Perron.replacementPatch, if_pos ha] using
          hlimOrder z (Wiener.Resolutivity.Perron.replacement_patch_active_subset a d hbc ha)
      · simpa only [P, PParabolic.Perron.Internal.Resolutivity.Perron.replacementPatch, if_neg ha] using huv z hz

end Wiener.Resolutivity.Perron
end
