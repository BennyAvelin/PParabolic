/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.ContinuousContinuationCrossStart
public import PParabolic.Capacity.Infrastructure.Necessity.CapacityDomainCompactApproximationUse
import PParabolic.Capacity.WholeSpace.WholeSpaceCompactApproximationOuterLimitUse
import PParabolic.Capacity.CompactReductionWeak
import PParabolic.Supersolutions.LocalRestriction
namespace Wiener
end Wiener
namespace Wiener.Capacity
end Wiener.Capacity

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Capacity
open Wiener.Comparison

/-- Compact-indicator reductions agree on the later continuation cylinder
when their zero-data start is moved earlier. -/
theorem _root_.PParabolic.Capacity.Internal.Capacity.compact_potential_cross_start {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) (b₀ : ℝ) (hbb : b₀ ≤ d.bottom) :
    let d₀ : PParabolic.CapacityDatum n := { d with
      bottom := b₀
      bottom_lt_top := hbb.trans_lt d.bottom_lt_top
      subset := by
        intro z hz
        have h := d.subset hz
        exact ⟨h.1,hbb.trans_lt h.2.1,h.2.2⟩ }
    ∀ z ∈ PParabolic.Capacity.continuation d,
      PParabolic.balayage p d₀.radius d₀.bottom (PParabolic.Capacity.obstacle d₀) z =
        PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z := by
  classical
  dsimp only
  let d₀ : PParabolic.CapacityDatum n := { d with
    bottom := b₀
    bottom_lt_top := hbb.trans_lt d.bottom_lt_top
    subset := by
      intro z hz
      have h := d.subset hz
      exact ⟨h.1,hbb.trans_lt h.2.1,h.2.2⟩ }
  let Ω := PParabolic.Capacity.continuation d
  let Ω₀ := PParabolic.Capacity.continuation d₀
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hΩsub : Ω ⊆ Ω₀ := by
    intro z hz
    exact ⟨hz.1,hbb.trans_lt hz.2⟩
  have hKΩ : d.compactSet ⊆ Ω := by
    intro z hz
    have h := d.subset hz
    exact ⟨h.1,h.2.1⟩
  obtain ⟨Kj,ψ,hKj,_hKnear,hKanti,_hKlim,hKQ,hsmooth,hsupp,hbounds,
    hequals,_hpen,hstep,hevent,_houter⟩ :=
    PParabolic.Capacity.Internal.Necessity.nproof_capacity_domain_compact_approximation_use_site_source
      hn p hp d.radius d.radius d.bottom d.top d.bottom d.top d.height
      d.radius_pos d.radius_pos d.bottom_lt_top d.bottom_lt_top d.height_pos
      (Subset.rfl) d.compactSet d.isCompact d.subset
  have hSΩ : Kj 0 ⊆ Ω := by
    intro z hz
    have h := hKQ 0 hz
    exact ⟨h.1,h.2.1⟩
  have hsψ (j : ℕ) : tsupport (ψ j) ⊆ Kj 0 :=
    (hsupp j).trans (hKanti (Nat.zero_le j))
  have hψK (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ d.compactSet) : ψ j z = d.height := by
    obtain ⟨V,_hV,hKV,hVeq⟩ := hequals j
    exact hVeq z (hKV hz)
  have hanti (z : PParabolic.Space n × ℝ) : Antitone (fun j => ψ j z) := by
    apply antitone_nat_of_succ_le
    intro j
    exact hstep j z
  have hInter : (⋂ j, tsupport (ψ j)) = d.compactSet := by
    ext z
    constructor
    · intro hz
      by_contra hzK
      have hO : IsOpen ({z}ᶜ : Set (PParabolic.Space n × ℝ)) := isOpen_compl_singleton
      have hKO : d.compactSet ⊆ ({z}ᶜ : Set (PParabolic.Space n × ℝ)) := by
        intro y hy hyz
        exact hzK (by simpa only [Set.mem_singleton_iff] using hyz ▸ hy)
      obtain ⟨N,hN⟩ := hevent ({z}ᶜ) hO hKO
      have hzN := (Set.mem_iInter.mp hz) N
      exact hN N le_rfl hzN (by simp)
    · intro hzK
      apply Set.mem_iInter.mpr
      intro j
      apply subset_tsupport
      change ψ j z ≠ 0
      rw [hψK j z hzK]
      exact d.height_pos.ne'
  have hE₀ := PParabolic.Capacity.Internal.Necessity.decreasing_outer_obstacle_E10_application_source hn p hp
    d.radius b₀ d.height d.radius_pos d.height_pos.le d.compactSet d.isCompact
    (hKΩ.trans hΩsub) (Kj 0) (hKj 0) (hSΩ.trans hΩsub) ψ
    (fun j => (hsmooth j).continuous) hsψ hbounds hψK hanti hInter
  have hE := PParabolic.Capacity.Internal.Necessity.decreasing_outer_obstacle_E10_application_source hn p hp
    d.radius d.bottom d.height d.radius_pos d.height_pos.le d.compactSet d.isCompact
    hKΩ (Kj 0) (hKj 0) hSΩ ψ (fun j => (hsmooth j).continuous)
    hsψ hbounds hψK hanti hInter
  obtain ⟨_U₀,_G₀,_H₀,_μ₀,_ν₀,_u₀,_μS₀,_hp₀,_hm₀,_hr₀,hlim₀,_hrest₀⟩ := hE₀
  obtain ⟨_U,_G,_H,_μ,_ν,_u,_μS,_hp,_hm,_hr,hlim,_hrest⟩ := hE
  have hPE : ∀ᵐ z ∂volume.restrict Ω,
      PParabolic.balayage p d.radius b₀ (PParabolic.Capacity.obstacle d) z =
        PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z := by
    have hlim₀' := hlim₀.filter_mono (ae_mono (Measure.restrict_mono hΩsub le_rfl))
    filter_upwards [hlim₀',hlim,ae_restrict_mem hΩ.measurableSet] with z hz₀ hz hzΩ
    have heq : (fun j => PParabolic.balayage p d.radius b₀ (ψ j) z) =
        (fun j => PParabolic.balayage p d.radius d.bottom (ψ j) z) := by
      funext j
      apply PParabolic.Capacity.Internal.Capacity.continuous_obstacle_continuation_cross_start hn p hp d.radius b₀ d.bottom d.top d.height
        d.radius_pos hbb d.bottom_lt_top d.height_pos.le (ψ j) (hsmooth j).continuous
      · exact (hKj j).of_isClosed_subset (isClosed_tsupport (ψ j)) (hsupp j)
      · exact (hsupp j).trans (hKQ j)
      · exact hbounds j
      · exact hzΩ
    rw [heq] at hz₀
    exact tendsto_nhds_unique hz₀ hz
  obtain ⟨_hs₀,u₀,hu₀rep,_hu₀weak,hu₀canon⟩ := PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_weak hn p hp d₀
  obtain ⟨_hs,u,hurep,_huweak,hucanon⟩ := PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_weak hn p hp d
  have huAE : u₀ =ᵐ[volume.restrict Ω] u := by
    filter_upwards [hPE,ae_restrict_mem hΩ.measurableSet] with z hz hzo
    apply EReal.coe_injective
    calc
      (u₀ z : EReal) = PParabolic.balayage p d.radius b₀ (PParabolic.Capacity.obstacle d) z := hu₀rep ⟨z,hΩsub hzo⟩
      _ = PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z := hz
      _ = (u z : EReal) := (hurep ⟨z,hzo⟩).symm
  intro z hz
  calc
    PParabolic.balayage p d₀.radius d₀.bottom (PParabolic.Capacity.obstacle d₀) z =
        PParabolic.essLiminf Ω₀ u₀ ⟨z,hΩsub hz⟩ :=
      (hu₀canon ⟨z,hΩsub hz⟩).symm
    _ = PParabolic.essLiminf Ω u₀ ⟨z,hz⟩ :=
      (PParabolic.Supersolutions.Comparison.essLiminf_restrict_open Ω₀ Ω hΩ hΩsub u₀ z hz (hΩsub hz)).1.symm
    _ = PParabolic.essLiminf Ω u ⟨z,hz⟩ :=
      PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_congr_ae Ω huAE ⟨z,hz⟩
    _ = PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z := hucanon ⟨z,hz⟩

end Wiener.Capacity
