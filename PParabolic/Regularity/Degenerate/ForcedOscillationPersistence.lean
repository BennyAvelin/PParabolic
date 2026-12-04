/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.HarnackPlateauAlgebra
public import PParabolic.Regularity.Degenerate.Cold.PlateauPersistenceComposition
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Weak

/-- The persistence estimate propagates a lower bound from an interior time to
the original fixed top in the origin-centered cylinders. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_degenerate_persistence_clock {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ κ : ℝ,0 < κ ∧ ∀ R ω ε K s t top : ℝ,
      0 < R → 0 < ω → 0 < ε → s < t → t < top →
      top = s+K*ω^(2-p.val)*R^p.val → K ≤ κ*ε^(2-p.val)*(4:ℝ)^p.val →
      ∀ (W : PParabolic.Space n × ℝ → ℝ) (J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8*R) ×ˢ Ioo s top) W J →
      PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8*R)) s top W J →
      (∀ r : ℝ,0 < r → r < 8*R → ∀ a ∈ Ioo s top,
        MemLp (fun x => W (x,a)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 r)) ∧
        Tendsto (fun q => eLpNorm (fun x => W (x,q)-W (x,a)) 2
          (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 r))) (𝓝[Ioo s top] a) (𝓝 0)) →
      (∃ L : ℝ,∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8*R) ×ˢ Ioo s top),
        0 ≤ W z ∧ W z ≤ L) →
      (∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (4*R)),ε*ω ≤ W (x,t)) →
      ∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (2*R) ×ˢ Ioo t top),ε*ω ≤ W z := by
  obtain ⟨κ,hκ,hpersist⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_plateau_persistence_constant n hn p hp
  refine ⟨κ,hκ,?_⟩
  intro R ω ε K s t top hR hω hε hst htt htop hchoice W J hraw hpaths hslices hbound hplateau
  have h4 : PParabolic.euclideanBall (n := n) (4*R) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8*R) := by
    rw [← PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq]
    exact PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_mono 0 (by linarith only [hR])
  have htime : Ioo t top ⊆ Ioo s top := fun _ ha => ⟨hst.trans ha.1,ha.2⟩
  have hdom := Set.prod_mono h4 htime
  have hraw4 := hraw.restrict_open hdom ((PParabolic.Analysis.isOpen_euclideanBall (4*R)).prod isOpen_Ioo)
  have hpaths4 : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) (PParabolic.euclideanBall (4*R)) t top W J := by
    intro D ho hb hc hD a c hta hac hctop
    exact hpaths D ho hb hc (hD.trans h4) a c (hst.trans hta) hac hctop
  have hL2 : ∀ E : Set (PParabolic.Space n),IsOpen E → IsCompact (closure E) →
      closure E ⊆ PParabolic.euclideanBall (4*R) → ∀ a ∈ Ico t top,
      MemLp (fun x => W (x,a)) 2 (volume.restrict E) ∧
      Tendsto (fun q => eLpNorm (fun x => W (x,q)-W (x,a)) 2
        (volume.restrict E)) (𝓝[Ico t top] a) (𝓝 0) := by
    intro E _ho _hc hE a ha
    have hsmall : E ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (4*R) := by
      rw [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq]
      exact subset_closure.trans hE
    have hμ := Measure.restrict_mono hsmall (le_rfl : (volume : Measure (PParabolic.Space n)) ≤ volume)
    have hs := hslices (4*R) (by positivity) (by linarith only [hR]) a ⟨hst.trans_le ha.1,ha.2⟩
    refine ⟨hs.1.mono_measure hμ,?_⟩
    have hinc : Ico t top ⊆ Ioo s top := fun _ hq => ⟨hst.trans_le hq.1,hq.2⟩
    have hlim := hs.2.mono_left (nhdsWithin_mono _ hinc)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    · intro q
      exact bot_le
    · intro q
      exact eLpNorm_mono_measure _ hμ
  obtain ⟨L,hL⟩ := hbound
  have hbound4 := ae_mono (Measure.restrict_mono hdom le_rfl) hL
  have hinit : ∀ r : ℝ,0 < r → r < 4*R →
      ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (n := n) r),ε*ω ≤ W (x,t) := by
    intro r _hr hr4
    have hsmall : PParabolic.euclideanBall (n := n) r ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (4*R) := by
      rw [← PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq]
      exact PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_mono 0 hr4.le
    exact ae_mono (Measure.restrict_mono hsmall le_rfl) hplateau
  have hclock : top ≤ t+κ*(ε*ω)^(2-p.val)*(4*R)^p.val := by
    have hbase : 0 ≤ ω^(2-p.val)*R^p.val := by positivity
    have hbudget := mul_le_mul_of_nonneg_right hchoice hbase
    have hscale : κ*(ε*ω)^(2-p.val)*(4*R)^p.val =
        (κ*ε^(2-p.val)*(4:ℝ)^p.val)*(ω^(2-p.val)*R^p.val) := by
      rw [Real.mul_rpow hε.le hω.le,
        Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hR.le]
      ring
    rw [hscale,htop]
    nlinarith only [hbudget,hst]
  obtain ⟨hprod,_hslice,_hcanon⟩ := hpersist (4*R) t top (ε*ω)
    (by positivity) (mul_pos hε hω) htt W J hraw4 hpaths4 hL2 ⟨L,hbound4⟩ hinit
  rw [min_eq_left hclock] at hprod
  simpa only [show (4*R)/2 = 2*R by ring,PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using hprod

end Wiener.LocalEnergy.Weak
