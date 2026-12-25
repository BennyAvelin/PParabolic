/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.PersistenceRightTrace
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Degenerate

/-- The full complement and right trace from either original source trace alternative. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.persistence_complement_from_source {n : ℕ} (p : PParabolic.Exponent)
    (R b s S : ℝ) (hR : 0 < R) (hb : 0 < b) (hsS : s < S)
    (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hv : PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall R ×ˢ Ioo s S) v G)
    (hnonneg : ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo s S), 0 ≤ v y)
    (v0 : PParabolic.Space n → ℝ) (A : Set ℝ) (hA : volume Aᶜ = 0)
    (htrace : (∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall R),
      Tendsto (fun t => v (x,t)) (𝓝[A ∩ Ioo s S] s) (𝓝 (v0 x))) ∨
      (∀ r : ℝ, 0 < r → r < R →
        Tendsto (fun t => eLpNorm (fun x => v (x,t)-v0 x) 2
          (volume.restrict (PParabolic.euclideanBall (n := n) r)))
          (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S) (𝓝 0)))
    (horder : ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall R), b ≤ v0 x) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (PParabolic.euclideanBall R ×ˢ Ioo s S)
      (fun y => b-min (v y) b) (fun y => -(if v y < b then G y else 0)) ∧
    (∀ phi : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall R ×ˢ Ioo s S),
      (∀ y, 0 ≤ phi.val y) →
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => b-min (v y) b)
        (fun y => -(if v y < b then G y else 0)) phi.val y
        ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo s S)) ≤ 0) ∧
    (∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo s S),
      0 ≤ b-min (v y) b ∧ b-min (v y) b ≤ b) ∧
    ∀ r : ℝ, 0 < r → r < R →
      Tendsto (fun t => eLpNorm (fun x => b-min (v (x,t)) b) 2
        (volume.restrict (PParabolic.euclideanBall (n := n) r)))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S) (𝓝 0) := by
  apply PParabolic.Regularity.Internal.LocalEnergy.Degenerate.persistence_deficit_complement p R b s S hR hb hsS v G hv hnonneg
  rcases htrace with hlimit | hlimit
  · have hm : AEStronglyMeasurable v
        ((volume.restrict (PParabolic.euclideanBall R)).prod (volume.restrict (Ioo s S))) := by
      simpa only [Measure.prod_restrict, Measure.volume_eq_prod] using hv.1.1
    have hn : ∀ᵐ y ∂(volume.restrict (PParabolic.euclideanBall R)).prod
        (volume.restrict (Ioo s S)), 0 ≤ v y := by
      simpa only [Measure.prod_restrict, Measure.volume_eq_prod] using hnonneg
    have hgood : ∀ᵐ t ∂volume.restrict (Ioo s S),
        AEStronglyMeasurable (fun x => v (x,t)) (volume.restrict (PParabolic.euclideanBall R)) ∧
        (∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall R), 0 ≤ v (x,t)) := by
      filter_upwards [hm.prodMk_right, Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.tendsto_ae hn)] with t ht hn
      exact ⟨ht, hn⟩
    let B : Set ℝ := {t | t ∈ Ioo s S →
      AEStronglyMeasurable (fun x => v (x,t)) (volume.restrict (PParabolic.euclideanBall R)) ∧
        (∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall R), 0 ≤ v (x,t))}
    have hB : ∀ᵐ t ∂volume, t ∈ B := by
      exact (ae_restrict_iff' measurableSet_Ioo).mp hgood
    have hAB : volume (A ∩ B)ᶜ = 0 := by
      apply mem_ae_iff.mp
      filter_upwards [mem_ae_iff.mpr hA, hB] with t ht hb
      exact ⟨ht, hb⟩
    apply PParabolic.Regularity.Internal.LocalEnergy.Degenerate.persistence_ae_right_limit_deficit R b s S hR hb hsS v v0 (A ∩ B) hAB
    · intro t ht
      exact (ht.1.2 ht.2).1
    · intro t ht
      exact (ht.1.2 ht.2).2
    · filter_upwards [hlimit] with x hx
      exact hx.mono_left (nhdsWithin_mono _ (fun t ht => ⟨ht.1.1, ht.2⟩))
    · exact horder
  · apply PParabolic.Regularity.Internal.LocalEnergy.Degenerate.persistence_l2_right_limit_deficit R b s S v v0 hlimit
    · intro r _hr hrR
      have hm : AEStronglyMeasurable v
          ((volume.restrict (PParabolic.euclideanBall R)).prod (volume.restrict (Ioo s S))) := by
        simpa only [Measure.prod_restrict, Measure.volume_eq_prod] using hv.1.1
      have ht := (ae_restrict_iff' measurableSet_Ioo).mp hm.prodMk_right
      filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_ae s S ht,
        PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin s S self_mem_nhdsWithin]
        with t ht hts
      exact (ht hts).mono_measure (Measure.restrict_mono (fun _ hx => lt_trans hx hrR) le_rfl)
    · intro r _hr hrR
      exact ae_mono (Measure.restrict_mono (fun _ hx => lt_trans hx hrR) le_rfl) horder
end Wiener.LocalEnergy.Degenerate
