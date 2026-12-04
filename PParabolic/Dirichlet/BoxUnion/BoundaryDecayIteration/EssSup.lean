/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.Cubes
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
open Set MeasureTheory Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
open Classical

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_ae_decay_to_esssup {n : ℕ} {ι : Type*}
    (D : Set (PParabolic.Space n)) (x₀ : PParabolic.Space n) (t₀ : ℝ)
    (f : ι → PParabolic.Space n × ℝ → ℝ)
    (hUniform : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ i : ι, ∀ r : ℝ, 0 < r → r < δ →
        ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ r ×ˢ Ioo (t₀-r) (t₀+r)), f i z ≤ ε) :
    ∀ i : ι, Tendsto
      (fun r : ℝ => essSup (fun z => ENNReal.ofReal (f i z))
        ((volume : Measure (PParabolic.Space n × ℝ)).restrict
          ((D ∩ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ r) ×ˢ Ioo (t₀-r) (t₀+r))))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  intro i
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  by_cases htop : ε = ⊤
  · rw [htop]
    exact Filter.Eventually.of_forall (fun _ => le_top)
  · have hεreal : 0 < ε.toReal := ENNReal.toReal_pos (ne_of_gt hε) htop
    let e : ℝ := ε.toReal / 2
    have he : 0 < e := by dsimp [e]; positivity
    obtain ⟨δ,hδ,hAEall⟩ := hUniform e he
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have hinside :
        ((D ∩ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ r) ×ˢ Ioo (t₀-r) (t₀+r)) ⊆
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ r ×ˢ Ioo (t₀-r) (t₀+r) := by
      rintro ⟨y,t⟩ ⟨hy,ht⟩
      exact ⟨inter_subset_right hy,ht⟩
    have hAE : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
        ((D ∩ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ r) ×ˢ Ioo (t₀-r) (t₀+r)),
        ENNReal.ofReal (f i z) ≤ ENNReal.ofReal e := by
      have h := hAEall i r hr.1 hr.2
      have h' := ae_mono (Measure.restrict_mono hinside le_rfl) h
      filter_upwards [h'] with z hz
      exact ENNReal.ofReal_le_ofReal hz
    have hsup : essSup (fun z => ENNReal.ofReal (f i z))
        ((volume : Measure (PParabolic.Space n × ℝ)).restrict
          ((D ∩ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x₀ r) ×ˢ Ioo (t₀-r) (t₀+r))) ≤ ENNReal.ofReal e :=
      essSup_le_of_ae_le _ hAE
    have hele : ENNReal.ofReal e ≤ ε := by
      have hreal : e ≤ ε.toReal := by dsimp [e]; linarith
      have h := ENNReal.ofReal_le_ofReal hreal
      rw [ENNReal.ofReal_toReal htop] at h
      exact h
    exact hsup.trans hele

end Wiener.Resolutivity.Dirichlet
