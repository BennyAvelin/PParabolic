/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Hot.OneStep
public import PParabolic.Regularity.Hot.Delayed
import Mathlib.MeasureTheory.Measure.Restrict
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Hot
end Wiener.LocalEnergy.Hot

public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Wiener.LocalEnergy.Hot

/-- The whole one-step source paragraph, including a receiving Lebesgue time
selected from its positive-length slab. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_scaled_one_step_expansion_with_lebesgue_time
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ a : ℝ, a = (1/8 : ℝ) ∧
    ∃ Tδ μo μhat : {α : ℝ // α ∈ Ioo (0 : ℝ) 1} → ℝ,
    ∃ μhatStar θ : ℝ,
      μhatStar = μhat ⟨(1/2 : ℝ), by norm_num⟩ ∧
      θ = -Real.log μhatStar / Real.log 2 ∧
      (∀ α : {x : ℝ // x ∈ Ioo (0 : ℝ) 1},
        0 < Tδ α ∧ 0 < μo α ∧
        μhat α = (1/2 : ℝ) * min (μo α) 1 ∧
        0 < μhat α ∧ μhat α ≤ 1/2) ∧
      0 < θ ∧
      ∀ α : {x : ℝ // x ∈ Ioo (0 : ℝ) 1},
      ∀ s S : ℝ, ∀ u : PParabolic.Space n × ℝ → ℝ,
      ∀ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s S u G →
      ∀ (y : PParabolic.Space n) (r N t : ℝ),
      0 < r → 0 < N → t ∈ Ico s S →
      {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 4*r} ⊆
        {x : PParabolic.Space n | PParabolic.spatialLength x < 8} →
      t + Tδ α * N^(2-p.val)*r^p.val ≤ S →
      ENNReal.ofReal α * volume {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < r} ≤
        volume {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < r ∧ N < u (x,t)} →
      (∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 2*r} ×ˢ
          Ioo (t+Tδ α*N^(2-p.val)*r^p.val/2) (t+Tδ α*N^(2-p.val)*r^p.val)),
        μo α*N ≤ u z) ∧
      (∀ τ ∈ Ioo (t+Tδ α*N^(2-p.val)*r^p.val/2)
          (t+Tδ α*N^(2-p.val)*r^p.val),
        ∀ᵐ x ∂volume.restrict {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 2*r},
          μhat α*N < u (x,τ)) ∧
      ∃ τ ∈ Ioo (t+Tδ α*N^(2-p.val)*r^p.val/2)
          (t+Tδ α*N^(2-p.val)*r^p.val),
        PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ ∧
        (∀ R : ℝ, 0 < R → R < 8 →
          PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) R)
            u τ 1 ∧
          PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) R)
            u τ (-1)) ∧
        ∀ᵐ x ∂volume.restrict {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 2*r},
          μhat α*N < u (x,τ) := by
  classical
  let αstar : {x : ℝ // x ∈ Ioo (0 : ℝ) 1} := ⟨(1/2 : ℝ), by norm_num⟩
  have hsource : ∀ α : {x : ℝ // x ∈ Ioo (0 : ℝ) 1},
      ∃ Tδ μo μhat θδ : ℝ,
        0 < Tδ ∧ 0 < μo ∧ μhat = (1/2 : ℝ) * min μo 1 ∧
        0 < μhat ∧ μhat ≤ 1/2 ∧
        θδ = -Real.log μhat / Real.log 2 ∧ 0 < θδ ∧
        ∀ (s S : ℝ) (u : PParabolic.Space n × ℝ → ℝ)
          (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
          PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s S u G →
          ∀ (y : PParabolic.Space n) (r N t : ℝ),
          0 < r → 0 < N → t ∈ Ico s S →
          {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 4*r} ⊆
            {x : PParabolic.Space n | PParabolic.spatialLength x < 8} →
          t + Tδ*N^(2-p.val)*r^p.val ≤ S →
          ENNReal.ofReal α * volume {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < r} ≤
            volume {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < r ∧ N < u (x,t)} →
          (∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 2*r} ×ˢ
              Ioo (t+Tδ*N^(2-p.val)*r^p.val/2) (t+Tδ*N^(2-p.val)*r^p.val)),
            μo*N ≤ u z) ∧
          (∀ τ ∈ Ioo (t+Tδ*N^(2-p.val)*r^p.val/2)
              (t+Tδ*N^(2-p.val)*r^p.val),
            ∀ᵐ x ∂volume.restrict {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 2*r},
              μhat*N < u (x,τ)) := by
    intro α
    exact PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_scaled_one_step_expansion n hn p hp α.1 α.2.1 α.2.2
  choose Tδ μo μhat θδ hTδ hμo hμhatEq hμhatPos hμhatLe hθEq hθPos hExpansion
    using hsource
  refine ⟨(1/8 : ℝ), rfl, Tδ, μo, μhat, μhat αstar,
    -Real.log (μhat αstar) / Real.log 2, rfl, rfl, ?_, ?_, ?_⟩
  · intro α
    exact ⟨hTδ α, hμo α, hμhatEq α, hμhatPos α, hμhatLe α⟩
  · simpa only [hθEq αstar] using hθPos αstar
  · intro α s S u G hu y r N t hr hN ht hball hwindow hseed
    rcases hExpansion α s S u G hu y r N t hr hN ht hball hwindow hseed with
      ⟨horder, hseedEvery⟩
    let a := t + Tδ α * N^(2-p.val)*r^p.val/2
    let b := t + Tδ α * N^(2-p.val)*r^p.val
    let J := Ioo a b
    have hNpow : 0 < N^(2-p.val) := Real.rpow_pos_of_pos hN _
    have hrpow : 0 < r^p.val := Real.rpow_pos_of_pos hr _
    have hD : 0 < Tδ α * N^(2-p.val)*r^p.val :=
      mul_pos (mul_pos (hTδ α) hNpow) hrpow
    have hab : a < b := by
      dsimp [a, b]
      nlinarith only [hD]
    have hsa : s < a := by
      dsimp [a]
      nlinarith only [ht.1, hD]
    have hbt : b ≤ S := by
      dsimp [b]
      exact hwindow
    have hJsubset : J ⊆ Ioo s S := by
      intro τ hτ
      change a < τ ∧ τ < b at hτ
      change s < τ ∧ τ < S
      exact ⟨lt_trans hsa hτ.1, lt_of_lt_of_le hτ.2 hbt⟩
    have hroom : PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8 ×ˢ Ioo s S ⊆
        {x : PParabolic.Space n | PParabolic.spatialLength x < 8} ×ˢ Ioo s S := by
      rintro ⟨x, τ⟩ ⟨hx, hτ⟩
      have hx' : PParabolic.spatialLength x < 8 := by
        change PParabolic.spatialLength (x - (0 : PParabolic.Space n)) < 8 at hx
        simpa only [sub_zero] using hx
      exact ⟨Set.mem_ofPred_eq.mpr hx', hτ⟩
    have hgood : ∀ᵐ τ ∂volume.restrict (Ioo s S), PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ :=
      PParabolic.Regularity.Internal.LocalEnergy.Hot.raw_ae_isLebesgueTime p hu.1.1 hroom
    have hgoodJ : ∀ᵐ τ ∂volume.restrict J, PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ :=
      ae_mono (Measure.restrict_mono_set volume hJsubset) hgood
    have hJne : volume J ≠ 0 := by
      change volume (Ioo a b) ≠ 0
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    obtain ⟨τ, hτJ, hτgood⟩ :=
      Measure.exists_mem_of_measure_ne_zero_of_ae hJne hgoodJ
    have hτsource : τ ∈ Ioo s S := hJsubset hτJ
    have htraces : ∀ R : ℝ, 0 < R → R < 8 →
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) R)
          u τ 1 ∧
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) R)
          u τ (-1) := by
      intro R hR hR8
      exact ⟨(PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.right_lebesgue_slice (hu := hu) R τ hR hR8 ⟨hτsource.1.le, hτsource.2⟩),
        (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.left_lebesgue_slice (hu := hu) R τ hR hR8 hτsource)⟩
    have hτseed := hseedEvery τ hτJ
    simpa only [J, a, b] using
      (show (∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 2*r} ×ˢ Ioo a b),
          μo α*N ≤ u z) ∧
        (∀ τ ∈ Ioo a b,
          ∀ᵐ x ∂volume.restrict {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 2*r},
            μhat α*N < u (x,τ)) ∧
        ∃ τ ∈ Ioo a b, PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ ∧
          (∀ R : ℝ, 0 < R → R < 8 →
            PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) R)
              u τ 1 ∧
            PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) R)
              u τ (-1)) ∧
          ∀ᵐ x ∂volume.restrict {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 2*r},
            μhat α*N < u (x,τ) from
        ⟨horder, hseedEvery, τ, hτJ, hτgood, htraces, hτseed⟩)

end Wiener.LocalEnergy.Hot
