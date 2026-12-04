/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.TimeCells
public import PParabolic.Analysis.Euclidean
public import PParabolic.Equation.Evolution.CellReaction
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Regularity
end Wiener.Resolutivity.Regularity

public section
open MeasureTheory Set
noncomputable section
namespace Wiener.Resolutivity.Regularity

/-- The clock identities and terminal window in the source normalization. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.logarithmic_clock {p δ ℓ σ ν M ρ s τ₁ : ℝ}
    (_hp₁ : 1 < p) (hp₂ : p < 2) (hδ : 0 < δ) (hℓ : 0 < ℓ)
    (hσ : 0 < σ) (hν : 0 < ν) (hM : 0 < M) (hρ : 0 < ρ)
    (hsmall : (4 : ℝ)^p * ν * σ^(2-p) < δ)
    (hτ : let a := 2-p
      let τ₀ := Real.log (δ / ((4 : ℝ)^p * ν * σ^a))
      let k₀ := ℓ * Real.exp (τ₀/a)
      τ₀ + k₀^a ≤ τ₁ ∧ τ₁ ≤ τ₀ + 2*k₀^a) :
    let a := 2-p
    let τ₀ := Real.log (δ / ((4 : ℝ)^p * ν * σ^a))
    let k₀ := ℓ * Real.exp (τ₀/a)
    let T := δ * M^a * ρ^p
    let t₁ := s + T*(1-Real.exp (-τ₁))
    let M₀ := σ*M*Real.exp (-(τ₁-τ₀)/a)
    let ε := Real.exp (-τ₀-2*k₀^a)
    let η := (1/2 : ℝ)*σ*Real.exp (-2*k₀^a/a)
    0 < τ₀ ∧ 0 < ε ∧ ε < 1 ∧ 0 < η ∧
      t₁ ≤ s+(1-ε)*T ∧ η*M ≤ M₀/2 ∧
      (4 : ℝ)^p * ν * σ^a * Real.exp τ₀ = δ ∧
      ν*M₀^a*(4*ρ)^p = T*Real.exp (-τ₁) ∧
      t₁ + ν*M₀^a*(4*ρ)^p = s+T := by
  dsimp only at hτ ⊢
  let a := 2-p
  let D := (4 : ℝ)^p * ν * σ^a
  let τ₀ := Real.log (δ / D)
  let k₀ := ℓ * Real.exp (τ₀/a)
  let T := δ * M^a * ρ^p
  let M₀ := σ*M*Real.exp (-(τ₁-τ₀)/a)
  have ha : 0 < a := by dsimp [a]; linarith
  have hD : 0 < D := by dsimp [D]; positivity
  have hτ₀ : 0 < τ₀ := Real.log_pos ((one_lt_div hD).2 hsmall)
  have hk : 0 < k₀ := by dsimp [k₀]; positivity
  have hkpow : 0 < k₀^a := Real.rpow_pos_of_pos hk a
  have hT : 0 < T := by dsimp [T]; positivity
  have hexp0 : D * Real.exp τ₀ = δ := by
    dsimp [τ₀]
    rw [Real.exp_log (div_pos hδ hD)]
    exact mul_div_cancel₀ δ hD.ne'
  have htau1 : τ₁ ≤ τ₀ + 2*k₀^a := hτ.2
  have heps : Real.exp (-τ₀-2*k₀^a) ≤ Real.exp (-τ₁) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hheight : Real.exp (-2*k₀^a/a) ≤ Real.exp (-(τ₁-τ₀)/a) := by
    apply Real.exp_le_exp.mpr
    apply (div_le_div_iff_of_pos_right ha).2
    linarith
  have hpowexp : (Real.exp (-(τ₁-τ₀)/a))^a = Real.exp (-(τ₁-τ₀)) := by
    rw [← Real.exp_mul]
    congr 1
    field_simp
  have hM0pow : M₀^a = σ^a * M^a * Real.exp (-(τ₁-τ₀)) := by
    dsimp [M₀]
    rw [Real.mul_rpow (mul_nonneg hσ.le hM.le) (Real.exp_pos _).le,
      Real.mul_rpow hσ.le hM.le, hpowexp]
  have hclock : ν*M₀^a*(4*ρ)^p = T*Real.exp (-τ₁) := by
    rw [hM0pow, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hρ.le]
    dsimp [T]
    have he : Real.exp (-(τ₁-τ₀)) = Real.exp τ₀ * Real.exp (-τ₁) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he]
    dsimp [D] at hexp0
    calc
      _ = ((4 : ℝ)^p * ν * σ^a * Real.exp τ₀) * (M^a * ρ^p * Real.exp (-τ₁)) := by ring
      _ = _ := by rw [hexp0]; ring
  refine ⟨hτ₀, Real.exp_pos _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Real.exp_lt_one_iff.mpr
    linarith
  · positivity
  · nlinarith [heps]
  · have hm := mul_le_mul_of_nonneg_left hheight (mul_nonneg hσ.le hM.le)
    nlinarith
  · exact hexp0
  · exact hclock
  · rw [hclock]
    ring
private theorem logarithmic_clock_window {p δ ℓ σ ν M ρ s τ₁ : ℝ}
    (_hp₁ : 1 < p) (hp₂ : p < 2) (hδ : 0 < δ) (hℓ : 0 < ℓ)
    (hσ : 0 < σ) (hν : 0 < ν) (hM : 0 < M) (hρ : 0 < ρ)
    (hsmall : (4 : ℝ)^p * ν * σ^(2-p) < δ)
    (hτ : let a := 2-p
      let τ₀ := Real.log (δ / ((4 : ℝ)^p * ν * σ^a))
      let k₀ := ℓ * Real.exp (τ₀/a)
      τ₀ + k₀^a ≤ τ₁ ∧ τ₁ ≤ τ₀ + 2*k₀^a) :
    let a := 2-p
    let τ₀ := Real.log (δ / ((4 : ℝ)^p * ν * σ^a))
    let k₀ := ℓ * Real.exp (τ₀/a)
    let T := δ * M^a * ρ^p
    let t₁ := s + T*(1-Real.exp (-τ₁))
    let M₀ := σ*M*Real.exp (-(τ₁-τ₀)/a)
    let ε := Real.exp (-τ₀-2*k₀^a)
    let η := (1/2 : ℝ)*σ*Real.exp (-2*k₀^a/a)
    0 < τ₀ ∧ 0 < ε ∧ ε < 1 ∧ 0 < η ∧
      t₁ ≤ s+(1-ε)*T ∧ η*M ≤ M₀/2 ∧
      (4 : ℝ)^p * ν * σ^a * Real.exp τ₀ = δ ∧
      ν*M₀^a*(4*ρ)^p = T*Real.exp (-τ₁) ∧
      t₁ = s + T - T*Real.exp (-τ₁) ∧
      t₁ + ν*M₀^a*(4*ρ)^p = s+T ∧
      (∀ (n : ℕ) (E : Set (PParabolic.Space n)) (u : PParabolic.Space n × ℝ → ℝ),
        (∀ᵐ z ∂(volume.restrict (E ×ˢ Ioo t₁ (s+T))), M₀/2 ≤ u z) →
        ∀ᵐ z ∂(volume.restrict (E ×ˢ Ioo (s+(1-ε)*T) (s+T))), η*M ≤ u z) ∧
      0 < k₀ ∧ ε ≤ Real.exp (-τ₁) := by
  have h := PParabolic.Regularity.Internal.Resolutivity.Regularity.logarithmic_clock (s := s) _hp₁ hp₂ hδ hℓ hσ hν hM hρ hsmall hτ
  dsimp only at h ⊢
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, h9, ?_, ?_, ?_⟩
  · ring
  · intro n E u hu
    have hsub := Set.prod_mono (Subset.rfl : E ⊆ E) (Set.Ioo_subset_Ioo_left (b := s + δ * M^(2-p) * ρ^p) h5)
    have hres := Measure.restrict_mono hsub (le_refl (volume : Measure (PParabolic.Space n × ℝ)))
    exact (hu.filter_mono (ae_mono hres)).mono (fun _ hz => h6.trans hz)
  · positivity
  · apply Real.exp_le_exp.mpr
    dsimp only at hτ
    linarith [hτ.2]

end Wiener.Resolutivity.Regularity
