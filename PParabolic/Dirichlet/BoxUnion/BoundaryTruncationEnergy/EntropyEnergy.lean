/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.WeakTruncation
public import PParabolic.Analysis.PositivePartEnergy
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


public section
noncomputable section
open Set Filter MeasureTheory Wiener.LocalEnergy.Weak
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The literal source entropy slope and its primitive are the normalized
capped test and capped energy, with the normalization at zero retained. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_source_primitive_cap {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    (∀ r : ℝ, min (max r 0 / ε) 1 = PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε r / ε) ∧
    (∫ r in (0 : ℝ)..s, min (max r 0 / ε) 1) = PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε s / ε ∧
    PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε s / ε =
      ((max s 0)^2 - (max (s-ε) 0)^2) / (2*ε) := by
  have hslope (r : ℝ) : min (max r 0 / ε) 1 = PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε r / ε := by
    unfold PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart
    calc
      min (max r 0 / ε) 1 = min (max r 0 / ε) (ε / ε) := by rw [div_self hε.ne']
      _ = min (max r 0) ε / ε := min_div_div_right hε.le (max r 0) ε
      _ = min ε (max r 0) / ε := by rw [min_comm]
  refine ⟨hslope, ?_, ?_⟩
  · calc
      (∫ r in (0 : ℝ)..s, min (max r 0 / ε) 1) =
          ∫ r in (0 : ℝ)..s, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε r / ε := by
            apply intervalIntegral.integral_congr
            intro r _
            exact hslope r
      _ = PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε s / ε := by
        rw [intervalIntegral.integral_div]
        rfl
  · by_cases hs : s ≤ ε
    · rw [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_eq_quadratic hε.le hs,
        max_eq_right (show s-ε ≤ 0 by linarith)]
      ring
    · have he : ε ≤ s := (lt_of_not_ge hs).le
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_eq_linear hε.le he,
        max_eq_left (hε.le.trans he), max_eq_left (show 0 ≤ s-ε by linarith)]
      ring

end Wiener.Resolutivity.Dirichlet
end


public section
noncomputable section
open Set Filter MeasureTheory Wiener.LocalEnergy.Weak Wiener.Analysis
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

private theorem positive_square_integrable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (u : Lp ℝ 2 μ) (a : ℝ) :
    Integrable (fun x => (1 / 2 : ℝ) * (max (u x-a) 0)^2) μ := by
  let c : Lp ℝ 2 μ := PParabolic.Analysis.Internal.Analysis.constantThreshold a
  let z : Lp ℝ 2 μ := Lp.posPart (u-c)
  have hi : Integrable (fun x => (1 / 2 : ℝ) * (z x)^2) μ :=
    (Lp.memLp z).integrable_sq.const_mul (1 / 2 : ℝ)
  apply hi.congr
  filter_upwards [Lp.coeFn_posPart (u-c), Lp.coeFn_sub u c,
    PParabolic.Analysis.Internal.Analysis.coeFn_constantThreshold (μ := μ) a] with x hp hs hc
  change (1 / 2 : ℝ) * (Lp.posPart (u-c) x)^2 = _
  rw [hp, hs, Pi.sub_apply]
  change (1 / 2 : ℝ) * (max (u x - (PParabolic.Analysis.Internal.Analysis.constantThreshold a : Lp ℝ 2 μ) x) 0)^2 = _
  rw [hc]

/-- The source primitive is the difference of the two positive-part energies,
including an arbitrary bounded spatial weight. -/
private theorem entropy_primitive_weighted_energy {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (u : Lp ℝ 2 μ)
    (ψ : α → ℝ) (hψ : MemLp ψ ∞ μ) {ε : ℝ} (hε : 0 < ε) :
    let H : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, min (max r 0 / ε) 1
    let E₀ : α → ℝ := fun x => (1 / 2 : ℝ) * (max (u x) 0)^2
    let Eε : α → ℝ := fun x => (1 / 2 : ℝ) * (max (u x-ε) 0)^2
    Integrable (fun x => H (u x)) μ ∧
      Integrable (fun x => ψ x * H (u x)) μ ∧
      Integrable (fun x => ψ x * E₀ x) μ ∧
      Integrable (fun x => ψ x * Eε x) μ ∧
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy u (PParabolic.Analysis.Internal.Analysis.constantThreshold (μ := μ) 0) -
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy u (PParabolic.Analysis.Internal.Analysis.constantThreshold (μ := μ) ε) =
        ε * ∫ x, H (u x) ∂μ ∧
      (∫ x, ψ x * H (u x) ∂μ) =
        ε⁻¹ * ((∫ x, ψ x * E₀ x ∂μ) - ∫ x, ψ x * Eε x ∂μ) := by
  dsimp only
  let H : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, min (max r 0 / ε) 1
  let E₀ : α → ℝ := fun x => (1 / 2 : ℝ) * (max (u x) 0)^2
  let Eε : α → ℝ := fun x => (1 / 2 : ℝ) * (max (u x-ε) 0)^2
  have h0 : Integrable E₀ μ := by
    simpa only [E₀, sub_zero] using positive_square_integrable u 0
  have he : Integrable Eε μ := positive_square_integrable u ε
  have hpoint (x : α) : H (u x) = ε⁻¹ * (E₀ x - Eε x) := by
    have hp := (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_source_primitive_cap hε (u x)).2
    dsimp only [H, E₀, Eε]
    rw [hp.1, hp.2]
    field_simp [ne_of_gt hε]
  have hHraw : Integrable (fun x => ε⁻¹ * (E₀ x-Eε x)) μ := by
    simpa only [Pi.sub_apply] using (h0.sub he).const_mul ε⁻¹
  have hH : Integrable (fun x => H (u x)) μ :=
    hHraw.congr (Eventually.of_forall fun x => (hpoint x).symm)
  have hHψ : Integrable (fun x => ψ x * H (u x)) μ := by
    change Integrable (ψ * (fun x => H (u x))) μ
    rw [mul_comm]
    exact hH.mul_of_top_left hψ
  have h0ψ : Integrable (fun x => ψ x * E₀ x) μ := by
    change Integrable (ψ * E₀) μ
    rw [mul_comm]
    exact h0.mul_of_top_left hψ
  have heψ : Integrable (fun x => ψ x * Eε x) μ := by
    change Integrable (ψ * Eε) μ
    rw [mul_comm]
    exact he.mul_of_top_left hψ
  refine ⟨hH, hHψ, h0ψ, heψ, ?_, ?_⟩
  · rw [PParabolic.Analysis.Internal.Analysis.positivePartEnergy_constantThreshold_eq_integral,
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy_constantThreshold_eq_integral]
    have hzero : (fun x => (1 / 2 : ℝ) * (max (u x - 0) 0)^2) = E₀ := by
      funext x
      simp only [E₀, sub_zero]
    rw [hzero, ← integral_sub h0 he, ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change E₀ x - Eε x = ε * H (u x)
      rw [hpoint x]
      field_simp [ne_of_gt hε]
  · calc
      (∫ x, ψ x * H (u x) ∂μ) =
          ∫ x, ε⁻¹ * (ψ x * E₀ x - ψ x * Eε x) ∂μ := by
            apply integral_congr_ae
            exact Eventually.of_forall fun x => by
              change ψ x * H (u x) = ε⁻¹ * (ψ x * E₀ x - ψ x * Eε x)
              rw [hpoint x]
              ring
      _ = ε⁻¹ * ((∫ x, ψ x * E₀ x ∂μ) - ∫ x, ψ x * Eε x ∂μ) := by
        rw [integral_const_mul, integral_sub h0ψ heψ]

end Wiener.Resolutivity.Dirichlet
end
