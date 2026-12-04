/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
public import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_rgu1_product_cut_q_cancel {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (q : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (v₀ v₁ z₀ z₁ : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (s : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T)
    (hcut₀ : (z₀ : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => if y.2 ∈ Set.Ioc (0 : ℝ) s.val then v₁ y-v₀ y else 0)
    (hcut₁ : (z₁ : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => if y.2 ∈ Set.Ioc (0 : ℝ) s.val then v₀ y-v₁ y else 0) :
    (∫ y, q y * z₀ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
      ∫ y, q y * z₁ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d = 0 := by
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μ := inferInstance
  have hqtop : MemLp (q : PParabolic.Space n × ℝ → ℝ) ∞ μ := by
    change MemLp (q : PParabolic.Space n × ℝ → ℝ) ∞
      ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    exact Lp.memLp q
  have hq : MemLp (q : PParabolic.Space n × ℝ → ℝ) p.dual.q μ :=
    hqtop.mono_exponent le_top
  have hi₀ : Integrable (fun y => q y * z₀ y) μ := hq.integrable_mul (Lp.memLp z₀)
  have hi₁ : Integrable (fun y => q y * z₁ y) μ := hq.integrable_mul (Lp.memLp z₁)
  have hpoint : (fun y => q y * z₀ y + q y * z₁ y) =ᵐ[μ] fun _ => 0 := by
    filter_upwards [hcut₀, hcut₁] with y h₀ h₁
    by_cases ht : y.2 ∈ Set.Ioc (0 : ℝ) s.val
    · have hz₀ : z₀ y = v₁ y - v₀ y := by simpa only [if_pos ht] using h₀
      have hz₁ : z₁ y = v₀ y - v₁ y := by simpa only [if_pos ht] using h₁
      rw [hz₀, hz₁]
      ring
    · simp only [if_neg ht] at h₀ h₁
      rw [h₀, h₁]
      ring
  calc
    _ = ∫ y, (q y * z₀ y + q y * z₁ y) ∂μ := (integral_add hi₀ hi₁).symm
    _ = ∫ _y, (0 : ℝ) ∂μ := integral_congr_ae hpoint
    _ = 0 := by simp

end Wiener.Resolutivity.Obstacle
end
