/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.MixedGraphTruncation
import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergyLimit
import PParabolic.FunctionSpaces.TimeDependent.HPathJointRepresentatives
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle
private theorem c9_integrable_continuous_time_mul {T : ℝ} {f : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Integrable (fun t => f t * φ t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuousOn
  exact hf.mul_bdd (hφ.comp continuous_subtype_val).aestronglyMeasurable
    (Eventually.of_forall fun t => hC t.val ⟨t.property.1.le,t.property.2.le⟩)
private theorem c9_integrable_path_inner {n : ℕ} {D : Set (PParabolic.Space n)} {T : ℝ}
    (u : PParabolic.FunctionSpaces.Evolution.HPath D 0 T) (v : PParabolic.FunctionSpaces.ValueLp D) :
    Integrable (fun t => inner ℝ (u.interior t) v) (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
  have hi := (innerSL ℝ v).integrable_comp ((u.memLp_interior 1).integrable le_rfl)
  simpa only [innerSL_apply_apply,real_inner_comm] using hi
private theorem c9_integral_sub_weak {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (a b c d e f : α → ℝ)
    (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ) (hd : Integrable d μ)
    (he : e =ᵐ[μ] fun x => a x - b x) (hf : f =ᵐ[μ] fun x => c x - d x)
    (h1 : (∫ x, a x ∂μ) = -(∫ x, c x ∂μ))
    (h2 : (∫ x, b x ∂μ) = -(∫ x, d x ∂μ)) :
    (∫ x, e x ∂μ) = -(∫ x, f x ∂μ) := by
  rw [integral_congr_ae he, integral_congr_ae hf, integral_sub ha hb, integral_sub hc hd, h1,h2]
  ring

/-- Subtract two source weak derivative identities for their fixed H paths. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_weak_path_sub {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) {T : ℝ}
    (U W : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    (f g : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hg : MemLp g p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hU : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      (∫ t, f t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        -(∫ t, inner ℝ (U.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hW : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      (∫ t, g t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        -(∫ t, inner ℝ (W.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) :
    ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      (∫ t, (f t - g t) v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        -(∫ t, inner ℝ (U.interior t - W.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) *
          deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
  intro v φ hφ hc hs
  have hi₁ := Wiener.Resolutivity.Obstacle.c9_integrable_continuous_time_mul
    (Wiener.Resolutivity.Obstacle.c9_integrable_path_inner U (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)) (hφ.continuous_deriv (by norm_num))
  have hi₂ := Wiener.Resolutivity.Obstacle.c9_integrable_continuous_time_mul
    (Wiener.Resolutivity.Obstacle.c9_integrable_path_inner W (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)) (hφ.continuous_deriv (by norm_num))
  have hj₁ := Wiener.Resolutivity.Obstacle.c9_integrable_continuous_time_mul
    (PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hf (memLp_const v)) hφ.continuous
  have hj₂ := Wiener.Resolutivity.Obstacle.c9_integrable_continuous_time_mul
    (PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hg (memLp_const v)) hφ.continuous
  apply @Wiener.Resolutivity.Obstacle.c9_integral_sub_weak (PParabolic.FunctionSpaces.Evolution.Time 0 T) _ (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)
    (fun t => f t v * φ t.val) (fun t => g t v * φ t.val)
    (fun t => inner ℝ (U.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val)
    (fun t => inner ℝ (W.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val)
    (fun t => (f t - g t) v * φ t.val)
    (fun t => inner ℝ (U.interior t - W.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val)
    hj₁ hj₂ hi₁ hi₂
  · exact Filter.Eventually.of_forall (fun t => by simp only [sub_apply,sub_mul])
  · exact Filter.Eventually.of_forall (fun t => by simp only [inner_sub_left,sub_mul])
  · exact hU v φ hφ hc hs
  · exact hW v φ hφ hc hs

end Wiener.Resolutivity.Obstacle
end
