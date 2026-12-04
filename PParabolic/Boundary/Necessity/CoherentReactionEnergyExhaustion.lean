/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.CoherentEnergyExhaustion
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Wiener Wiener.LocalEnergy.Weak
open scoped ENNReal
namespace Wiener.Necessity

/-- A finite-horizon energy estimate with the actual nonnegative reaction
passes to the entire continuation cylinder with that same reaction mass. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.coherent_energy_reaction_all_horizons {n : ℕ} (p : PParabolic.Exponent)
    (R b a : ℝ) (ha : 0 ≤ a)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall R ×ˢ Ioi b) u G)
    (hf : Integrable f (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)))
    (hf0 : ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b), 0 ≤ f z)
    (hbound : ∀ T : ℝ, b < T → ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.euclideanBall R ×ˢ Ioo b T) u H ∧
      Integrable (fun y => ‖H y‖ ^ p.val) (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) ∧
      (∫ y in PParabolic.euclideanBall R ×ˢ Ioo b T, ‖H y‖ ^ p.val) ≤
        a * (∫ y in PParabolic.euclideanBall R ×ˢ Ioo b T, f y)) :
    Integrable (fun y => ‖G y‖ ^ p.val) (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ∧
    (∫ y in PParabolic.euclideanBall R ×ˢ Ioi b, ‖G y‖ ^ p.val) ≤
      a * (∫ y in PParabolic.euclideanBall R ×ˢ Ioi b, f y) := by
  have hmono (T : ℝ) :
      (∫ y in PParabolic.euclideanBall R ×ˢ Ioo b T, f y) ≤
        (∫ y in PParabolic.euclideanBall R ×ˢ Ioi b, f y) := by
    let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall R ×ˢ Ioi b
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall R ×ˢ Ioo b T
    have hQΩ : Q ⊆ Ω := fun _ hz => ⟨hz.1,hz.2.1⟩
    have hQm : MeasurableSet Q := (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet.prod measurableSet_Ioo
    have hr : (volume.restrict Ω).restrict Q = volume.restrict Q := by
      rw [Measure.restrict_restrict hQm, inter_eq_self_of_subset_left hQΩ]
    have hf0' : 0 ≤ᵐ[(volume.restrict Ω).restrict univ] f := by
      rw [Measure.restrict_univ]
      exact hf0
    have h' := setIntegral_mono_set (s := Q) (t := univ) hf.integrableOn hf0' (Filter.Eventually.of_forall (fun _ _ => trivial))
    rw [hr, Measure.restrict_univ] at h'
    exact h'
  have h := PParabolic.Capacity.Internal.Necessity.coherent_energy_all_horizons p R b
    (a * ∫ y in PParabolic.euclideanBall R ×ˢ Ioi b, f y) u G hu (by
      intro T hT
      obtain ⟨H,hH,hHi,hHE⟩ := hbound T hT
      exact ⟨H,hH,hHi,hHE.trans (mul_le_mul_of_nonneg_left (hmono T) ha)⟩)
  exact ⟨h.2.1,h.2.2⟩
end Wiener.Necessity
