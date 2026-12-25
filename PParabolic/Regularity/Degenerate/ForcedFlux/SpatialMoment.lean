/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedFlux.SpatialInterpolation
public import PParabolic.Regularity.Degenerate.ForcedFlux.NormMoment
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
namespace Wiener.Necessity

/-- The exact source spatial moment interpolation for ALL p>2, with the
physical gradient and structural constant before the original domain/cap.
All moments remain ENNReal until genuine finiteness is established. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_forced_spatial_moment_constant (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)) (_ho : IsOpen D) (_hb : Bornology.IsBounded D)
      (K : ℝ) (u : PParabolic.FunctionSpaces.W10pFunction D p.q),
      (∀ᵐ x ∂volume.restrict D, 0 ≤ u x ∧ u x ≤ K) →
      (∫⁻ x, ‖u x‖ₑ^(p.val+p.val/(n:ℝ)) ∂volume.restrict D) ≤ (C:ℝ≥0∞)*
        (∫⁻ x, ‖u x‖ₑ ∂volume.restrict D)^(p.val/(n:ℝ))*
          (∫⁻ x, ‖PParabolic.HilbertVec.ofVec (u.grad x)‖ₑ^p.val ∂volume.restrict D) := by
  obtain ⟨C,hC,H⟩ := PParabolic.Regularity.Internal.Necessity.exists_forced_spatial_interpolation_constant n hn p hp
  refine ⟨C^p.val+1,by positivity,?_⟩
  intro D ho hb K u hrange
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
  let a := 1+1/(n:ℝ)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hu : AEStronglyMeasurable (fun x => u x) (volume.restrict D) :=
    u.toW1pFunction.memLp.aestronglyMeasurable
  have hgrad : AEStronglyMeasurable
      (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) (volume.restrict D) :=
    (MemLp.of_eval_piLp (fun i => u.gradMemLp i) :
      MemLp (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) p.q (volume.restrict D)).aestronglyMeasurable
  have hpow : (eLpNorm (fun x => (u x)^a) p.q (volume.restrict D))^p.val =
      ∫⁻ x, ‖u x‖ₑ^(p.val+p.val/(n:ℝ)) ∂volume.restrict D := by
    rw [PParabolic.Regularity.Internal.Necessity.eLpNorm_rpow_source_exponent
      _ _ _ (hu.aemeasurable.pow_const a).aestronglyMeasurable]
    apply lintegral_congr_ae
    filter_upwards [hrange] with x hx
    rw [Real.enorm_eq_ofReal (Real.rpow_nonneg hx.1 a),← ENNReal.ofReal_rpow_of_nonneg hx.1 ha,
      ← ENNReal.rpow_mul,Real.enorm_eq_ofReal hx.1]
    congr 1
    dsimp only [a]
    ring
  have Hr := ENNReal.rpow_le_rpow (H D ho hb K u hrange) p.pos.le
  rw [hpow,ENNReal.mul_rpow_of_nonneg _ _ p.pos.le,ENNReal.mul_rpow_of_nonneg _ _ p.pos.le,← ENNReal.rpow_mul,
    show (1/(n:ℝ))*p.val=p.val/(n:ℝ) by ring,
    eLpNorm_one_eq_lintegral_eNorm hu,
    PParabolic.Regularity.Internal.Necessity.eLpNorm_rpow_source_exponent _ _ _ hgrad] at Hr
  have hcoeff : (C:ℝ≥0∞)^p.val ≤ ((C^p.val+1:ℝ≥0):ℝ≥0∞) := by
    rw [← ENNReal.coe_rpow_of_nonneg C p.pos.le]
    exact_mod_cast (le_add_of_nonneg_right (zero_le_one : (0:ℝ≥0)≤1) : C^p.val ≤ C^p.val+1)
  exact Hr.trans (mul_le_mul' (mul_le_mul' hcoeff le_rfl) le_rfl)
end Wiener.Necessity
