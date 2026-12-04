/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Euclidean
public import PParabolic.Regularity.Degenerate.ReplacementFlux.HolderRoots
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.Necessity

/-- Holder on the ACTUAL band measure. Genuine p-energy membership derives
(p-1)-flux membership, including zero gradients and empty bands. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.integral_gradient_flux_le_energy_measure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {n : ℕ} (p : PParabolic.Exponent)
    (g : α → PParabolic.HilbertVec n)
    (hi : Integrable (fun y => ‖g y‖^p.val) μ) :
    Integrable (fun y => ‖g y‖^(p.val-1)) μ ∧
    (∫ y, ‖g y‖^(p.val-1) ∂μ) ≤
      (∫ y, ‖g y‖^p.val ∂μ)^((p.val-1)/p.val)*(μ.real univ)^(1/p.val) := by
  obtain ⟨hroot,H⟩ := PParabolic.Regularity.Internal.Necessity.integral_holder_roots μ p
    (integrable_const (1:ℝ)) hi (ae_of_all _ (fun _ => zero_le_one))
    (ae_of_all _ (fun y => Real.rpow_nonneg (norm_nonneg (g y)) p.val))
  have hq : p.val*(1/p.conjugate)=p.val-1 := by
    dsimp only [PParabolic.Exponent.conjugate]
    field_simp [p.pos.ne',(sub_pos.mpr p.one_lt).ne']
  have hq' : 1/p.conjugate=(p.val-1)/p.val := by
    dsimp only [PParabolic.Exponent.conjugate]
    field_simp [p.pos.ne',(sub_pos.mpr p.one_lt).ne']
  have he : (fun y => (1:ℝ)^(1/p.val)*(‖g y‖^p.val)^(1/p.conjugate)) = (fun y => ‖g y‖^(p.val-1)) := by
    funext y
    rw [Real.one_rpow,one_mul,← Real.rpow_mul (norm_nonneg (g y)),hq]
  rw [he] at hroot H
  refine ⟨hroot,H.trans_eq ?_⟩
  rw [integral_const,smul_eq_mul,mul_one,hq',mul_comm]
end Wiener.Necessity
