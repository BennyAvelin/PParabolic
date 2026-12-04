/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Nonlinear.Time.PrimitiveDifferentiability
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Nonlinear
end Wiener.LocalEnergy.Nonlinear
namespace Wiener.LocalEnergy.Nonlinear.Time
end Wiener.LocalEnergy.Nonlinear.Time

public section
noncomputable section
open Wiener Wiener.Evolution Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators NNReal
namespace Wiener.LocalEnergy.Nonlinear.Time

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy_frechet_remainder_and_path_continuity {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (J G H : ℝ → ℝ) (M : ℝ≥0)
    (hJ : ∀ s, HasDerivAt J (G s) s) (hG' : ∀ s, HasDerivAt G (H s) s)
    (hH0 : ∀ s, 0 ≤ H s) (hHM : ∀ s, |H s| ≤ (M:ℝ))
    (q : α → ℝ) (hq : Measurable q) (B : ℝ) (hB : 0 ≤ B)
    (hq0 : ∀ x, 0 ≤ q x) (hqb : ∀ x, q x ≤ B)
    (a b : ℝ) (u : C(Icc a b, Lp ℝ 2 μ)) :
    ∃ d : Lp ℝ 2 μ → (Lp ℝ 2 μ →L[ℝ] ℝ), Continuous d ∧
      Continuous (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy (μ := μ) q J) ∧
      (∀ h : Lp ℝ 2 μ, Integrable (fun x => q x * J (h x)) μ ∧
        MemLp (fun x => q x * G (h x)) 2 μ ∧
        HasFDerivAt (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q J) (d h) h) ∧
      (∀ h k, d h k = ∫ x, q x*G (h x)*k x ∂μ) ∧
      (∀ h k, |PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q J (h+k) -
        PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q J h-d h k| ≤
        (1/2:ℝ)*B*(M:ℝ)*‖k‖^2) ∧
      Continuous (fun t : Icc a b => PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q J (u t)) := by
  have hG : LipschitzWith M G := lipschitzWith_of_nnnorm_deriv_le
    (fun s => (hG' s).differentiableAt) (fun s => by
      rw [(hG' s).deriv]
      change ‖H s‖ ≤ (M:ℝ)
      simpa only [Real.norm_eq_abs] using hHM s)
  have hm : Monotone G := monotone_of_hasDerivAt_nonneg hG' hH0
  obtain ⟨d,hd,hc,hf,hi,hr⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy_frechet_and_remainder μ J G M hJ hG hm
      q hq B hB hq0 hqb
  exact ⟨d,hd,hc,hf,hi,hr,hc.comp u.continuous⟩


end Wiener.LocalEnergy.Nonlinear.Time
