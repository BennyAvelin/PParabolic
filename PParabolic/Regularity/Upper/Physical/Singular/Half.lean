/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Upper.Physical.Singular.Transport
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Upper
end Wiener.LocalEnergy.Upper
namespace Wiener.LocalEnergy.Upper.Physical
end Wiener.LocalEnergy.Upper.Physical
namespace Wiener.LocalEnergy.Upper.Physical.Singular
end Wiener.LocalEnergy.Upper.Physical.Singular


/-! Bounded physical singular smoothing on the half-radius terminal ball. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Upper.Physical.Singular
open Scaling

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Physical.Singular.exists_half_smoothing_constant
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hpHigh : p.val < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x0 : PParabolic.Space n) (t0 R T : ℝ)
      (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (M : ℝ) (u0 : PParabolic.Space n → ℝ),
      0 < R → 0 < T →
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) t0 (t0+T) u g →
      0 ≤ M →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) t0 (t0+T), |u y| ≤ M) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) t0 (t0+T), 0 ≤ u y) →
      Integrable u0 (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)) →
      Tendsto (fun t => eLpNorm (fun x => u (x,t)-u0 x) 1
        (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter t0 (t0+T)) (𝓝 0) →
      ContinuousOn u (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R ×ˢ Ioc t0 (t0+T)) →
      ∀ x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*(1/2)), u (x,t0+T) ≤
        C*(T^(-(n:ℝ)/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)*
          (∫ z in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R, u0 z)^(p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)+
          (T/R^p.val)^(1/(2-p.val))) := by
  obtain ⟨C,hC,hunit⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Singular.exists_initial_mass_smoothing_terminal_constant
    n hn p hpLow hpHigh
  refine ⟨C,hC,?_⟩
  intro x0 t0 R T u g M u0 hR hT h hM hb hnn hi ht hc x hx
  let K := PParabolic.Equation.Internal.LocalEnergy.Scaling.singularAmplitude p.val R T
  have hK : 0 < K := PParabolic.Equation.Internal.LocalEnergy.Scaling.singularAmplitude_pos hR hT
  have hv := PParabolic.Equation.Internal.LocalEnergy.Scaling.singular_normalization hpHigh x0 t0 hR hT h
  have hvb : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 1) 0 1,
      |PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T K u y| ≤ K⁻¹*M := by
    filter_upwards [PParabolic.Regularity.Internal.LocalEnergy.Upper.Physical.Singular.ae_scaled_ball x0 t0 hR hT _ hb] with y hy
    change |K⁻¹*u (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R T y)| ≤ _
    rw [abs_mul, abs_of_pos (inv_pos.mpr hK)]
    exact mul_le_mul_of_nonneg_left hy (inv_pos.mpr hK).le
  have hvn : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 1) 0 1,
      0 ≤ PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T K u y := by
    filter_upwards [PParabolic.Regularity.Internal.LocalEnergy.Upper.Physical.Singular.ae_scaled_ball x0 t0 hR hT _ hnn] with y hy
    exact mul_nonneg (inv_pos.mpr hK).le hy
  have hvi := PParabolic.Regularity.Internal.LocalEnergy.Upper.Physical.Singular.integrable_scaled_trace x0 hR K hi
  have hvt := PParabolic.Equation.Internal.LocalEnergy.Scaling.initial_trace_scaled_ball x0 t0 hR hT K u u0 ht
  have hvc := PParabolic.Regularity.Internal.LocalEnergy.Upper.Physical.Singular.continuousOn_scaled_ball x0 t0 hR hT K hc
  let y := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph x0 hR).symm x
  have hyx : PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R y = x := (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph x0 hR).apply_symm_apply x
  have hy : y ∈ PParabolic.euclideanBall (1/2) := by
    rw [← PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball x0 hR]
    change PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R y ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*(1/2))
    rw [hyx]
    exact hx
  have he := hunit (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T K u)
    (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient x0 t0 R T K g) (K⁻¹*M)
    (fun z => K⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R z)) hv
    (mul_nonneg (inv_pos.mpr hK).le hM) hvb hvn hvi hvt hvc y hy
  have hA : 0 ≤ ∫ z in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R, u0 z :=
    integral_nonneg_of_ae (PParabolic.Regularity.Internal.LocalEnergy.Upper.Physical.Singular.initial_trace_nonneg hpHigh x0 t0 hR hT h hb hnn hi ht)
  calc
    u (x,t0+T) = K*PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T K u (y,1) := by
      change u (x,t0+T) = K*(K⁻¹*u (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R y,t0+T*1))
      rw [hyx, mul_one, ← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul]
    _ ≤ K*(C*((∫ z in PParabolic.euclideanBall 1, K⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R z))^
        (p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)+1)) := mul_le_mul_of_nonneg_left he hK.le
    _ = C*(K*((K⁻¹*(R^n)⁻¹*(∫ z in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R, u0 z))^
        (p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val))+K) := by
      rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.initial_mass_affine x0 hR]
      ring
    _ = _ := by
      rw [PParabolic.Regularity.Internal.LocalEnergy.Upper.Physical.Singular.mass_scaling_identity n hpHigh (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.lambda_pos hpLow) hR hT hA]
      rfl


end Wiener.LocalEnergy.Upper.Physical.Singular
