/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EnergyBound
import PParabolic.Equation.Operator.Euler.Equation
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped ENNReal Topology ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The entropy slope has zero derivative throughout the inactive half-line,
including its corner at zero. -/
private theorem entropySlope_deriv_eq_zero_of_nonpos {ε r : ℝ} (hε : 0 < ε) (hr : r ≤ 0) :
    deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) r = 0 := by
  have hz : PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε r = 0 := by
    simp only [PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope, max_eq_right hr, zero_div, min_eq_left (by norm_num : (0 : ℝ) ≤ 1)]
  have hmin : IsLocalMin (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) r := by
    apply Eventually.of_forall
    intro s
    rw [hz]
    exact (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope_bounds hε s).1
  exact hmin.deriv_eq_zero

/-- The exact source entropy test gradient expands into the flux term and the
nonnegative power residual for every positive epsilon. -/
private theorem entropy_flux_gradient_expansion {n : ℕ} (p : PParabolic.Exponent)
    {ε : ℝ} (hε : 0 < ε) (u k φ : ℝ) (G P : PParabolic.HilbertVec n) :
    inner ℝ (PParabolic.Equation.pFlux p G)
      ((φ * deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (u-k)) • (if k < u then G else 0) +
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (u-k) • P) =
      φ * deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (u-k) * ‖G‖ ^ p.val +
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (u-k) * inner ℝ (PParabolic.Equation.pFlux p G) P := by
  have hself : inner ℝ (PParabolic.Equation.pFlux p G) G = ‖G‖ ^ p.val :=
    (real_inner_comm _ _).trans (PParabolic.Equation.Internal.inner_self_pFlux p G)
  by_cases hu : k < u
  · simp only [if_pos hu, inner_add_right, inner_smul_right, hself]
  · have hd : deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (u-k) = 0 :=
      entropySlope_deriv_eq_zero_of_nonpos hε (sub_nonpos.mpr (le_of_not_gt hu))
    simp only [if_neg hu, hd, mul_zero, zero_smul, zero_add, inner_smul_right, zero_mul]
/-- The same expansion for a physical gradient given by its source
coordinate formulas, including the original untruncated gradient. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropy_flux_expansion_of_coordinate_gradient {n : ℕ} (p : PParabolic.Exponent)
    {ε : ℝ} (hε : 0 < ε) (u k φ : ℝ) (G P H : PParabolic.HilbertVec n)
    (hH : ∀ i : Fin n, H i = φ * (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (u-k) *
      (if k < u then G i else 0)) + PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (u-k) * P i) :
    inner ℝ (PParabolic.Equation.pFlux p G) H = φ * deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (u-k) * ‖G‖ ^ p.val +
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (u-k) * inner ℝ (PParabolic.Equation.pFlux p G) P := by
  have he : H = (φ * deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε) (u-k)) • (if k < u then G else 0) +
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlope ε (u-k) • P := by
    apply PiLp.ext
    intro i
    rw [hH i]
    by_cases hi : k < u <;> simp only [hi, if_true, if_false, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] <;> ring
  rw [he]
  exact Wiener.Resolutivity.Dirichlet.entropy_flux_gradient_expansion p hε u k φ G P

end Wiener.Resolutivity.Dirichlet
