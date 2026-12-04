/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Renormalized.Distribution
public import PParabolic.Regularity.Power.Extension
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Renormalized
end Wiener.LocalEnergy.Weak.Renormalized


/-! Literal power renormalization from the actual original source. This
constructs the admissible bounded-curvature convex extension internally. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.LocalEnergy.Weak.Renormalized

/-- The actual source power distribution inequality with an arbitrary compact
C1 joint cutoff. No power testing identity or nonlinear admissibility is an
input. The theorem supplies a source estimate used in subsequent Caccioppoli
inequalities. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.Renormalized.source_power_renormalized_distribution {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {b T M eps : ℝ}
    {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hD : IsOpen D) (hbT : b < T) (H : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T V G)
    (hr : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, V y ∈ Icc 1 M) (heps : 0 < eps)
    (q : PParabolic.Space n × ℝ → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ PParabolic.spaceTimeCylinder D b T) (hq0 : ∀ y, 0 ≤ q y) :
    let f : PParabolic.Space n × ℝ → ℝ := fun y =>
      -(V y ^ (1+eps)/(1+eps))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y +
        eps*q y*V y ^ (eps-1)*‖G y‖ ^ p.val +
        V y ^ eps*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q y)
    Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
      (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0 := by
  let R := max 1 M
  have hR : 1 ≤ R := le_max_left _ _
  have hrR : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, V y ∈ Icc 1 R :=
    hr.mono fun _ hy => ⟨hy.1,hy.2.trans (le_max_right _ _)⟩
  obtain ⟨J,N,A,hJ,hN,_,hconv,_,hA,hagree⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Power.exists_power_extension heps hR
  have hN0 : ∀ s ∈ Icc 1 R, 0 ≤ N s := by
    intro s hs
    rw [(hagree s hs).2.1]
    exact Real.rpow_nonneg (zero_le_one.trans hs.1) eps
  obtain ⟨hi,hineq⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.source_convex_renormalized_distribution_cylinder
    hD hbT H hrR q hq hcq hsq hq0 J N hJ hconv hN hA hN0
  have heq : PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.renormalizedIntegrand p J N V G q =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T]
      fun y => -(V y ^ (1+eps)/(1+eps))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q y +
        eps*q y*V y ^ (eps-1)*‖G y‖ ^ p.val +
        V y ^ eps*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q y) := by
    filter_upwards [hrR] with y hy
    obtain ⟨hJy,hNy,hNdy⟩ := hagree (V y) hy
    have hself : inner ℝ (PParabolic.Equation.pFlux p (G y)) (G y) = ‖G y‖ ^ p.val :=
      (real_inner_comm _ _).trans (PParabolic.Equation.Internal.inner_self_pFlux p (G y))
    simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.renormalizedIntegrand,PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient,hJy,hNy,hNdy,
      inner_add_right,inner_smul_right,hself]
    ring
  refine ⟨hi.congr heq,?_⟩
  rw [← integral_congr_ae heq]
  exact hineq

end Wiener.LocalEnergy.Weak.Renormalized
