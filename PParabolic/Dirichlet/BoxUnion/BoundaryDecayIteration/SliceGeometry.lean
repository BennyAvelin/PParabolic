/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.Orthant
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
namespace Wiener.Resolutivity.Dirichlet
open Set MeasureTheory Wiener
open scoped ENNReal

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_all_slice_donor_and_spatial_inclusion {n : ℕ}
    (x : PParabolic.Space n) (D : Set (PParabolic.Space n)) (u : PParabolic.Space n × ℝ → ℝ)
    (k eta sigma H₀ rho₀ rstar : ℝ) (sign : Fin n → ℝ)
    (hsigma : 0 < sigma) (hsigma1 : sigma ≤ 1)
    (hrho₀ : 0 < rho₀) (hrstar : 16*rho₀ < rstar)
    (hsign : ∀ i, sign i = -1 ∨ sign i = 1)
    (horth : ∀ y : PParabolic.Space n,
      (∀ i, 0 < sign i*(y i-x i) ∧ sign i*(y i-x i) < rstar) → y ∉ D) :
    ∀ j : ℕ,
      closure (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*(sigma^j*rho₀))) ⊆ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x rstar ∧
      ∀ t : ℝ, (1/2:ℝ)^(n+1) * (volume (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (sigma^j*rho₀))).toReal ≤
        volume.real (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (sigma^j*rho₀) ∩ {y |
          (1-eta)^j*H₀ ≤ (1-eta)^j*H₀-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k (y,t)}) := by
  intro j
  let r : ℝ := sigma^j*rho₀
  have hr : 0 < r := mul_pos (pow_pos hsigma j) hrho₀
  have hrle : r ≤ rho₀ := by
    dsimp [r]
    have hpow : sigma^j ≤ 1 := pow_le_one₀ hsigma.le hsigma1
    nlinarith [mul_le_mul_of_nonneg_right hpow hrho₀.le]
  have h16 : 16*r < rstar := by nlinarith
  have hrad : 0 < 16*r := by positivity
  have hball : PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*r) = Metric.ball x (16*r) := by
    ext y
    rw [PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube_iff, Metric.mem_ball, dist_pi_lt_iff hrad]
    simp only [Real.dist_eq]
  have hclosed : closure (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*r)) = Metric.closedBall x (16*r) := by
    rw [hball, closure_ball x (ne_of_gt hrad)]
  constructor
  · rw [hclosed]
    intro y hy
    have hdist := Metric.mem_closedBall.mp hy
    have hrstarpos : 0 < rstar := lt_trans hrad h16
    have hcoords := (dist_pi_lt_iff hrstarpos).mp (lt_of_le_of_lt hdist h16)
    apply (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube_iff x y rstar).2
    intro i
    simpa only [Real.dist_eq] using hcoords i
  · intro t
    exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_orthant_positive_donor x hr sign hsign D rstar (by linarith) horth u k ((1-eta)^j*H₀) t
end Wiener.Resolutivity.Dirichlet
