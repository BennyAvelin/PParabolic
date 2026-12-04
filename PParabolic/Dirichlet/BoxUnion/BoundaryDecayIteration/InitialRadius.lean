/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.Cubes
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
namespace Wiener.Resolutivity.Dirichlet
open Set MeasureTheory Wiener

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_choose_initial_radius {n : ℕ} (x₀ : PParabolic.Space n) (t₀ R rstar H₀ c p : ℝ)
    (hR : 0 < R) (hrstar : 0 < rstar) (hH₀ : 0 < H₀) (hc : 0 < c)
    (hp : 1 < p) :
    ∃ rho₀ : ℝ, 0 < rho₀ ∧ 16*rho₀ < rstar ∧
      let T₀ : ℝ := c*H₀^(2-p)*rho₀^p
      T₀ = c*H₀^(2-p)*rho₀^p ∧
      closure (PParabolic.spaceTimeCylinder
        {x : PParabolic.Space n | ∀ i, |x i-x₀ i| < 16*rho₀} (t₀-2*T₀) t₀) ⊆
        PParabolic.spaceTimeCylinder (Metric.ball x₀ R) (t₀-R) (t₀+R) := by
  let C : ℝ := c*H₀^(2-p)
  have hC : 0 < C := mul_pos hc (Real.rpow_pos_of_pos hH₀ _)
  let A : ℝ := R/(4*C)
  have hA : 0 < A := div_pos hR (by positivity)
  let rho : ℝ := min (R/32) (min (rstar/32) (A^(1/p)))
  have hr : 0 < rho := by dsimp [rho]; positivity
  have hRbound : rho ≤ R/32 := min_le_left _ _
  have hsbound : rho ≤ rstar/32 := (min_le_right _ _).trans (min_le_left _ _)
  have hatop : rho ≤ A^(1/p) := (min_le_right _ _).trans (min_le_right _ _)
  have hpow : (A^(1/p))^p = A := by
    rw [← Real.rpow_mul hA.le]
    have hp0 : p ≠ 0 := by linarith
    rw [show 1/p*p = 1 by field_simp]
    simp
  have hclock : C*rho^p ≤ R/4 := by
    have hh := Real.rpow_le_rpow hr.le hatop (by linarith : 0 ≤ p)
    rw [hpow] at hh
    calc
      C*rho^p ≤ C*A := mul_le_mul_of_nonneg_left hh hC.le
      _ = R/4 := by dsimp [A]; field_simp
  have hsp : 16*rho < R ∧ 16*rho < rstar := by constructor <;> nlinarith
  have htime : 0 < C*rho^p := mul_pos hC (Real.rpow_pos_of_pos hr _)
  have hrad : 0 < 16*rho := by positivity
  have hset : {x : PParabolic.Space n | ∀ i, |x i-x₀ i| < 16*rho} = Metric.ball x₀ (16*rho) := by
    ext y
    simp only [Metric.mem_ball, dist_pi_lt_iff hrad, Real.dist_eq, mem_ofPred_eq]
  refine ⟨rho,hr,hsp.2,rfl,?_⟩
  rw [PParabolic.spaceTimeCylinder, closure_prod_eq, hset,
    closure_ball x₀ (ne_of_gt hrad), closure_Ioo (by nlinarith [htime] : t₀-2*(C*rho^p) ≠ t₀)]
  rintro ⟨x,t⟩ ⟨hx,ht⟩
  refine ⟨Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) hsp.1), ?_⟩
  constructor <;> nlinarith [ht.1,ht.2]

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_initial_bound_transfer {n : ℕ} (Q₀ Q : Set (PParabolic.Space n × ℝ))
    (v : PParabolic.Space n × ℝ → ℝ) (M k : ℝ) (hM : 0 ≤ M) (hsub : Q₀ ⊆ Q)
    (hbound : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict Q, v z ≤ M+|k|) :
    ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict Q₀, v z ≤ 2*M+|k|+1 := by
  filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hbound] with z hz
  linarith
end Wiener.Resolutivity.Dirichlet
