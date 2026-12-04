/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.Cubes
import PParabolic.Regularity.Continuity.DRPOS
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
open Classical

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_iteration_parameters {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) :
    ∃ eta delta epsilon b c lambda sigma : ℝ,
      0 < eta ∧ eta < 1 ∧ 0 < delta ∧ delta < 1 ∧
      0 < epsilon ∧ epsilon < 1 ∧ 1 < b ∧
      0 < c ∧ 0 < lambda ∧ lambda < 1 ∧
      c = (if 2 < p.val then b^(p.val-2)*eta^(2-p.val)*delta else delta) ∧
      lambda = (if 2 ≤ p.val then (1/2:ℝ) else 1-epsilon) ∧
      0 < sigma ∧ sigma ≤ 1/8 ∧
      2*(1-eta)^(2-p.val)*sigma^p.val ≤ 1-lambda ∧
      (∀ (y : PParabolic.Space n) (s M rho : ℝ), 0 < M → 0 < rho →
        ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
        ∀ (u : PParabolic.Space n × ℝ → ℝ),
          PParabolic.IsWeakSupersolution p U u →
          let T : ℝ := if 2 < p.val then
              b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val
            else if p.val = 2 then delta*rho^(2:ℝ)
            else delta*M^(2-p.val)*rho^p.val
          let lambda : ℝ := if 2 ≤ p.val then (1/2:ℝ) else 1-epsilon
          (∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} ×ˢ Ioo s (s+T)),
            0 ≤ u z) →
          closure {x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} ×ˢ Icc s (s+T) ⊆ U →
          Integrable (fun x : PParabolic.Space n => u (x,s))
            (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < rho}) →
          (∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧
            ∀ h : ℝ, 0 < h → h < d →
              (∫ t in Ioo s (s+h),
                ∫ x in {x : PParabolic.Space n | ∀ i, |x i-y i| < rho},
                  |u (x,t)-u (x,s)|) < e*h) →
          volume.real
              ({x : PParabolic.Space n | ∀ i, |x i-y i| < rho} ∩ {x | M ≤ u (x,s)}) ≥
            (1/2:ℝ)^(n+1) *
              (volume {x : PParabolic.Space n | ∀ i, |x i-y i| < rho}).toReal →
          ∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | ∀ i, |x i-y i| < 2*rho} ×ˢ
              Ioo (s+lambda*T) (s+T)),
            eta*M ≤ u z) := by
  have ha : 0 < (1/2:ℝ)^(n+1) := by positivity
  have ha1 : (1/2:ℝ)^(n+1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  obtain ⟨eta,delta,epsilon,b,heta,heta1,hdelta,hdelta1,hepsilon,hepsilon1,hb,hpos⟩ :=
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr_pos_intrinsic_expansion_of_positivity
      hn p ((1/2:ℝ)^(n+1)) ha ha1
  let c : ℝ := if 2 < p.val then b^(p.val-2)*eta^(2-p.val)*delta else delta
  let lambda : ℝ := if 2 ≤ p.val then (1/2:ℝ) else 1-epsilon
  have hc : 0 < c := by
    dsimp [c]
    split_ifs with h
    · exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by linarith : 0 < b) _)
        (Real.rpow_pos_of_pos heta _)) hdelta
    · exact hdelta
  have hlam : 0 < lambda ∧ lambda < 1 := by
    dsimp [lambda]
    split_ifs <;> constructor <;> linarith
  let A : ℝ := (1-lambda)/(2*(1-eta)^(2-p.val))
  have hq : 0 < 1-eta := by linarith
  have hA : 0 < A := by
    dsimp [A]
    exact div_pos (by linarith [hlam.2]) (by positivity)
  let sigma : ℝ := min (1/8) (A^(1/p.val))
  have hs : 0 < sigma := lt_min (by norm_num) (Real.rpow_pos_of_pos hA _)
  have hs8 : sigma ≤ 1/8 := min_le_left _ _
  have hpow : (A^(1/p.val))^p.val = A := by
    rw [← Real.rpow_mul hA.le]
    have hp : p.val ≠ 0 := ne_of_gt (by linarith [p.one_lt])
    rw [show 1/p.val*p.val = 1 by field_simp]
    simp
  have hsig : sigma^p.val ≤ A := by
    calc
      sigma^p.val ≤ (A^(1/p.val))^p.val :=
        Real.rpow_le_rpow hs.le (min_le_right _ _) (by linarith [p.one_lt])
      _ = A := hpow
  have hden : 0 < 2*(1-eta)^(2-p.val) := by positivity
  have hcond : 2*(1-eta)^(2-p.val)*sigma^p.val ≤ 1-lambda := by
    have hh := mul_le_mul_of_nonneg_left hsig hden.le
    have heq : 2*(1-eta)^(2-p.val)*A = 1-lambda := by dsimp [A]; field_simp
    linarith
  exact ⟨eta,delta,epsilon,b,c,lambda,sigma,heta,heta1,hdelta,hdelta1,
    hepsilon,hepsilon1,hb,hc,hlam.1,hlam.2,rfl,rfl,hs,hs8,hcond,hpos⟩
end Wiener.Resolutivity.Dirichlet
