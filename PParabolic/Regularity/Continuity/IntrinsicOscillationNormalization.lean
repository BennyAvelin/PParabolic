/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.DRPOS
import PParabolic.Regularity.Continuity.TranslatedEnergyTrace
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Regularity
end Wiener.Resolutivity.Regularity


public section
noncomputable section

namespace Wiener.Resolutivity.Regularity

open Wiener
open Set MeasureTheory Filter
open scoped ENNReal Topology

/-- Select the intrinsic constants before the solution and cylinder data, and
identify the half-height time scale. -/
private theorem dr9_step1_claim1 {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) :
    ∃ eta delta epsilon b c lambda K beta vartheta : ℝ,
      0 < eta ∧ eta < 1 ∧ 0 < delta ∧ delta < 1 ∧
      0 < epsilon ∧ epsilon < 1 ∧ 1 < b ∧ 0 < c ∧
      0 < lambda ∧ lambda < 1 ∧ 0 < K ∧
      0 < beta ∧ beta < 1 ∧ 0 < vartheta ∧ vartheta < 1 ∧
      c = (if 2 < p.val then
        b^(p.val-2) * eta^(2-p.val) * delta else delta) ∧
      (∀ M r : ℝ, 0 < M → 0 < r →
        (if 2 < p.val then
          b^(p.val-2)*(eta*M)^(2-p.val)*delta*r^p.val
         else if p.val = 2 then delta*r^(2:ℝ)
         else delta*M^(2-p.val)*r^p.val) =
          c*M^(2-p.val)*r^p.val) ∧
      lambda = (if 2 ≤ p.val then (1/2 : ℝ) else 1-epsilon) ∧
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
          closure {x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} ×ˢ
            Icc s (s+T) ⊆ U →
          Integrable (fun x : PParabolic.Space n => u (x,s))
            (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < rho}) →
          (∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧
            ∀ h : ℝ, 0 < h → h < d →
              (∫ t in Ioo s (s+h),
                ∫ x in {x : PParabolic.Space n | ∀ i, |x i-y i| < rho},
                  |u (x,t)-u (x,s)|) < e*h) →
          volume.real
              ({x : PParabolic.Space n | ∀ i, |x i-y i| < rho} ∩ {x | M ≤ u (x,s)}) ≥
            (1/2 : ℝ) *
              (volume {x : PParabolic.Space n | ∀ i, |x i-y i| < rho}).toReal →
          ∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | ∀ i, |x i-y i| < 2*rho} ×ˢ
              Ioo (s+lambda*T) (s+T)),
            eta*M ≤ u z) ∧
      K = 2*c*4^(p.val-2) ∧ beta = (1-lambda)/2 ∧
      vartheta = 1-eta/4 ∧
      ∀ omega r : ℝ, 0 < omega → 0 < r →
        let M : ℝ := omega/4
        let H : ℝ := K*omega^(2-p.val)*r^p.val
        let T : ℝ := c*M^(2-p.val)*r^p.val
        T = H/2 := by
  obtain ⟨eta,delta,epsilon,b,heta,heta1,hdelta,hdelta1,
      hepsilon,hepsilon1,hb,hpos⟩ :=
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr_pos_intrinsic_expansion_of_positivity hn p (1/2 : ℝ)
      (by norm_num) (by norm_num)
  let c : ℝ := if 2 < p.val then
    b^(p.val-2) * eta^(2-p.val) * delta else delta
  let lambda : ℝ := if 2 ≤ p.val then (1/2 : ℝ) else 1-epsilon
  let K : ℝ := 2*c*4^(p.val-2)
  let beta : ℝ := (1-lambda)/2
  let vartheta : ℝ := 1-eta/4
  have hc : 0 < c := by
    dsimp [c]
    split_ifs with hp
    · positivity
    · exact hdelta
  have hlambda0 : 0 < lambda := by
    dsimp [lambda]
    split_ifs with hp
    · norm_num
    · linarith
  have hlambda1 : lambda < 1 := by
    dsimp [lambda]
    split_ifs with hp
    · norm_num
    · linarith
  have hK : 0 < K := by
    dsimp [K]
    positivity
  have hbeta0 : 0 < beta := by
    dsimp [beta]
    linarith
  have hbeta1 : beta < 1 := by
    dsimp [beta]
    linarith
  have hvartheta0 : 0 < vartheta := by
    dsimp [vartheta]
    nlinarith
  have hvartheta1 : vartheta < 1 := by
    dsimp [vartheta]
    nlinarith
  have hpow4 (omega : ℝ) (homega : 0 < omega) :
      (omega/4)^(2-p.val) = omega^(2-p.val)*4^(p.val-2) := by
    have hfour : (4 : ℝ)^(2-p.val) = (4^(p.val-2))⁻¹ := by
      rw [show 2-p.val = -(p.val-2) by ring,
        Real.rpow_neg (by norm_num : 0 ≤ (4 : ℝ))]
    rw [Real.div_rpow (le_of_lt homega) (by norm_num : (0 : ℝ) ≤ 4), hfour,
      div_eq_mul_inv, inv_inv]
  refine ⟨eta,delta,epsilon,b,c,lambda,K,beta,vartheta,
    heta,heta1,hdelta,hdelta1,hepsilon,hepsilon1,hb,hc,
    hlambda0,hlambda1,hK,hbeta0,hbeta1,hvartheta0,hvartheta1,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rfl
  · intro M r hM hr
    by_cases hp : 2 < p.val
    · simp only [if_pos hp]
      simp only [c, if_pos hp]
      rw [Real.mul_rpow (le_of_lt heta) (le_of_lt hM)]
      ring
    · by_cases hpEq : p.val = 2
      · simp [hpEq, c]
      · simp [hp, hpEq, c]
  · rfl
  · exact hpos
  · rfl
  · rfl
  · rfl
  · intro omega r homega hr
    change c*(omega/4)^(2-p.val)*r^p.val =
      (K*omega^(2-p.val)*r^p.val)/2
    rw [hpow4 omega homega]
    dsimp [K]
    ring

/-- The estimate with the same fixed constants. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr9_step1 {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) :
    ∃ eta delta epsilon b c lambda K beta vartheta : ℝ,
      0 < eta ∧ eta < 1 ∧ 0 < delta ∧ delta < 1 ∧
      0 < epsilon ∧ epsilon < 1 ∧ 1 < b ∧ 0 < c ∧
      0 < lambda ∧ lambda < 1 ∧ 0 < K ∧
      0 < beta ∧ beta < 1 ∧ 0 < vartheta ∧ vartheta < 1 ∧
      c = (if 2 < p.val then
        b^(p.val-2) * eta^(2-p.val) * delta else delta) ∧
      (∀ M r : ℝ, 0 < M → 0 < r →
        (if 2 < p.val then
          b^(p.val-2)*(eta*M)^(2-p.val)*delta*r^p.val
         else if p.val = 2 then delta*r^(2:ℝ)
         else delta*M^(2-p.val)*r^p.val) =
          c*M^(2-p.val)*r^p.val) ∧
      lambda = (if 2 ≤ p.val then (1/2 : ℝ) else 1-epsilon) ∧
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
          closure {x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} ×ˢ
            Icc s (s+T) ⊆ U →
          Integrable (fun x : PParabolic.Space n => u (x,s))
            (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < rho}) →
          (∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧
            ∀ h : ℝ, 0 < h → h < d →
              (∫ t in Ioo s (s+h),
                ∫ x in {x : PParabolic.Space n | ∀ i, |x i-y i| < rho},
                  |u (x,t)-u (x,s)|) < e*h) →
          volume.real
              ({x : PParabolic.Space n | ∀ i, |x i-y i| < rho} ∩ {x | M ≤ u (x,s)}) ≥
            (1/2 : ℝ) *
              (volume {x : PParabolic.Space n | ∀ i, |x i-y i| < rho}).toReal →
          ∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | ∀ i, |x i-y i| < 2*rho} ×ˢ
              Ioo (s+lambda*T) (s+T)),
            eta*M ≤ u z) ∧
      K = 2*c*4^(p.val-2) ∧ beta = (1-lambda)/2 ∧
      vartheta = 1-eta/4 ∧
      ∀ omega r : ℝ, 0 < omega → 0 < r →
        let M : ℝ := omega/4
        let H : ℝ := K*omega^(2-p.val)*r^p.val
        let T : ℝ := c*M^(2-p.val)*r^p.val
        T = H/2 := by
  exact Wiener.Resolutivity.Regularity.dr9_step1_claim1 hn p

end Wiener.Resolutivity.Regularity
