/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Degenerate.GradientBound
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser
namespace Wiener.LocalEnergy.Moser.Degenerate
end Wiener.LocalEnergy.Moser.Degenerate


/-! Polynomial epsilon dependence for the transformed gradient. -/

public section
noncomputable section

namespace Wiener.LocalEnergy.Moser.Degenerate

/-- A fixed p-dependent constant controls the transformed gradient, with the
entire epsilon dependence displayed as the polynomial factor (1+eps)^p. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.source_gradient_polynomial_bound {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    {eps v phi : ℝ} (heps : 0 < eps) (hv : 1 ≤ v)
    (hphi0 : 0 ≤ phi) (hphi1 : phi ≤ 1) (g h : PParabolic.HilbertVec n) :
    let alpha := p.val-1+eps
    let gamma := alpha/p.val
    let b := alpha/(1+eps)
    ‖(gamma*v^(gamma-1)*phi^b) • g + (b*v^gamma*phi^(b-1)) • h‖^p.val ≤
      ((2:ℝ)^(p.val-1)*p.val^p.val)*(1+eps)^p.val *
        (v^(eps-1)*‖g‖^p.val*phi^p.val + v^alpha*‖h‖^p.val) := by
  have hE : 0 < 1+eps := by linarith only [heps]
  have hE1 : 1 ≤ 1+eps := by linarith only [heps]
  have hgamma : (p.val-1+eps)/p.val ≤ 1+eps := by
    apply (div_le_iff₀ p.pos).mpr
    nlinarith only [hp, heps]
  have hb : (p.val-1+eps)/(1+eps) ≤ p.val := by
    apply (div_le_iff₀ hE).mpr
    nlinarith only [hp, heps]
  obtain ⟨_, hg0, hb1, _, _, _, _, _, _, _⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.source_exponent_parameters hp heps
  dsimp only at hg0 hb1 ⊢
  have hp1 : 1 ≤ p.val^p.val := Real.one_le_rpow p.one_lt.le p.pos.le
  have hEpow : 1 ≤ (1+eps)^p.val := Real.one_le_rpow hE1 p.pos.le
  have hgpow : ((p.val-1+eps)/p.val)^p.val ≤ p.val^p.val*(1+eps)^p.val :=
    (Real.rpow_le_rpow hg0.le hgamma p.pos.le).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg hE.le _) hp1)
  have hbpow : ((p.val-1+eps)/(1+eps))^p.val ≤ p.val^p.val*(1+eps)^p.val :=
    (Real.rpow_le_rpow (zero_le_one.trans hb1.le) hb p.pos.le).trans
      (le_mul_of_one_le_right (Real.rpow_nonneg p.pos.le _) hEpow)
  have hv0 : 0 ≤ v := zero_le_one.trans hv
  have hprincipal : 0 ≤ v^(eps-1)*‖g‖^p.val*phi^p.val :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hv0 _)
      (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg hphi0 _)
  have herror : 0 ≤ v^(p.val-1+eps)*‖h‖^p.val :=
    mul_nonneg (Real.rpow_nonneg hv0 _) (Real.rpow_nonneg (norm_nonneg _) _)
  calc
    _ ≤ (2:ℝ)^(p.val-1)*
        (((p.val-1+eps)/p.val)^p.val*v^(eps-1)*‖g‖^p.val*phi^p.val +
          ((p.val-1+eps)/(1+eps))^p.val*v^(p.val-1+eps)*‖h‖^p.val) :=
      PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.source_gradient_bound p hp heps hv hphi0 hphi1 g h
    _ = (2:ℝ)^(p.val-1)*
        (((p.val-1+eps)/p.val)^p.val*(v^(eps-1)*‖g‖^p.val*phi^p.val) +
          ((p.val-1+eps)/(1+eps))^p.val*(v^(p.val-1+eps)*‖h‖^p.val)) := by ring
    _ ≤ (2:ℝ)^(p.val-1)*
        ((p.val^p.val*(1+eps)^p.val)*(v^(eps-1)*‖g‖^p.val*phi^p.val) +
          (p.val^p.val*(1+eps)^p.val)*(v^(p.val-1+eps)*‖h‖^p.val)) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right hgpow hprincipal)
        (mul_le_mul_of_nonneg_right hbpow herror)) (Real.rpow_nonneg (by norm_num) _)
    _ = _ := by ring

end Wiener.LocalEnergy.Moser.Degenerate
