/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Degenerate.Exponents
public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Exponent
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser
namespace Wiener.LocalEnergy.Moser.Degenerate
end Wiener.LocalEnergy.Moser.Degenerate


/-! Physical gradient bound for the nonlinear Sobolev input. -/

public section
noncomputable section

namespace Wiener.LocalEnergy.Moser.Degenerate

private theorem norm_weighted_power {n : ℕ} {k v phi : ℝ}
    (hk : 0 ≤ k) (hv : 0 ≤ v) (hphi : 0 ≤ phi)
    (a b p : ℝ) (g : PParabolic.HilbertVec n) :
    ‖(k*v^a*phi^b) • g‖^p =
      k^p*v^(a*p)*phi^(b*p)*‖g‖^p := by
  have hva : 0 ≤ v^a := Real.rpow_nonneg hv _
  have hpb : 0 ≤ phi^b := Real.rpow_nonneg hphi _
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (mul_nonneg hk hva) hpb),
    Real.mul_rpow (mul_nonneg (mul_nonneg hk hva) hpb) (norm_nonneg g),
    Real.mul_rpow (mul_nonneg hk hva) hpb, Real.mul_rpow hk hva,
    ← Real.rpow_mul hv, ← Real.rpow_mul hphi]

/-- The exact source chain/product gradient is bounded by the Caccioppoli
principal integrand and the unweighted cutoff error. This includes phi=0. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.source_gradient_bound {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    {eps v phi : ℝ} (heps : 0 < eps) (hv : 1 ≤ v)
    (hphi0 : 0 ≤ phi) (hphi1 : phi ≤ 1) (g h : PParabolic.HilbertVec n) :
    let alpha := p.val-1+eps
    let gamma := alpha/p.val
    let b := alpha/(1+eps)
    ‖(gamma*v^(gamma-1)*phi^b) • g +
      (b*v^gamma*phi^(b-1)) • h‖^p.val ≤
      (2:ℝ)^(p.val-1) *
        (gamma^p.val*v^(eps-1)*‖g‖^p.val*phi^p.val +
          b^p.val*v^alpha*‖h‖^p.val) := by
  obtain ⟨_, hg, hb, _, _, hgp, hgm, _, _, hbp⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.source_exponent_parameters hp heps
  dsimp only at hg hb hgp hgm hbp ⊢
  let gamma := (p.val-1+eps)/p.val
  let b := (p.val-1+eps)/(1+eps)
  let A := (gamma*v^(gamma-1)*phi^b) • g
  let B := (b*v^gamma*phi^(b-1)) • h
  have hv0 : 0 ≤ v := zero_le_one.trans hv
  have hA : ‖A‖^p.val ≤ gamma^p.val*v^(eps-1)*‖g‖^p.val*phi^p.val := by
    change ‖(gamma*v^(gamma-1)*phi^b) • g‖^p.val ≤ _
    rw [Wiener.LocalEnergy.Moser.Degenerate.norm_weighted_power hg.le hv0 hphi0, hgm]
    have hpow := Real.rpow_le_rpow_of_exponent_ge' hphi0 hphi1 p.pos.le hbp
    calc
      _ = (gamma^p.val*v^(eps-1)*‖g‖^p.val)*phi^(b*p.val) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hB : ‖B‖^p.val ≤ b^p.val*v^(p.val-1+eps)*‖h‖^p.val := by
    change ‖(b*v^gamma*phi^(b-1)) • h‖^p.val ≤ _
    rw [Wiener.LocalEnergy.Moser.Degenerate.norm_weighted_power (zero_le_one.trans hb.le) hv0 hphi0, hgp]
    have hpow := Real.rpow_le_one hphi0 hphi1
      (mul_nonneg (sub_nonneg.mpr hb.le) p.pos.le)
    calc
      _ = (b^p.val*v^(p.val-1+eps)*‖h‖^p.val)*phi^((b-1)*p.val) := by ring
      _ ≤ (b^p.val*v^(p.val-1+eps)*‖h‖^p.val)*1 :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := mul_one _
  have hadd : (‖A‖+‖B‖)^p.val ≤
      (2:ℝ)^(p.val-1)*(‖A‖^p.val+‖B‖^p.val) := by
    exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow ‖A‖₊ ‖B‖₊ p.one_lt.le
  exact (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le A B) p.pos.le).trans
    (hadd.trans (mul_le_mul_of_nonneg_left (add_le_add hA hB)
      (Real.rpow_nonneg (by norm_num) _)))

end Wiener.LocalEnergy.Moser.Degenerate
