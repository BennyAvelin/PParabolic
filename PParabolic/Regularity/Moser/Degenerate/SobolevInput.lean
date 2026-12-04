/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Degenerate.EnergySummary
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser
namespace Wiener.LocalEnergy.Moser.Degenerate
end Wiener.LocalEnergy.Moser.Degenerate


/-! Raw original energy data produce actual W10p slices and exact time moments. -/

public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal

namespace Wiener.LocalEnergy.Moser.Degenerate

/-- Actual source W10p witnesses, with the literal value and physical gradient,
for direct use by the quantitative parabolic Sobolev theorem. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.localizedPower_w10_slices {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) {D U : Set (PParabolic.Space n)} {t0 T a c M eps : ℝ}
    {v phi : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D t0 T v g)
    (hU : IsOpen U) (hUc : IsCompact (closure U)) (hUD : closure U ⊆ D)
    (hta : t0 < a) (hac : a < c) (hcT : c < T) (heps : 0 < eps)
    (hrange : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D t0 T, 1 ≤ v y ∧ v y ≤ M)
    (hphi : ContDiffOn ℝ (⊤ : ℕ∞) phi (univ ×ˢ Ioo a c))
    (hsphi : ∀ t ∈ Ioo a c, tsupport (fun x => phi (x,t)) ⊆ U)
    (hphi0 : ∀ x t, t ∈ Ioo a c → 0 ≤ phi (x,t)) :
    ∀ᵐ t ∂volume.restrict (Ioo a c), ∃ u : PParabolic.FunctionSpaces.W10pFunction U p.q,
      (fun x => PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.localizedPower p.val eps v phi (x,t)) =ᵐ[volume.restrict U] u.toFun ∧
      (fun x => PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.localizedGradient p.val eps v g phi (x,t)) =ᵐ[volume.restrict U]
        (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) := by
  obtain ⟨_, hg, hb, _, _, _, _, _, _, _⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.source_exponent_parameters hp heps
  let b : PParabolic.Exponent := ⟨(p.val-1+eps)/(1+eps), hb⟩
  have hs := PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.source_localized_power_slices hn p b h hU hUc hUD hta hac hcT hg hrange
    hphi hsphi hphi0
  filter_upwards [hs] with t ht
  obtain ⟨w, hwv, hwg⟩ := ht
  obtain ⟨u, huv, hug⟩ := w.toClass.property
  refine ⟨u, ?_, ?_⟩
  · exact hwv.symm.trans huv
  · exact hwg.symm.trans hug

/-- Extended norm power of the nonlinear input is exactly the source time
moment, including cutoff zeros. -/
private theorem localizedPower_time_enorm {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    {eps : ℝ} (heps : 0 < eps) (v phi : PParabolic.Space n × ℝ → ℝ) (y : PParabolic.Space n × ℝ)
    (hv : 1 ≤ v y) (hphi : 0 ≤ phi y) :
    ‖PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.localizedPower p.val eps v phi y‖ₑ^(p.val*(1+eps)/(p.val-1+eps)) =
      ENNReal.ofReal (v y^(1+eps)*phi y^p.val) := by
  obtain ⟨_, _, _, hd, _, _, _, _, _, _⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.source_exponent_parameters hp heps
  have hd0 : 0 ≤ p.val*(1+eps)/(p.val-1+eps) := zero_le_one.trans hd.le
  have hF0 : 0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.localizedPower p.val eps v phi y :=
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hv) _) (Real.rpow_nonneg hphi _)
  rw [Real.enorm_eq_ofReal hF0, ENNReal.ofReal_rpow_of_nonneg hF0 hd0]
  exact congrArg ENNReal.ofReal (PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.source_time_power_identity hp heps hv hphi)

/-- On the actual cutoff plateau, the parabolic Sobolev power is exactly
  the next source iteration power. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.localizedPower_gain_enorm {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    {eps theta : ℝ} (heps : 0 < eps) (htheta : 0 ≤ theta)
    (v phi : PParabolic.Space n × ℝ → ℝ) (y : PParabolic.Space n × ℝ)
    (hv : 1 ≤ v y) (hphi : phi y = 1) :
    ‖PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.localizedPower p.val eps v phi y‖ₑ^
      (p.val+(p.val*(1+eps)/(p.val-1+eps))*theta) =
      ENNReal.ofReal (v y^(p.val-1+eps+(1+eps)*theta)) := by
  obtain ⟨_, hg0, _, hd, _, hgp, _, hgd, _, _⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.source_exponent_parameters hp heps
  have hv0 : 0 ≤ v y := zero_le_one.trans hv
  have hexp : 0 ≤ p.val+(p.val*(1+eps)/(p.val-1+eps))*theta :=
    add_nonneg p.pos.le (mul_nonneg (zero_le_one.trans hd.le) htheta)
  dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.localizedPower]
  rw [hphi, Real.one_rpow, mul_one, Real.enorm_eq_ofReal (Real.rpow_nonneg hv0 _),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hv0 _) hexp, ← Real.rpow_mul hv0]
  congr 2
  calc
    _ = ((p.val-1+eps)/p.val)*p.val +
        (((p.val-1+eps)/p.val)*(p.val*(1+eps)/(p.val-1+eps)))*theta := by ring
    _ = _ := by rw [hgp, hgd]

end Wiener.LocalEnergy.Moser.Degenerate
