/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Renormalized.GradientLimits
import PParabolic.Equation.Weak.Testing.Range
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Renormalized
end Wiener.LocalEnergy.Weak.Renormalized


/-! Actual averaged ORIGINAL coefficients converge against strong mixed tests.
The proof uses genuine translated Holder pairings and their uniform limit on
the shrinking forward windows. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.LocalEnergy.Weak.Renormalized

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_integral_spatialMovingAverage_mul {n : ℕ} (p : PParabolic.Exponent)
    {F w : PParabolic.Space n × ℝ → ℝ} {ws : ℕ → PParabolic.Space n × ℝ → ℝ}
    (hF : MemLp F p.dual.q volume) (hw : MemLp w p.q volume)
    (hws : ∀ k, MemLp (ws k) p.q volume)
    (hwt : Tendsto (fun k => eLpNorm (fun y => ws k y-w y) p.q volume) atTop (𝓝 0))
    {s : ℕ → ℝ} (hs : ∀ k, 0 < s k) (hst : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun k => ∫ y, PParabolic.Analysis.Internal.movingTimeAverage (s k) (fun t => F (y.1,t)) y.2 * ws k y)
      atTop (𝓝 (∫ y, F y*w y)) := by
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let P := (ContinuousLinearMap.mul ℝ ℝ).lpPairing
    (volume : Measure (PParabolic.Space n × ℝ)) p.dual.q p.q
  have hfs (r : ℝ) := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_timeTranslate p.dual hF r
  have hft : Tendsto (fun r => (hfs r).toLp (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate r F)) (𝓝 0)
      (𝓝 (hF.toLp F)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hfs F hF).2
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_timeTranslate_sub p.dual hF)
  have hwtLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' ws hws w hw).2 hwt
  have hp := (P.continuous₂.tendsto (hF.toLp F, hw.toLp w)).comp
    ((hft.comp tendsto_fst).prodMk_nhds (hwtLp.comp tendsto_snd))
  have heq (r : ℝ) (k : ℕ) :
      P ((hfs r).toLp (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate r F)) ((hws k).toLp (ws k)) =
      ∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate r F y*ws k y := by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [(hfs r).coeFn_toLp, (hws k).coeFn_toLp] with y hy hk
    change (hfs r).toLp _ y * (hws k).toLp _ y = _
    rw [hy,hk]
  have heq0 : P (hF.toLp F) (hw.toLp w) = ∫ y, F y*w y := by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp, hw.coeFn_toLp] with y hy hxw
    change hF.toLp _ y * hw.toLp _ y = _
    rw [hy,hxw]
  have ht : Tendsto (fun z : ℝ × ℕ => ∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate z.1 F y * ws z.2 y)
      ((𝓝 (0 : ℝ)) ×ˢ atTop) (𝓝 (∫ y, F y*w y)) := by
    change Tendsto (fun z : ℝ × ℕ => P ((hfs z.1).toLp (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate z.1 F))
      ((hws z.2).toLp (ws z.2))) _ _ at hp
    simpa only [Function.uncurry_apply_pair, heq,heq0] using hp
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hevent := ht.eventually (Metric.ball_mem_nhds _ (half_pos hε))
  obtain ⟨A,hA,B,hB,hAB⟩ := Filter.mem_prod_iff.mp hevent
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hA
  filter_upwards [hB, hst.eventually (gt_mem_nhds hδ)] with k hk hsk
  have hbound : ∀ r ∈ Ioc 0 (s k),
      ‖(∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate r F y*ws k y)-(∫ y, F y*w y)‖ ≤ ε/2 := by
    intro r hr
    have hrd : r ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr.1]
      exact hr.2.trans_lt hsk
    have hbr : dist (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate r F y*ws k y) (∫ y, F y*w y) < ε/2 :=
      hAB (show (r,k) ∈ A ×ˢ B from ⟨hd hrd,hk⟩)
    exact le_of_lt (by simpa only [Real.dist_eq, Real.norm_eq_abs] using hbr)
  obtain ⟨hpi,_,hpair⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardAverage_pairing_fubini
    (volume : Measure (PParabolic.Space n)) p.dual p (by simpa only [PParabolic.Exponent.dual_dual] using p.holder_conjugate)
    (s k) F (ws k) hF (hws k)
  simp only [← Measure.volume_eq_prod] at hpi hpair
  change Integrable (fun r => ∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate r F y*ws k y)
    (volume.restrict (Ioc 0 (s k))) at hpi
  change (∫ y, PParabolic.Analysis.Internal.movingTimeAverage (s k) (fun t => F (y.1,t)) y.2*ws k y) =
    (s k)⁻¹*∫ r in Ioc 0 (s k), ∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate r F y*ws k y at hpair
  let L := ∫ y, F y*w y
  have hbi := norm_integral_le_of_norm_le_const
    (μ := volume.restrict (Ioc 0 (s k)))
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hbound))
  have hconst : (s k)⁻¹*(∫ _r in Ioc 0 (s k), L) = L := by
    simp only [integral_const, measureReal_def, Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (hs k).le, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (hs k).ne', one_mul]
  rw [Real.dist_eq, hpair]
  have he : (s k)⁻¹*(∫ r in Ioc 0 (s k), ∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate r F y*ws k y)-L =
      (s k)⁻¹*∫ r in Ioc 0 (s k), ((∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate r F y*ws k y)-L) := by
    rw [integral_sub hpi (integrable_const L), mul_sub, hconst]
  change |(s k)⁻¹*(∫ r in Ioc 0 (s k), ∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate r F y*ws k y)-L| < ε
  rw [he, ← Real.norm_eq_abs, norm_mul, Real.norm_eq_abs, abs_inv, abs_of_pos (hs k)]
  calc
    _ ≤ (s k)⁻¹*((s k)*(ε/2)) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (hs k).le)
      simpa only [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc,
        sub_zero, ENNReal.toReal_ofReal (hs k).le, mul_comm (ε/2)] using hbi
    _ = ε/2 := by rw [← mul_assoc, inv_mul_cancel₀ (hs k).ne', one_mul]
    _ < ε := half_lt_self hε

end Wiener.LocalEnergy.Weak.Renormalized
