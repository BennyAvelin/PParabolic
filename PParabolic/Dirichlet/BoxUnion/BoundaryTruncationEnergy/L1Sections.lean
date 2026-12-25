/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.LpSections
public import PParabolic.Analysis.ConjugateExponent
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace Wiener.Resolutivity.Dirichlet

private noncomputable def finiteLpToOne {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (p : PParabolic.Exponent) : Lp ℝ p.q μ →L[ℝ] Lp ℝ 1 μ := by
  let T : Lp ℝ p.q μ →ₗ[ℝ] Lp ℝ 1 μ := {
    toFun := fun f => ((Lp.memLp f).integrable p.q_one_lt.le).toL1 f
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [((Lp.memLp (f+g)).integrable p.q_one_lt.le).coeFn_toL1,
        ((Lp.memLp f).integrable p.q_one_lt.le).coeFn_toL1,
        ((Lp.memLp g).integrable p.q_one_lt.le).coeFn_toL1,
        Lp.coeFn_add f g,
        Lp.coeFn_add (((Lp.memLp f).integrable p.q_one_lt.le).toL1 f)
          (((Lp.memLp g).integrable p.q_one_lt.le).toL1 g)] with x hab ha hb hfg hsum
      simp only [Pi.add_apply] at hfg hsum
      rw [hab, hsum, ha, hb, hfg]
    map_smul' := by
      intro c f
      apply Lp.ext
      filter_upwards [((Lp.memLp (c • f)).integrable p.q_one_lt.le).coeFn_toL1,
        ((Lp.memLp f).integrable p.q_one_lt.le).coeFn_toL1,
        Lp.coeFn_smul c f,
        Lp.coeFn_smul c (((Lp.memLp f).integrable p.q_one_lt.le).toL1 f)] with x hc ha hcf hout
      simp only [Pi.smul_apply] at hcf hout
      simp only [RingHom.id_apply]
      rw [hc, hout, ha, hcf] }
  let A : ℝ≥0∞ := (μ univ) ^ (1 - 1 / p.val)
  have hA : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg
    (sub_nonneg.mpr ((div_le_one p.pos).mpr p.one_lt.le)) (measure_ne_top μ univ)
  refine T.mkContinuous A.toReal ?_
  intro f
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ p.q_one_lt.le (Lp.aestronglyMeasurable f)
  simp only [ENNReal.toReal_one, div_one, PParabolic.Exponent.q_toReal] at h
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.memLp f).eLpNorm_ne_top hA) h
  rw [ENNReal.toReal_mul] at hr
  change ‖((Lp.memLp f).integrable p.q_one_lt.le).toL1 f‖ ≤ A.toReal * ‖f‖
  rw [Integrable.norm_toL1_eq_lintegral_enorm, ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f), Lp.norm_def]
  exact hr.trans_eq (mul_comm _ _)

/-- Product Lp data yield an L1-valued Bochner path with the same spatial sections. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.exists_bochner_L1_profile_of_product_Lp {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [IsSeparable μ] (p : PParabolic.Exponent) (v : α × β → ℝ) (hv : MemLp v p.q (μ.prod ν)) :
    ∃ V : β → Lp ℝ 1 μ, MemLp V 1 ν ∧
      ∀ᵐ t ∂ν, (V t : α → ℝ) =ᵐ[μ] fun x => v (x,t) := by
  obtain ⟨V,hV,hVsec⟩ := PParabolic.Analysis.Internal.exists_lp_sections p v hv
  let T := Wiener.Resolutivity.Dirichlet.finiteLpToOne μ p
  refine ⟨fun t => T (V t), (T.comp_memLp' hV).mono_exponent p.q_one_lt.le, ?_⟩
  filter_upwards [hVsec] with t ht
  exact (((Lp.memLp (V t)).integrable p.q_one_lt.le).coeFn_toL1).trans ht
end Wiener.Resolutivity.Dirichlet
