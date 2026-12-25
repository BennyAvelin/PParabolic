/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Exponent
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
namespace Wiener
end Wiener


/-! Almost-everywhere spatial sections of product Lp functions. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped ENNReal

namespace Wiener

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup E]
  {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private theorem q_ne_zero (p : PParabolic.Exponent) : p.q ≠ 0 :=
  (ENNReal.ofReal_pos.mpr p.pos).ne'

private theorem q_ne_top (p : PParabolic.Exponent) : p.q ≠ ∞ := ENNReal.ofReal_ne_top

private theorem ae_memLp_section_of_memLp_product
    {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqtop : q ≠ ∞)
    {u : α × β → E} (hu : MemLp u q (μ.prod ν)) :
    ∀ᵐ t ∂ν, MemLp (fun x => u (x, t)) q μ := by
  have henergy := hu.norm_rpow hq0 hqtop
  have hint : Integrable (fun z => ‖u z‖ ^ q.toReal) (μ.prod ν) :=
    memLp_one_iff_integrable.mp henergy
  filter_upwards [hu.aestronglyMeasurable.prodMk_right, hint.prod_left_ae]
    with t hsm ht
  have htmem : MemLp (fun x => ‖u (x, t)‖ ^ q.toReal) 1 μ :=
    memLp_one_iff_integrable.mpr ht
  have htmem' : MemLp (fun x => ‖u (x, t)‖ ^ q.toReal) (q / q) μ := by
    simpa only [ENNReal.div_self hq0 hqtop] using htmem
  exact (memLp_norm_rpow_iff hsm hq0 hqtop).mp htmem'

/-- Product membership gives spatial Lp membership at almost every time. -/
theorem _root_.PParabolic.Analysis.Internal.ae_memLp_sections (p : PParabolic.Exponent) {u : α × β → E}
    (hu : MemLp u p.q (μ.prod ν)) :
    ∀ᵐ t ∂ν, MemLp (fun x => u (x, t)) p.q μ :=
  Wiener.ae_memLp_section_of_memLp_product (Wiener.q_ne_zero p) (Wiener.q_ne_top p) hu

private noncomputable def sectionLift (p : PParabolic.Exponent) (u : α × β → E) : β → Lp E p.q μ := by
  classical
  exact fun t => if h : MemLp (fun x => u (x, t)) p.q μ then h.toLp _ else 0

private theorem ae_sectionLift_eq_section (p : PParabolic.Exponent) (u : α × β → E)
    (hu : MemLp u p.q (μ.prod ν)) :
    ∀ᵐ t ∂ν, ((sectionLift (μ := μ) p u t : α → E) =ᵐ[μ] fun x => u (x, t)) := by
  classical
  filter_upwards [PParabolic.Analysis.Internal.ae_memLp_sections p hu] with t ht
  simpa only [sectionLift, dif_pos ht] using MemLp.coeFn_toLp ht

private theorem aemeasurable_sectionLift_dist (p : PParabolic.Exponent) (u : α × β → E)
    (hu : MemLp u p.q (μ.prod ν)) (v : Lp E p.q μ) :
    AEMeasurable (fun t => dist (sectionLift (μ := μ) p u t) v) ν := by
  classical
  change MemLp u p.q (μ.prod ν) at hu
  have huA : AEStronglyMeasurable u (μ.prod ν) := hu.aestronglyMeasurable
  have hvA : AEStronglyMeasurable (fun z : α × β => (v : α → E) z.1)
      (μ.prod ν) := (Lp.aestronglyMeasurable v).comp_fst
  have hdiffA : AEStronglyMeasurable
      (fun z : α × β => u z - (v : α → E) z.1) (μ.prod ν) :=
    huA.sub hvA
  have henergy : AEMeasurable
      (fun t => ∫⁻ x, ‖u (x, t) - (v : α → E) x‖ₑ ^ p.val ∂μ) ν := by
    have hpow : AEMeasurable
        (fun z : α × β => ‖u z - (v : α → E) z.1‖ₑ ^ p.val) (μ.prod ν) :=
      hdiffA.enorm.pow_const p.val
    simpa only [Prod.mk.eta] using hpow.lintegral_prod_left'
  have hdist : (fun t => dist (sectionLift (μ := μ) p u t) v) =ᵐ[ν]
      fun t => ENNReal.toReal ((∫⁻ x, ‖u (x, t) - (v : α → E) x‖ₑ ^ p.val ∂μ) ^
        (1 / p.val)) := by
    filter_upwards [ae_sectionLift_eq_section p u hu] with t hsection
    have hdiff :
        ((sectionLift (μ := μ) p u t - v : Lp E p.q μ) : α → E) =ᵐ[μ]
          fun x => u (x, t) - (v : α → E) x := by
      filter_upwards [Lp.coeFn_sub (sectionLift (μ := μ) p u t) v, hsection] with x hsub hsec
      calc
        ((sectionLift (μ := μ) p u t - v : Lp E p.q μ) : α → E) x =
            ((sectionLift (μ := μ) p u t : Lp E p.q μ) : α → E) x -
              ((v : Lp E p.q μ) : α → E) x := by
          simpa only [Pi.sub_apply] using hsub
        _ = u (x, t) - ((v : Lp E p.q μ) : α → E) x := by rw [hsec]
    rw [dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae hdiff,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (q_ne_zero p)
        (q_ne_top p) ((Lp.aestronglyMeasurable (sectionLift (μ := μ) p u t - v)).congr hdiff)]
    simp only [PParabolic.Exponent.q_toReal]
  have hroot : Measurable (fun s : ℝ≥0∞ => ENNReal.toReal (s ^ (1 / p.val))) :=
    ENNReal.measurable_toReal.comp ENNReal.continuous_rpow_const.measurable
  have hrootA : AEMeasurable
      (fun t => ENNReal.toReal ((∫⁻ x, ‖u (x, t) - (v : α → E) x‖ₑ ^ p.val ∂μ) ^
        (1 / p.val))) ν := hroot.comp_aemeasurable henergy
  exact hrootA.congr hdist.symm

private theorem aestronglyMeasurable_sectionLift [SecondCountableTopology E]
    [IsSeparable μ] (p : PParabolic.Exponent) (u : α × β → E)
    (hu : MemLp u p.q (μ.prod ν)) :
    AEStronglyMeasurable (sectionLift (μ := μ) p u) ν := by
  classical
  have hfinite : Fact (p.q ≠ ∞) := ⟨q_ne_top p⟩
  have hsc : SecondCountableTopology (Lp E p.q μ) := inferInstance
  let : MeasurableSpace (Lp E p.q μ) := borel (Lp E p.q μ)
  have : BorelSpace (Lp E p.q μ) := ⟨rfl⟩
  let balls : Set (Set (Lp E p.q μ)) :=
    {s | ∃ x r, s = Metric.ball x r}
  have hballs : TopologicalSpace.IsTopologicalBasis balls := by
    apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    · rintro s ⟨x, r, rfl⟩
      exact Metric.isOpen_ball
    · intro x s hx hs
      obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp (hs.mem_nhds hx)
      exact ⟨Metric.ball x r, ⟨x, r, rfl⟩, Metric.mem_ball_self hr, hball⟩
  obtain ⟨basis, hbasisSub, hbasisCountable, hbasis⟩ := hballs.exists_countable
  have hball : ∀ B ∈ basis,
      NullMeasurableSet (sectionLift (μ := μ) p u ⁻¹' B) ν := by
    intro B hB
    have hBball : B ∈ balls := hbasisSub hB
    change ∃ x r, B = Metric.ball x r at hBball
    obtain ⟨x, r, hBr⟩ := hBball
    rw [hBr]
    have hd := aemeasurable_sectionLift_dist p u hu x
    have hdist : NullMeasurableSet
        ((fun t => dist (sectionLift (μ := μ) p u t) x) ⁻¹' Iio r) ν :=
      hd.nullMeasurable measurableSet_Iio
    convert hdist using 1
    ext t
    simp only [mem_preimage, Metric.mem_ball, mem_Iio]
  let m0 : MeasurableSpace β := inferInstance
  have hmeas :
      @Measurable (NullMeasurableSpace β ν) (Lp E p.q μ) _ _
        (fun t : NullMeasurableSpace β ν => sectionLift (μ := μ) p u t) := by
    apply measurable_of_isOpen
    intro s hs
    obtain ⟨bs, hbsSub, hbsCountable, hseq⟩ :=
      hbasis.exists_countable_biUnion_of_isOpen hs
    have : Countable bs := hbsCountable.to_subtype
    have hpre :
        (fun t : NullMeasurableSpace β ν => sectionLift (μ := μ) p u t) ⁻¹' s =
          ⋃ z : bs, (fun t : NullMeasurableSpace β ν => sectionLift (μ := μ) p u t) ⁻¹'
            (z : Set (Lp E p.q μ)) := by
      rw [hseq]
      ext t
      simp only [mem_preimage, mem_iUnion, Subtype.exists, exists_prop]
    rw [hpre]
    exact NullMeasurableSet.iUnion fun z => hball z.1 (hbsSub z.2)
  have hnull :
      @NullMeasurable β (Lp E p.q μ) m0 (borel (Lp E p.q μ))
        (sectionLift (μ := μ) p u) ν := by
    intro s hs
    exact hmeas hs
  have hsep : TopologicalSpace.IsSeparable (Set.univ : Set (Lp E p.q μ)) :=
    (TopologicalSpace.isSeparable_univ_iff).2 inferInstance
  exact aestronglyMeasurable_iff_nullMeasurable_separable.mpr
    ⟨hnull, ⟨Set.univ, hsep, Eventually.of_forall fun _ => Set.mem_univ _⟩⟩

omit [IsFiniteMeasure μ] in
/-- The exact norm power is the integral of the pointwise norm power. -/
theorem _root_.PParabolic.Analysis.Internal.lp_norm_rpow_integral (p : PParabolic.Exponent) (v : Lp E p.q μ) :
    ‖v‖ ^ p.val = ∫ x, ‖(v : α → E) x‖ ^ p.val ∂μ := by
  have hp : 0 < p.val := lt_trans zero_lt_one p.one_lt
  have hnorm : ‖v‖ = lpNorm (v : α → E) p.q μ := by
    rw [Lp.norm_def, toReal_eLpNorm]
  rw [hnorm, lpNorm_eq_integral_norm_rpow_toReal (Wiener.q_ne_zero p)
    (Wiener.q_ne_top p) (Lp.aestronglyMeasurable v), PParabolic.Exponent.q_toReal]
  have hnonneg : 0 ≤ ∫ x, ‖(v : α → E) x‖ ^ p.val ∂μ :=
    integral_nonneg fun x => by positivity
  rw [Real.rpow_inv_rpow hnonneg hp.ne']

private theorem ae_sectionLift_norm_rpow (p : PParabolic.Exponent) (u : α × β → E)
    (hu : MemLp u p.q (μ.prod ν)) :
    (fun t => ‖sectionLift (μ := μ) p u t‖ ^ p.val) =ᵐ[ν]
      fun t => ∫ x, ‖u (x, t)‖ ^ p.val ∂μ := by
  filter_upwards [ae_sectionLift_eq_section p u hu] with t hsection
  calc
    ‖sectionLift (μ := μ) p u t‖ ^ p.val =
        ∫ x, ‖(sectionLift (μ := μ) p u t : α → E) x‖ ^ p.val ∂μ :=
      PParabolic.Analysis.Internal.lp_norm_rpow_integral p (sectionLift (μ := μ) p u t)
    _ = ∫ x, ‖u (x, t)‖ ^ p.val ∂μ := by
      apply integral_congr_ae
      filter_upwards [hsection] with x hx
      rw [hx]

private theorem integrable_sectionLift_norm_rpow (p : PParabolic.Exponent) (u : α × β → E)
    (hu : MemLp u p.q (μ.prod ν)) :
    Integrable (fun t => ‖sectionLift (μ := μ) p u t‖ ^ p.val) ν := by
  change MemLp u p.q (μ.prod ν) at hu
  have hprodLp := hu.norm_rpow (q_ne_zero p) (q_ne_top p)
  have hprod : Integrable (fun z : α × β => ‖u z‖ ^ p.val) (μ.prod ν) := by
    apply memLp_one_iff_integrable.mp
    simpa only [PParabolic.Exponent.q_toReal] using hprodLp
  have houter : Integrable (fun t => ∫ x, ‖u (x, t)‖ ^ p.val ∂μ) ν := by
    refine hprod.integral_norm_prod_right.congr ?_
    filter_upwards [] with t
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact houter.congr (ae_sectionLift_norm_rpow p u hu).symm

private theorem memLp_sectionLift [SecondCountableTopology E] [IsSeparable μ]
    (p : PParabolic.Exponent) (u : α × β → E)
    (hu : MemLp u p.q (μ.prod ν)) :
    MemLp (sectionLift (μ := μ) p u) p.q ν := by
  have hstrong := aestronglyMeasurable_sectionLift (μ := μ) p u hu
  have hint := integrable_sectionLift_norm_rpow p u hu
  have hpow : MemLp (fun t => ‖sectionLift (μ := μ) p u t‖ ^ p.q.toReal) 1
      ν := by
    apply memLp_one_iff_integrable.mpr
    simpa only [PParabolic.Exponent.q_toReal] using hint
  have hpow' : MemLp (fun t => ‖sectionLift (μ := μ) p u t‖ ^ p.q.toReal) (p.q / p.q)
      ν := by
    simpa only [ENNReal.div_self (q_ne_zero p) (q_ne_top p)] using hpow
  exact (memLp_norm_rpow_iff hstrong (q_ne_zero p)
    (q_ne_top p)).mp hpow'

/-- An actual Bochner Lp profile whose spatial classes are the product sections. -/
theorem _root_.PParabolic.Analysis.Internal.exists_lp_sections [SecondCountableTopology E] [IsSeparable μ]
    (p : PParabolic.Exponent) (u : α × β → E)
    (hu : MemLp u p.q (μ.prod ν)) :
    ∃ F : β → Lp E p.q μ,
      MemLp F p.q ν ∧
      ∀ᵐ t ∂ν,
        ((F t : α → E) =ᵐ[μ] fun x => u (x, t)) := by
  refine ⟨Wiener.sectionLift (μ := μ) p u, Wiener.memLp_sectionLift (μ := μ) p u hu, ?_⟩
  exact Wiener.ae_sectionLift_eq_section p u hu

end Wiener
