/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
namespace Wiener
end Wiener
namespace Wiener.BochnerFoundations
end Wiener.BochnerFoundations

/-! Product/Bochner identification and integrated dual pairings.

The section construction uses sigma-finiteness and countable generation of the spatial
measure, including on unbounded sets. All finite exponents at least one are retained.
-/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.BochnerFoundations
section Sections
variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β}
  [SigmaFinite μ] [IsFiniteMeasure ν]
private theorem ae_memLp_section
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


omit [SigmaFinite μ] in
private theorem norm_power (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (v : Lp E q μ) : ‖v‖ ^ q.toReal = ∫ x, ‖(v : α → E) x‖ ^ q.toReal ∂μ := by
  have hq0 : q ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ q))
  have hp : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  have hnorm : ‖v‖ = lpNorm (v : α → E) q μ := by
    rw [Lp.norm_def, toReal_eLpNorm]
  rw [hnorm, lpNorm_eq_integral_norm_rpow_toReal hq0 hq (Lp.aestronglyMeasurable v)]
  exact Real.rpow_inv_rpow (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) hp.ne'
private theorem aemeasurable_section_dist (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞) (u : α × β → E)
    (hu : MemLp u q (μ.prod ν))
    (F : β → Lp E q μ) (hsec : ∀ᵐ t ∂ν, (F t : α → E) =ᵐ[μ] fun x => u (x,t)) (v : Lp E q μ) :
    AEMeasurable (fun t => dist (F t) v) ν := by
  classical
  change MemLp u q (μ.prod ν) at hu
  have huA : AEStronglyMeasurable u (μ.prod ν) := hu.aestronglyMeasurable
  have hvA : AEStronglyMeasurable (fun z : α × β => (v : α → E) z.1)
      (μ.prod ν) := (Lp.aestronglyMeasurable v).comp_fst
  have hdiffA : AEStronglyMeasurable
      (fun z : α × β => u z - (v : α → E) z.1) (μ.prod ν) :=
    huA.sub hvA
  have henergy : AEMeasurable
      (fun t => ∫⁻ x, ‖u (x, t) - (v : α → E) x‖ₑ ^ q.toReal ∂μ) ν := by
    have hpow : AEMeasurable
        (fun z : α × β => ‖u z - (v : α → E) z.1‖ₑ ^ q.toReal) (μ.prod ν) :=
      hdiffA.enorm.pow_const q.toReal
    simpa only [Prod.mk.eta] using hpow.lintegral_prod_left'
  have hdist : (fun t => dist (F t) v) =ᵐ[ν]
      fun t => ENNReal.toReal ((∫⁻ x, ‖u (x, t) - (v : α → E) x‖ₑ ^ q.toReal ∂μ) ^
        (1 / q.toReal)) := by
    filter_upwards [hsec] with t hsection
    have hdiff :
        ((F t - v : Lp E q μ) : α → E) =ᵐ[μ]
          fun x => u (x, t) - (v : α → E) x := by
      filter_upwards [Lp.coeFn_sub (F t) v, hsection] with x hsub hsec
      calc
        ((F t - v : Lp E q μ) : α → E) x =
            ((F t : Lp E q μ) : α → E) x -
              ((v : Lp E q μ) : α → E) x := by
          simpa only [Pi.sub_apply] using hsub
        _ = u (x, t) - ((v : Lp E q μ) : α → E) x := by rw [hsec]
    rw [dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae hdiff,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ q)))
        hq ((Lp.aestronglyMeasurable (F t - v)).congr hdiff)]
  have hroot : Measurable (fun s : ℝ≥0∞ => ENNReal.toReal (s ^ (1 / q.toReal))) :=
    ENNReal.measurable_toReal.comp ENNReal.continuous_rpow_const.measurable
  have hrootA : AEMeasurable
      (fun t => ENNReal.toReal ((∫⁻ x, ‖u (x, t) - (v : α → E) x‖ₑ ^ q.toReal ∂μ) ^
        (1 / q.toReal))) ν := hroot.comp_aemeasurable henergy
  exact hrootA.congr hdist.symm

private theorem aestronglyMeasurable_section [SecondCountableTopology E]
    [IsSeparable μ] (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞) (u : α × β → E)
    (hu : MemLp u q (μ.prod ν))
    (F : β → Lp E q μ) (hsec : ∀ᵐ t ∂ν, (F t : α → E) =ᵐ[μ] fun x => u (x,t)) :
    AEStronglyMeasurable F ν := by
  classical
  have hfinite : Fact (q ≠ ∞) := ⟨hq⟩
  have hsc : SecondCountableTopology (Lp E q μ) := inferInstance
  let : MeasurableSpace (Lp E q μ) := borel (Lp E q μ)
  have : BorelSpace (Lp E q μ) := ⟨rfl⟩
  let balls : Set (Set (Lp E q μ)) :=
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
      NullMeasurableSet (F ⁻¹' B) ν := by
    intro B hB
    have hBball : B ∈ balls := hbasisSub hB
    change ∃ x r, B = Metric.ball x r at hBball
    obtain ⟨x, r, hBr⟩ := hBball
    rw [hBr]
    have hd := aemeasurable_section_dist q hq u hu F hsec x
    have hdist : NullMeasurableSet
        ((fun t => dist (F t) x) ⁻¹' Iio r) ν :=
      hd.nullMeasurable measurableSet_Iio
    convert hdist using 1
    ext t
    simp only [mem_preimage, Metric.mem_ball, mem_Iio]
  let m0 : MeasurableSpace β := inferInstance
  have hmeas :
      @Measurable (NullMeasurableSpace β ν) (Lp E q μ) _ _
        (fun t : NullMeasurableSpace β ν => F t) := by
    apply measurable_of_isOpen
    intro s hs
    obtain ⟨bs, hbsSub, hbsCountable, hseq⟩ :=
      hbasis.exists_countable_biUnion_of_isOpen hs
    have : Countable bs := hbsCountable.to_subtype
    have hpre :
        (fun t : NullMeasurableSpace β ν => F t) ⁻¹' s =
          ⋃ z : bs, (fun t : NullMeasurableSpace β ν => F t) ⁻¹'
            (z : Set (Lp E q μ)) := by
      rw [hseq]
      ext t
      simp only [mem_preimage, mem_iUnion, Subtype.exists, exists_prop]
    rw [hpre]
    exact NullMeasurableSet.iUnion fun z => hball z.1 (hbsSub z.2)
  have hnull :
      @NullMeasurable β (Lp E q μ) m0 (borel (Lp E q μ))
        F ν := by
    intro s hs
    exact hmeas hs
  have hsep : TopologicalSpace.IsSeparable (Set.univ : Set (Lp E q μ)) :=
    (TopologicalSpace.isSeparable_univ_iff).2 inferInstance
  exact aestronglyMeasurable_iff_nullMeasurable_separable.mpr
    ⟨hnull, ⟨Set.univ, hsep, Eventually.of_forall fun _ => Set.mem_univ _⟩⟩

omit [SigmaFinite μ] [IsFiniteMeasure ν] in
private theorem ae_section_norm_rpow (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞) (u : α × β → E)
    (F : β → Lp E q μ) (hsec : ∀ᵐ t ∂ν, (F t : α → E) =ᵐ[μ] fun x => u (x,t)) :
    (fun t => ‖F t‖ ^ q.toReal) =ᵐ[ν]
      fun t => ∫ x, ‖u (x, t)‖ ^ q.toReal ∂μ := by
  filter_upwards [hsec] with t hsection
  calc
    ‖F t‖ ^ q.toReal =
        ∫ x, ‖(F t : α → E) x‖ ^ q.toReal ∂μ :=
      norm_power q hq (F t)
    _ = ∫ x, ‖u (x, t)‖ ^ q.toReal ∂μ := by
      apply integral_congr_ae
      filter_upwards [hsection] with x hx
      rw [hx]

private theorem integrable_section_norm_rpow (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞) (u : α × β → E)
    (hu : MemLp u q (μ.prod ν))
    (F : β → Lp E q μ) (hsec : ∀ᵐ t ∂ν, (F t : α → E) =ᵐ[μ] fun x => u (x,t)) :
    Integrable (fun t => ‖F t‖ ^ q.toReal) ν := by
  change MemLp u q (μ.prod ν) at hu
  have hprodLp := hu.norm_rpow (ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ q))) hq
  have hprod : Integrable (fun z : α × β => ‖u z‖ ^ q.toReal) (μ.prod ν) := by
    apply memLp_one_iff_integrable.mp
    exact hprodLp
  have houter : Integrable (fun t => ∫ x, ‖u (x, t)‖ ^ q.toReal ∂μ) ν := by
    refine hprod.integral_norm_prod_right.congr ?_
    filter_upwards [] with t
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact houter.congr (ae_section_norm_rpow q hq u F hsec).symm

private theorem memLp_section [SecondCountableTopology E] [IsSeparable μ]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞) (u : α × β → E)
    (hu : MemLp u q (μ.prod ν))
    (F : β → Lp E q μ) (hsec : ∀ᵐ t ∂ν, (F t : α → E) =ᵐ[μ] fun x => u (x,t)) :
    MemLp F q ν := by
  have hstrong := aestronglyMeasurable_section q hq u hu F hsec
  have hint := integrable_section_norm_rpow q hq u hu F hsec
  have hpow : MemLp (fun t => ‖F t‖ ^ q.toReal) 1
      ν := by
    apply memLp_one_iff_integrable.mpr
    exact hint
  have hpow' : MemLp (fun t => ‖F t‖ ^ q.toReal) (q / q)
      ν := by
    simpa only [ENNReal.div_self (ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ q))) hq] using hpow
  exact (memLp_norm_rpow_iff hstrong (ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ q)))
    hq).mp hpow'


private theorem exists_lp_sections [SecondCountableTopology E] [IsSeparable μ]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞) (u : α × β → E)
    (hu : MemLp u q (μ.prod ν)) :
    ∃ F : β → Lp E q μ, MemLp F q ν ∧
      ∀ᵐ t ∂ν, (F t : α → E) =ᵐ[μ] fun x => u (x,t) := by
  have hex : ∀ᵐ t ∂ν, ∃ v : Lp E q μ, (v : α → E) =ᵐ[μ] fun x => u (x,t) := by
    filter_upwards [ae_memLp_section
      (ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ q))) hq hu] with t ht
    exact ⟨ht.toLp _, ht.coeFn_toLp⟩
  -- Only an auxiliary almost-everywhere profile is selected here; its Lp class
  -- is uniquely fixed by the section identities in exists_iteratedLp_sections.
  obtain ⟨F, hF⟩ := Filter.skolem.mp hex
  exact ⟨F, memLp_section q hq u hu F hF, hF⟩

private theorem ae_sections_of_ae_product {P : α × β → Prop}
    (h : ∀ᵐ z ∂μ.prod ν, P z) : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, P (x, t) := by
  exact Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae h)

/-- A product Lp class gives an actual iterated Lp class with its spatial sections. -/
private theorem exists_iteratedLp_sections [SecondCountableTopology E] [IsSeparable μ]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞) (f : Lp E q (μ.prod ν)) :
    ∃! g : Lp (Lp E q μ) q ν,
      ∀ᵐ t ∂ν, (g t : α → E) =ᵐ[μ] fun x => f (x, t) := by
  obtain ⟨g, hg, hsec⟩ := exists_lp_sections q hq (f : α × β → E) (Lp.memLp f)
  have hG : ∀ᵐ t ∂ν, (hg.toLp g t : α → E) =ᵐ[μ] fun x => f (x,t) := by
    filter_upwards [hg.coeFn_toLp, hsec] with t ht hs
    rw [ht]
    exact hs
  refine ⟨hg.toLp g, hG, fun G hG' => ?_⟩
  apply Lp.ext
  filter_upwards [hG', hG] with t ht ht'
  exact Lp.ext (ht.trans ht'.symm)

/-- The section correspondence preserves the exact target norm. -/
private theorem norm_eq_of_lp_sections (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (f : Lp E q (μ.prod ν)) (g : Lp (Lp E q μ) q ν)
    (hsec : ∀ᵐ t ∂ν, (g t : α → E) =ᵐ[μ] fun x => f (x, t)) : ‖g‖ = ‖f‖ := by
  apply (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) (ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ q))) hq).ne').mp
  rw [norm_power q hq g, norm_power q hq f]
  have henergy : Integrable (fun z : α × β => ‖f z‖ ^ q.toReal) (μ.prod ν) := by
    have h := (Lp.memLp f).norm_rpow (ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ q))) hq
    exact memLp_one_iff_integrable.mp h
  calc
    (∫ t, ‖g t‖ ^ q.toReal ∂ν) = ∫ t, ∫ x, ‖f (x, t)‖ ^ q.toReal ∂μ ∂ν := by
      apply integral_congr_ae
      filter_upwards [hsec] with t ht
      rw [norm_power q hq (g t)]
      exact integral_congr_ae (ht.fun_comp fun y => ‖y‖ ^ q.toReal)
    _ = ∫ z, ‖f z‖ ^ q.toReal ∂μ.prod ν := (integral_prod_symm _ henergy).symm

private theorem exists_productLp_linearIsometry [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [IsSeparable μ] (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞) :
    ∃ i : Lp E q (μ.prod ν) →ₗᵢ[ℝ] Lp (Lp E q μ) q ν,
      ∀ f, ∀ᵐ t ∂ν, (i f t : α → E) =ᵐ[μ] fun x => f (x, t) := by
  classical
  have hex := exists_iteratedLp_sections (μ := μ) (ν := ν) (E := E) q hq
  let s : Lp E q (μ.prod ν) → Lp (Lp E q μ) q ν := fun f => (hex f).choose
  have hs (f) : ∀ᵐ t ∂ν, (s f t : α → E) =ᵐ[μ] fun x => f (x, t) := (hex f).choose_spec.1
  let i : Lp E q (μ.prod ν) →ₗᵢ[ℝ] Lp (Lp E q μ) q ν :=
    { toFun := s
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [hs (f + g), hs f, hs g, Lp.coeFn_add (s f) (s g),
          ae_sections_of_ae_product (Lp.coeFn_add f g)] with t hfg hf hg hout hprod
        simp only [Pi.add_apply] at hout
        rw [hout]
        apply Lp.ext
        filter_upwards [hfg, hf, hg, Lp.coeFn_add (s f t) (s g t), hprod]
          with x hfgx hfx hgx houtx hprodx
        simp only [Pi.add_apply] at houtx hprodx
        rw [houtx, hfx, hgx, hfgx, hprodx]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [hs (c • f), hs f, Lp.coeFn_smul c (s f),
          ae_sections_of_ae_product (Lp.coeFn_smul c f)] with t hcf hf hout hprod
        change s (c • f) t = (c • s f) t
        simp only [Pi.smul_apply] at hout
        rw [hout]
        apply Lp.ext
        filter_upwards [hcf, hf, Lp.coeFn_smul c (s f t), hprod]
          with x hcfx hfx houtx hprodx
        simp only [Pi.smul_apply] at houtx hprodx
        rw [houtx, hfx, hcfx, hprodx]
      norm_map' := fun f => norm_eq_of_lp_sections q hq f (s f) (hs f) }
  exact ⟨i, hs⟩

private theorem surjective_of_sections [NormedSpace ℝ E] [CompleteSpace E]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (i : Lp E q (μ.prod ν) →ₗᵢ[ℝ] Lp (Lp E q μ) q ν)
    (hsec : ∀ f, ∀ᵐ t ∂ν, (i f t : α → E) =ᵐ[μ] fun x => f (x, t)) :
    Function.Surjective i := by
  classical
  -- Completeness makes the isometric range closed. Lp induction then reduces
  -- surjectivity to time indicators with arbitrary spatial Lp values.
  have hclosed : IsClosed (Set.range i) :=
    i.isometry.antilipschitz.isClosed_range i.isometry.uniformContinuous
  intro g
  apply Lp.induction (p := q) hq
    (fun v => v ∈ Set.range i) ?_ ?_ hclosed g
  · intro c s hs hνs
    -- This uses one fixed spatial representative; no joint evaluation map
    -- on the entire inner Lp space is asserted to be measurable.
    let u : α × β → E := (Prod.snd ⁻¹' s).indicator (fun z => c z.1)
    have hu : MemLp u q (μ.prod ν) :=
      ((Lp.memLp c).comp_fst ν).indicator (hs.preimage measurable_snd).nullMeasurableSet
    refine ⟨hu.toLp u, ?_⟩
    apply Lp.ext
    filter_upwards [hsec (hu.toLp u),
      ae_sections_of_ae_product hu.coeFn_toLp,
      (indicatorConstLp_coeFn (p := q) (hs := hs) (hμs := hνs.ne) (c := c))]
      with t ht hu_t hind
    rw [Lp.simpleFunc.coe_indicatorConst, hind]
    by_cases hts : t ∈ s
    · rw [Set.indicator_of_mem hts]
      apply Lp.ext
      filter_upwards [ht, hu_t] with x htx hux
      have hm : (x, t) ∈ Prod.snd ⁻¹' s := hts
      simpa only [u, Set.indicator_of_mem hm] using htx.trans hux
    · rw [Set.indicator_of_notMem hts]
      apply Lp.ext
      filter_upwards [ht, hu_t, Lp.coeFn_zero (E := E) (p := q) (μ := μ)]
        with x htx hux hxzero
      have hm : (x, t) ∉ Prod.snd ⁻¹' s := hts
      simpa only [u, Set.indicator_of_notMem hm, hxzero, Pi.zero_apply] using htx.trans hux
  · intro f g hf hg _ hfr hgr
    obtain ⟨a, ha⟩ := hfr
    obtain ⟨b, hb⟩ := hgr
    exact ⟨a + b, by rw [map_add, ha, hb]⟩

/-- Equal finite exponents identify product Lp with iterated Bochner Lp.
The identification preserves the actual spatial sections for every product class. -/
private theorem exists_productLp_equiv_iteratedLp [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [IsSeparable μ] (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞) :
    ∃ e : Lp E q (μ.prod ν) ≃ₗᵢ[ℝ] Lp (Lp E q μ) q ν,
      ∀ f, ∀ᵐ t ∂ν, (e f t : α → E) =ᵐ[μ] fun x => f (x, t) := by
  obtain ⟨i, hi⟩ := exists_productLp_linearIsometry (μ := μ) (ν := ν) (E := E) q hq
  refine ⟨LinearIsometryEquiv.ofSurjective i (surjective_of_sections q hq i hi), ?_⟩
  exact hi


end Sections

/-- Uniform boundedness applied to the canonical bidual evaluations. -/
private theorem weak_sequence_bound {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (y : ℕ → Y) (v : Y)
    (hy : ∀ L : StrongDual ℝ Y, Tendsto (fun k => L (y k)) atTop (𝓝 (L v))) :
    ∃ C : ℝ, ∀ k, ‖y k‖ ≤ C := by
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun k => NormedSpace.inclusionInDoubleDual ℝ Y (y k))
    (fun L => by
      obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ (hy L)).exists_norm_le
      exact ⟨C, fun k => hC _ (mem_range_self k)⟩)
  refine ⟨C, fun k => ?_⟩
  have hk := hC k
  change ‖(NormedSpace.inclusionInDoubleDualLi ℝ : Y →ₗᵢ[ℝ] _) (y k)‖ ≤ C at hk
  simpa only [LinearIsometry.norm_map] using hk

/-- Assuming `hx` converges strongly and `hy` converges against every continuous
linear functional, `B (x k) (y k)` tends to `B u v`. -/
private theorem strong_weak_pairing
    {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B : Y →L[ℝ] Z →L[ℝ] ℝ) (x : ℕ → Y) (y : ℕ → Z) (u : Y) (v : Z)
    (hx : Tendsto x atTop (𝓝 u))
    (hy : ∀ L : StrongDual ℝ Z, Tendsto (fun k => L (y k)) atTop (𝓝 (L v))) :
    Tendsto (fun k => B (x k) (y k)) atTop (𝓝 (B u v)) := by
  obtain ⟨C, hC⟩ := weak_sequence_bound y v hy
  have hu : Tendsto (fun k => (‖B‖ * ‖x k - u‖) * C) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero, zero_mul] using
      (((hx.sub_const u).norm).const_mul ‖B‖).mul_const C
  have he : Tendsto (fun k => B (x k) (y k) - B u (y k)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun k => ?_) hu
    have hEq : B (x k) (y k) - B u (y k) = B (x k - u) (y k) := by
      rw [map_sub, _root_.sub_apply]
    rw [hEq]
    exact ((B (x k - u)).le_opNorm (y k)).trans
      ((mul_le_mul_of_nonneg_right (B.le_opNorm (x k - u)) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hC k) (mul_nonneg (norm_nonneg _) (norm_nonneg _))))
  simpa only [zero_add, sub_add_cancel] using he.add (hy (B u))

theorem _root_.PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_spaceTimeLp_isometry {n : ℕ} (D : Set (PParabolic.Space n)) (b T : ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞) :
    ∃ e : Lp E q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≃ₗᵢ[ℝ]
        Lp (Lp E q (PParabolic.FunctionSpaces.spatialMeasure D)) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      (∀ f, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (e f t : PParabolic.Space n → E) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => f (x,t)) ∧
      (∀ g, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (g t : PParabolic.Space n → E) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => e.symm g (x,t)) := by
  unfold PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
  obtain ⟨e, he⟩ := Wiener.BochnerFoundations.exists_productLp_equiv_iteratedLp
    (μ := PParabolic.FunctionSpaces.spatialMeasure D) (ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (E := E) q hq
  refine ⟨e, he, fun g => ?_⟩
  simpa only [LinearIsometryEquiv.apply_symm_apply] using he (e.symm g)

theorem _root_.PParabolic.FunctionSpaces.Internal.BochnerFoundations.tonelli_spatial_first {n : ℕ} (D : Set (PParabolic.Space n)) (b T : ℝ)
    (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ≥0∞)
    (hf : AEMeasurable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) :
    (∫⁻ z, f z ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      ∫⁻ t, ∫⁻ x, f (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  exact lintegral_prod_symm f hf

theorem _root_.PParabolic.FunctionSpaces.Internal.BochnerFoundations.bochner_fubini {n : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (D : Set (PParabolic.Space n)) (b T : ℝ) (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → X)
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) :
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, Integrable (fun x => f (x,t)) (PParabolic.FunctionSpaces.spatialMeasure D)) ∧
    Integrable (fun t => ∫ x, f (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    (∫ z, f z ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      (∫ t, ∫ x, f (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, Integrable (fun t => f (x,t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
    Integrable (fun x => ∫ t, f (x,t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
    (∫ z, f z ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      (∫ x, ∫ t, f (x,t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
  exact ⟨hf.prod_left_ae, hf.integral_prod_right, integral_prod_symm f hf,
    hf.prod_right_ae, hf.integral_prod_left, integral_prod f hf⟩

theorem _root_.PParabolic.FunctionSpaces.Internal.BochnerFoundations.bochner_dominated_convergence {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (μ : Measure α) (f : ℕ → α → X) (g : α → X) (B : α → ℝ)
    (hf : ∀ k, AEStronglyMeasurable (f k) μ) (hB : Integrable B μ)
    (hbound : ∀ k, ∀ᵐ t ∂μ, ‖f k t‖ ≤ B t)
    (hlim : ∀ᵐ t ∂μ, Tendsto (fun k => f k t) atTop (𝓝 (g t))) :
    (∀ k, Integrable (f k) μ) ∧ Integrable g μ ∧
      Tendsto (fun k => ∫ t, f k t ∂μ) atTop (𝓝 (∫ t, g t ∂μ)) := by
  refine ⟨fun k => hB.mono' (hf k) (hbound k),
    ⟨aestronglyMeasurable_of_tendsto_ae _ hf hlim,
      hasFiniteIntegral_of_dominated_convergence hB.2 hbound hlim⟩,
    tendsto_integral_of_dominated_convergence B hf hB hbound hlim⟩

theorem _root_.PParabolic.FunctionSpaces.Internal.BochnerFoundations.bochner_holder_dual_pairing {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (μ : Measure α) (q r : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    [ENNReal.HolderConjugate q r] (u : Lp X q μ) (ℓ : Lp (StrongDual ℝ X) r μ) :
    Integrable (fun t => ℓ t (u t)) μ ∧
      |∫ t, ℓ t (u t) ∂μ| ≤ ‖ℓ‖*‖u‖ := by
  let B : X →L[ℝ] StrongDual ℝ X →L[ℝ] ℝ := NormedSpace.inclusionInDoubleDual ℝ X
  have hint : Integrable (fun t => B (u t) (ℓ t)) μ :=
    memLp_one_iff_integrable.mp (B.memLp_of_bilin 1 (Lp.memLp u) (Lp.memLp ℓ))
  refine ⟨hint, ?_⟩
  change |∫ t, B (u t) (ℓ t) ∂μ| ≤ ‖ℓ‖ * ‖u‖
  rw [← B.lpPairing_eq_integral]
  change ‖B.lpPairing μ q r u ℓ‖ ≤ ‖ℓ‖ * ‖u‖
  calc
    ‖B.lpPairing μ q r u ℓ‖ ≤ ‖B.holder 1 u ℓ‖ := by
      change ‖L1.integralCLM' ℝ (B.holder 1 u ℓ)‖ ≤ _
      rw [← L1.integral_eq']
      exact L1.norm_integral_le _
    _ ≤ 1 * ‖u‖ * ‖ℓ‖ :=
      (B.norm_holder_apply_apply_le u ℓ).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (NormedSpace.inclusionInDoubleDual_norm_le ℝ X)
            (norm_nonneg u)) (norm_nonneg ℓ))
    _ = ‖ℓ‖ * ‖u‖ := by rw [one_mul, mul_comm]

theorem _root_.PParabolic.FunctionSpaces.Internal.BochnerFoundations.tendsto_dual_pairings {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (μ : Measure α) (q r : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    [ENNReal.HolderConjugate q r]
    (u : ℕ → Lp X q μ) (u₀ : Lp X q μ)
    (ℓ : ℕ → Lp (StrongDual ℝ X) r μ) (ℓ₀ : Lp (StrongDual ℝ X) r μ)
    (hconv : (Tendsto u atTop (𝓝 u₀) ∧
      ∀ L : StrongDual ℝ (Lp (StrongDual ℝ X) r μ),
        Tendsto (fun k => L (ℓ k)) atTop (𝓝 (L ℓ₀))) ∨
      ((∀ L : StrongDual ℝ (Lp X q μ), Tendsto (fun k => L (u k)) atTop (𝓝 (L u₀))) ∧
        Tendsto ℓ atTop (𝓝 ℓ₀))) :
    Tendsto (fun k => ∫ t, ℓ k t (u k t) ∂μ) atTop (𝓝 (∫ t, ℓ₀ t (u₀ t) ∂μ)) := by
  let B : Lp X q μ →L[ℝ] Lp (StrongDual ℝ X) r μ →L[ℝ] ℝ :=
    (NormedSpace.inclusionInDoubleDual ℝ X).lpPairing μ q r
  have heq (v : Lp X q μ) (L : Lp (StrongDual ℝ X) r μ) :
      B v L = ∫ t, L t (v t) ∂μ :=
    (NormedSpace.inclusionInDoubleDual ℝ X).lpPairing_eq_integral v L
  simp_rw [← heq]
  rcases hconv with ⟨hu, hℓ⟩ | ⟨hu, hℓ⟩
  · exact Wiener.BochnerFoundations.strong_weak_pairing B u ℓ u₀ ℓ₀ hu hℓ
  · exact Wiener.BochnerFoundations.strong_weak_pairing B.flip ℓ u ℓ₀ u₀ hℓ hu


end Wiener.BochnerFoundations
end
