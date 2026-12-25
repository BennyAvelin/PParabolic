/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
public import PParabolic.Equation.Weak.Basic.Profiles
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Analysis.Standard.Measure
public import PParabolic.Regularity.Degenerate.ExponentialSupersolutionTransport
import Mathlib.Tactic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Weak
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
    have hm := (Lp.aestronglyMeasurable (F t - v)).congr hdiff
    rw [dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae hdiff,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal
        (ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ q))) hq hm]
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

end Sections

/-- The L¹-valued spatial sections of the actual local energy field admit
Lebesgue points and inherit the pointwise bounds of the original field. -/
private theorem local_energy_bochner_trace {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : Bornology.IsBounded D) (a b : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G) :
    ∃ F : ℝ → Lp ℝ 1 (PParabolic.FunctionSpaces.spatialMeasure D),
      IntegrableOn F (Ioo a b) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (F t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => u (x,t)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        Tendsto (fun r : ℝ => ⨍ s in closedBall t r,
          ‖(Ioo a b).indicator F s - F t‖) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ * ∫⁻ v in Ioo 0 h,
          eLpNorm (fun x => u (x,t+v)-u (x,t)) 1 (PParabolic.FunctionSpaces.spatialMeasure D))
          (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ * ∫⁻ v in Ioo 0 h,
          eLpNorm (fun x => u (x,t-v)-u (x,t)) 1 (PParabolic.FunctionSpaces.spatialMeasure D))
          (𝓝[>] 0) (𝓝 0)) ∧
      (∀ m M : ℝ, (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, m ≤ u z ∧ u z ≤ M) →
        ∀ᵐ t ∂volume.restrict (Ioo a b),
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, m ≤ (F t : PParabolic.Space n → ℝ) x ∧
            (F t : PParabolic.Space n → ℝ) x ≤ M) ∧
      (∀ F' : ℝ → Lp ℝ 1 (PParabolic.FunctionSpaces.spatialMeasure D),
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          (F' t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => u (x,t)) →
        F' =ᵐ[volume.restrict (Ioo a b)] F) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let ν : Measure ℝ := volume.restrict (Ioo a b)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    change IsFiniteMeasure (μ.prod ν)
    infer_instance
  have hu : MemLp u 1 (μ.prod ν) := by
    apply memLp_one_iff_integrable.mpr
    exact hE.value_memLp.integrable (Fact.out : 1 ≤ p.q)
  obtain ⟨F, hF, hsec⟩ := exists_lp_sections (μ := μ) (ν := ν) (1 : ℝ≥0∞)
    (by simp) u hu
  have hFi : IntegrableOn F (Ioo a b) := memLp_one_iff_integrable.mp hF
  have hind : Integrable ((Ioo a b).indicator F) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hFi
  have hleb := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hind.locallyIntegrable 0
  have hleb' := ae_restrict_of_ae hleb (s := Ioo a b)
  have hside := ae_restrict_of_ae (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.ae_one_sided_averaged_norm_traces
    ((Ioo a b).indicator F) hind.locallyIntegrable) (s := Ioo a b)
  refine ⟨F, hFi, hsec, ?_, ?_, ?_⟩
  · filter_upwards [hsec, hleb', hside, ae_restrict_mem measurableSet_Ioo] with t hsecT hl hsideT ht
    refine ⟨?_, ?_, ?_⟩
    · have hh := hl (fun _ => t) id tendsto_id (Filter.Eventually.of_forall (fun r => by simp))
      simpa only [id_eq, indicator_of_mem ht] using hh
    · have hnorm (v : ℝ) (hv : v ∈ Ioo a b)
          (hfv : (F v : PParabolic.Space n → ℝ) =ᵐ[μ] fun x => u (x,v)) :
          eLpNorm (fun x => u (x,v)-u (x,t)) 1 μ =
            ‖(Ioo a b).indicator F v-(Ioo a b).indicator F t‖ₑ := by
        rw [indicator_of_mem hv, indicator_of_mem ht, Lp.enorm_def]
        apply eLpNorm_congr_ae
        filter_upwards [hfv,hsecT,Lp.coeFn_sub (F v) (F t)] with x hx hy hh
        simp only [hh, Pi.sub_apply, hx, hy]
      have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, h < min (t-a) (b-t) :=
        (eventually_lt_nhds (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2))).filter_mono nhdsWithin_le_nhds
      apply hsideT.1.congr'
      filter_upwards [hsmall] with h hh
      congr 1
      apply lintegral_congr_ae
      have hmaps : MapsTo (fun v : ℝ => t+v) (Ioo 0 h) (Ioo a b) := by
        intro v hv
        constructor <;> linarith only [ht.1,hv.1,hv.2,lt_of_lt_of_le hh (min_le_right _ _)]
      have hmp := (measurePreserving_add_left (volume : Measure ℝ) t).quasiMeasurePreserving.restrict hmaps
      filter_upwards [hmp.ae hsec,ae_restrict_mem measurableSet_Ioo] with v hv hvI
      exact (hnorm _ (hmaps hvI) hv).symm
    · have hnorm (v : ℝ) (hv : v ∈ Ioo a b)
          (hfv : (F v : PParabolic.Space n → ℝ) =ᵐ[μ] fun x => u (x,v)) :
          eLpNorm (fun x => u (x,v)-u (x,t)) 1 μ =
            ‖(Ioo a b).indicator F v-(Ioo a b).indicator F t‖ₑ := by
        rw [indicator_of_mem hv, indicator_of_mem ht, Lp.enorm_def]
        apply eLpNorm_congr_ae
        filter_upwards [hfv,hsecT,Lp.coeFn_sub (F v) (F t)] with x hx hy hh
        simp only [hh, Pi.sub_apply, hx, hy]
      have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, h < min (t-a) (b-t) :=
        (eventually_lt_nhds (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2))).filter_mono nhdsWithin_le_nhds
      apply hsideT.2.congr'
      filter_upwards [hsmall] with h hh
      congr 1
      apply lintegral_congr_ae
      have hmaps : MapsTo (fun v : ℝ => t-v) (Ioo 0 h) (Ioo a b) := by
        intro v hv
        constructor <;> linarith only [ht.2,hv.1,hv.2,lt_of_lt_of_le hh (min_le_left _ _)]
      have hmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) t).quasiMeasurePreserving.restrict hmaps
      filter_upwards [hmp.ae hsec,ae_restrict_mem measurableSet_Ioo] with v hv hvI
      exact (hnorm _ (hmaps hvI) hv).symm
  · intro m M hbound
    have hs := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hbound
    filter_upwards [hsec, hs] with t hFt ht
    filter_upwards [hFt, ht] with x hx hxu
    simpa only [hx] using hxu
  · intro F' hF'
    filter_upwards [hsec, hF'] with t ht ht'
    apply Lp.ext
    exact ht'.trans ht.symm

/-- The L¹ trace is formed from the original local weak solution and its
actual spatial sections, with one-sided Lebesgue traces and inherited bounds. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.weak_solution_bochner_trace {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSolution p U u)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDc : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hDU : closure D ×ˢ Icc a b ⊆ U) :
    ∃ F : ℝ → Lp ℝ 1 (PParabolic.FunctionSpaces.spatialMeasure D),
      IntegrableOn F (Ioo a b) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (F t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => u (x,t)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        Tendsto (fun r : ℝ => ⨍ s in closedBall t r,
          ‖(Ioo a b).indicator F s - F t‖) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ * ∫⁻ v in Ioo 0 h,
          eLpNorm (fun x => u (x,t+v)-u (x,t)) 1 (PParabolic.FunctionSpaces.spatialMeasure D))
          (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ * ∫⁻ v in Ioo 0 h,
          eLpNorm (fun x => u (x,t-v)-u (x,t)) 1 (PParabolic.FunctionSpaces.spatialMeasure D))
          (𝓝[>] 0) (𝓝 0)) ∧
      (∀ m M : ℝ, (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, m ≤ u z ∧ u z ≤ M) →
        ∀ᵐ t ∂volume.restrict (Ioo a b),
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, m ≤ (F t : PParabolic.Space n → ℝ) x ∧
            (F t : PParabolic.Space n → ℝ) x ≤ M) ∧
      (∀ F' : ℝ → Lp ℝ 1 (PParabolic.FunctionSpaces.spatialMeasure D),
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          (F' t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => u (x,t)) →
        F' =ᵐ[volume.restrict (Ioo a b)] F) := by
  obtain ⟨G, hG, _⟩ := hu.2
  have hclosure : closure (PParabolic.spaceTimeCylinder D a b) = closure D ×ˢ Icc a b := by
    rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hab.ne]
  have hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G := hG.2 D hD a b hab
    (by rw [hclosure]; exact hDc.prod isCompact_Icc) (by rwa [hclosure])
  exact Wiener.LocalEnergy.Weak.local_energy_bochner_trace p D (hDc.isBounded.subset subset_closure) a b u G hE

end Wiener.LocalEnergy.Weak
