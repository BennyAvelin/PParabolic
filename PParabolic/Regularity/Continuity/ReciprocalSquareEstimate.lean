/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Exponent
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Regularity.Continuity.CappedEnergyAtL1Trace
import PParabolic.Regularity.Continuity.TranslatedLowerTruncationEnergy
import PParabolic.Regularity.Continuity.AveragedTraceGoodSlices
import PParabolic.Regularity.Continuity.PerronLegacy.CutoffPair
import PParabolic.Regularity.Continuity.BackgroundBochnerTrace
import PParabolic.Equation.Scaling.Measure
import Mathlib.Tactic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Regularity
end Wiener.Resolutivity.Regularity

public section
noncomputable section

namespace Wiener.Resolutivity.Regularity

open Set MeasureTheory Filter Wiener.LocalEnergy
open scoped ENNReal NNReal Topology

set_option linter.dupNamespace false in
@[expose] def _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube {n : ℕ} (r : ℝ) (y : PParabolic.Space n) : Set (PParabolic.Space n) :=
  {x | ∀ i, |x i-y i| < r}

set_option linter.dupNamespace false in
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball {n : ℕ} (_hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    (y : PParabolic.Space n) :
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube r y = Metric.ball y r := by
  ext x
  change (∀ i, |x i-y i| < r) ↔ dist x y < r
  rw [dist_pi_lt_iff hr]
  simp only [Real.dist_eq]

end Wiener.Resolutivity.Regularity


/- Local Bochner-section and differentiation lemmas used in the proof. -/
namespace Wiener.LocalEnergy.Weak
open Set MeasureTheory Filter Wiener.LocalEnergy
open scoped ENNReal NNReal Topology
open Metric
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

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.dr86_local_energy_bochner_trace {n : ℕ} (p : PParabolic.Exponent)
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
  obtain ⟨F, hF, hsec⟩ := Wiener.LocalEnergy.Weak.exists_lp_sections (μ := μ) (ν := ν) (1 : ℝ≥0∞)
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


end Wiener.LocalEnergy.Weak

namespace Wiener.Resolutivity.Regularity
open Set MeasureTheory Filter Wiener.LocalEnergy
open scoped ENNReal NNReal Topology
open Wiener.LocalEnergy.Degenerate
open ContinuousLinearMap
open scoped Convolution

private theorem perronRampClamp_lipschitz :
    LipschitzWith 1 PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp := by
  change LipschitzWith 1 (fun s => max 0 (min s 1))
  simpa only [id_eq] using (LipschitzWith.id.min_const (1:ℝ)).const_max (0:ℝ)


private theorem perronRampClamp_range (s : ℝ) :
    0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp s ∧ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp s ≤ 1 := by
  simp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp]
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_right _ _)


private theorem perronRampClamp_eq_one {s : ℝ} (hs : 1 ≤ s) :
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp s = 1 := by
  simp [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp, hs]


private theorem perronRampClamp_eq_zero {s : ℝ} (hs : s ≤ 0) :
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp s = 0 := by
  simp [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp, hs]


private theorem perron_affineRamp_lipschitz {a b : ℝ} (hab : a < b) :
    LipschitzWith (Real.toNNReal (1/(b-a)))
      (fun t : ℝ => PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp ((t-a)/(b-a))) := by
  have hlin : LipschitzWith (Real.toNNReal (1/(b-a)))
      (fun t : ℝ => (t-a)/(b-a)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hg : 0 < b-a := sub_pos.mpr hab
    rw [Real.dist_eq, Real.dist_eq]
    have hdiff : (x-a)/(b-a) - (y-a)/(b-a) = (x-y)/(b-a) := by ring
    rw [hdiff, abs_div, abs_of_pos hg,
      Real.coe_toNNReal (1/(b-a)) (by positivity)]
    have heq : |x-y|/(b-a) = (1/(b-a))*|x-y| := by ring
    rw [heq]
  simpa only [one_mul, Function.comp_def] using perronRampClamp_lipschitz.comp hlin


private theorem perronSpatialRamp_range {n : ℕ} (x₀ : PParabolic.Space n)
    (R' R'' : ℝ) (x : PParabolic.Space n) :
    0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R'' x ∧ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R'' x ≤ 1 :=
  perronRampClamp_range _


private theorem perronSpatialRamp_lipschitz {n : ℕ} (x₀ : PParabolic.Space n)
    {R' R'' : ℝ} (hRR : R' < R'') :
    LipschitzWith (Real.toNNReal (1/(R''-R')))
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R'') := by
  have hneg : LipschitzWith 1 (fun s : ℝ => -s) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [id_eq, dist_neg_neg] using (LipschitzWith.id.dist_le_mul x y)
  have hlin := perron_affineRamp_lipschitz (a := -R'') (b := -R') (by linarith)
  have hdist : LipschitzWith 1 (fun x : PParabolic.Space n => dist x x₀) :=
    LipschitzWith.dist_left x₀
  have hcomp := hlin.comp (hneg.comp hdist)
  have hgap : -R' - -R'' = R'' - R' := by ring
  have hcoef : Real.toNNReal (1/(-R'-(-R''))) = Real.toNNReal (1/(R''-R')) := by
    rw [hgap]
  have hfun : (fun x : PParabolic.Space n => PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp
      ((-dist x x₀ - -R'')/(-R'-(-R'')))) = PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R'' := by
    funext x
    simp [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp, hgap]
    ring_nf
  have hcomp' : LipschitzWith (Real.toNNReal (1/(R''-R')))
      (fun x : PParabolic.Space n => PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronRampClamp
        ((-dist x x₀ - -R'')/(-R'-(-R'')))) := by
    simpa only [Function.comp_def, one_mul, mul_one, hcoef] using hcomp
  rw [hfun] at hcomp'
  exact hcomp'


private theorem perronSpatialRamp_eq_one {n : ℕ} (x₀ : PParabolic.Space n)
    {R' R'' : ℝ} (hRR : R' < R'') {x : PParabolic.Space n} (hx : dist x x₀ ≤ R') :
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R'' x = 1 := by
  apply perronRampClamp_eq_one
  rw [le_div_iff₀ (sub_pos.mpr hRR)]
  linarith


private theorem perronSpatialRamp_support {n : ℕ} (x₀ : PParabolic.Space n)
    {R' R'' : ℝ} (hRR : R' < R'') :
    Function.support (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R'') ⊆ Metric.ball x₀ R'' := by
  intro x hx
  rw [Metric.mem_ball]
  by_contra hnot
  have hnum : R''-dist x x₀ ≤ 0 := by linarith
  have harg : (R''-dist x x₀)/(R''-R') ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hnum (sub_nonneg.mpr hRR.le)
  have hzero := perronRampClamp_eq_zero harg
  exact hx (by simpa [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp] using hzero)


private theorem perronSpatialRamp_hasCompactSupport {n : ℕ} (x₀ : PParabolic.Space n)
    {R' R'' : ℝ} (hRR : R' < R'') :
    HasCompactSupport (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R'') := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ R'')
  intro x hx
  exact Metric.ball_subset_closedBall (perronSpatialRamp_support x₀ hRR hx)


private theorem perron_spatial_smoothing_preserves_lipschitz {n : ℕ}
    {f : PParabolic.Space n → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hc : HasCompactSupport f) (p : PParabolic.Exponent) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
    LipschitzWith L (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f) := by
  let κ := PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r
  have hmem : MemLp f p.q volume := hf.continuous.memLp_of_hasCompactSupport hc
  have hκc : Continuous κ := (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n r).continuous
  have hκs : HasCompactSupport κ := PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n r
  have hκ0 : ∀ z, 0 ≤ κ z := PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg n r
  have hκi : ∫ z, κ z = 1 := PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel n r
  have hI (x : PParabolic.Space n) : Integrable (fun z => κ z*f (x-z)) :=
    PParabolic.Analysis.Internal.SpatialLpMollification.convolutionExists_of_memLp p hmem hκc hκs x
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let H : PParabolic.Space n → ℝ := fun z => f (z+x-y)-f z
  have hshift : Continuous (fun z : PParabolic.Space n => z+x-y) :=
    (continuous_id.add continuous_const).sub continuous_const
  have hHcont : Continuous H := (hf.continuous.comp hshift).sub hf.continuous
  have hHmeas : AEStronglyMeasurable H volume := hHcont.aestronglyMeasurable
  have hHbound (z : PParabolic.Space n) : dist (H z) 0 ≤ (L:ℝ)*dist x y := by
    have hz : dist (z+x-y) z = dist x y := by
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    calc
      dist (H z) 0 = dist (f (z+x-y)) (f z) := by simp [H, dist_eq_norm]
      _ ≤ (L:ℝ)*dist (z+x-y) z := hf.dist_le_mul (z+x-y) z
      _ = (L:ℝ)*dist x y := by rw [hz]
  have hIxy :
      PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f x-PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f y =
        (κ ⋆[lsmul ℝ ℝ, volume] H) y := by
    change (∫ z, κ z*f (x-z))-(∫ z, κ z*f (y-z)) =
      ∫ z, κ z*H (y-z)
    rw [← integral_sub (hI x) (hI y)]
    apply integral_congr_ae
    filter_upwards with z
    simp only [H]
    ring_nf
  have hsupport : Function.support κ ⊆ Metric.ball (0 : PParabolic.Space n) (2*r.val) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    exact (PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero r hz).trans_lt
      (by linarith [r.property])
  have hb := dist_convolution_le (g := H) (x₀ := y) (R := 2*r.val)
      (ε := (L:ℝ)*dist x y) (z₀ := 0)
      (mul_nonneg (NNReal.coe_nonneg L) (dist_nonneg)) hsupport hκ0 hκi hHmeas
      (fun z _hz => hHbound z)
  have hdist : dist (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f x)
      (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f y) =
        dist (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f x-
          PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f y) 0 := by
    rw [dist_eq_norm, dist_eq_norm]
    simp
  rw [← hIxy] at hb
  rw [hdist]
  exact hb


private theorem perron_spatialSmoothing_range {n : ℕ} (p : PParabolic.Exponent)
    {f : PParabolic.Space n → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius)
    (x : PParabolic.Space n) :
    0 ≤ PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f x ∧
      PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f x ≤ 1 := by
  let κ := PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r
  have hmem : MemLp f p.q volume := hf.memLp_of_hasCompactSupport hc
  have hκc : Continuous κ := PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n r |>.continuous
  have hκs : HasCompactSupport κ := PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n r
  have hκi : Integrable κ := hκc.integrable_of_hasCompactSupport hκs
  have hi : Integrable (fun z => κ z * f (x-z)) :=
    PParabolic.Analysis.Internal.SpatialLpMollification.convolutionExists_of_memLp p hmem hκc hκs x
  constructor
  · change 0 ≤ ∫ z, κ z * f (x-z)
    exact integral_nonneg (fun z => mul_nonneg
      (PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg n r z) (hf01 (x-z)).1)
  · change (∫ z, κ z * f (x-z)) ≤ 1
    calc
      (∫ z, κ z * f (x-z)) ≤ ∫ z, κ z := by
        apply integral_mono hi hκi
        intro z
        exact mul_le_of_le_one_right
          (PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg n r z) (hf01 (x-z)).2
      _ = 1 := PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel n r


private theorem perron_spatialSmoothing_compact {n : ℕ} {f : PParabolic.Space n → ℝ}
    (hc : HasCompactSupport f) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
    HasCompactSupport (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f) := by
  exact (PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n r).convolution
    (L := lsmul ℝ ℝ) hc


private theorem perronSmoothCutoffSpatial_properties {n : ℕ} (p : PParabolic.Exponent)
    (x₀ : PParabolic.Space n) {R' R'' : ℝ} (hRR : R' < R'')
    (δ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
    ContDiff ℝ (⊤ : ℕ∞) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffSpatial x₀ R' R'' δ) ∧
    HasCompactSupport (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffSpatial x₀ R' R'' δ) ∧
    (∀ x, 0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffSpatial x₀ R' R'' δ x ∧
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffSpatial x₀ R' R'' δ x ≤ 1) ∧
    LipschitzWith (Real.toNNReal (1/(R''-R')))
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffSpatial x₀ R' R'' δ) := by
  let f := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R''
  have hf : LipschitzWith (Real.toNNReal (1/(R''-R'))) f :=
    perronSpatialRamp_lipschitz x₀ hRR
  have hc : HasCompactSupport f := perronSpatialRamp_hasCompactSupport x₀ hRR
  have hmem : MemLp f p.q volume := hf.continuous.memLp_of_hasCompactSupport hc
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ f) :=
    PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth p hmem δ
  have hcs : HasCompactSupport (PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ f) :=
    perron_spatialSmoothing_compact hc δ
  have h01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := perronSpatialRamp_range x₀ R' R''
  have hrange := perron_spatialSmoothing_range p hf.continuous hc h01 δ
  have hlip := perron_spatial_smoothing_preserves_lipschitz hf hc p δ
  exact ⟨hsm,hcs,hrange,hlip⟩


private theorem perron_smoothSpatialGradient_norm_le {n : ℕ} {f : PParabolic.Space n → ℝ}
    {L : ℝ≥0} (hLip : LipschitzWith L f) (x : PParabolic.Space n) :
    ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖ ≤ (n:ℝ)*(L:ℝ) := by
  have hDf : ‖fderiv ℝ f x‖ ≤ (L:ℝ) := norm_fderiv_le_of_lipschitz ℝ hLip
  have hcoord (i : Fin n) : |fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)| ≤ (L:ℝ) := by
    have hdir : ‖PParabolic.FunctionSpaces.Internal.basisVec i‖ ≤ 1 := by simp [PParabolic.FunctionSpaces.Internal.basisVec, Pi.norm_single]
    calc
      |fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)| = ‖fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)‖ := by
        rw [Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ f x‖ * ‖PParabolic.FunctionSpaces.Internal.basisVec i‖ := (fderiv ℝ f x).le_opNorm _
      _ ≤ (L:ℝ) * 1 := mul_le_mul hDf hdir (norm_nonneg _) (by positivity)
      _ = (L:ℝ) := by ring
  calc
    ‖PParabolic.FunctionSpaces.smoothSpatialGradient f x‖ =
        ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i))‖ := rfl
    _ ≤ ∑ i : Fin n, |fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)| := PParabolic.FunctionSpaces.Internal.norm_ofVec_le_sum_abs _
    _ ≤ ∑ _i : Fin n, (L:ℝ) := Finset.sum_le_sum fun i _ => hcoord i
    _ = (n:ℝ)*(L:ℝ) := by simp


private theorem perron_spatialSmoothing_support_bound {n : ℕ}
    (p : PParabolic.Exponent) {f : PParabolic.Space n → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) (x₀ : PParabolic.Space n) {R : ℝ}
    (hfs : Function.support f ⊆ Metric.ball x₀ R) :
    Function.support (PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f) ⊆
      Metric.ball x₀ (R+r.val) := by
  have hmem : MemLp f p.q volume := hf.memLp_of_hasCompactSupport hc
  intro x hx
  obtain ⟨v,hv,z,hz,hsum⟩ := support_convolution_subset
    (L := lsmul ℝ ℝ) hx
  change PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r v ≠ 0 at hv
  rw [Metric.mem_ball]
  rw [← hsum]
  calc
    dist (v+z) x₀ ≤ dist (v+z) z + dist z x₀ := dist_triangle _ _ _
    _ = dist v 0 + dist z x₀ := by
      have heq : dist (v+z) z = dist v 0 := by
        simpa only [zero_add] using (dist_add_right v 0 z)
      rw [heq]
    _ < r.val + R := by
      have hvnorm : dist v 0 ≤ r.val := by
        simpa only [dist_zero_right] using
          (PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero r hv)
      exact add_lt_add_of_le_of_lt hvnorm (Metric.mem_ball.mp (hfs hz))
    _ = R+r.val := by ring


private theorem perron_spatialSmoothing_eq_one_of_plateau {n : ℕ}
    (p : PParabolic.Exponent) {f : PParabolic.Space n → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    {x₀ : PParabolic.Space n} {R : ℝ} (hone : ∀ y, dist y x₀ ≤ R → f y = 1)
    (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) (x : PParabolic.Space n)
    (hx : dist x x₀ + r.val ≤ R) :
    PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f x = 1 := by
  have hmem : MemLp f p.q volume := hf.memLp_of_hasCompactSupport hc
  have hκc : Continuous (PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r) :=
    (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n r).continuous
  have hκs : HasCompactSupport (PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r) :=
    PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n r
  have hi : Integrable (fun z => PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r z*f (x-z)) :=
    PParabolic.Analysis.Internal.SpatialLpMollification.convolutionExists_of_memLp p hmem hκc hκs x
  have hcongr : (fun z => PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r z*f (x-z)) =ᵐ[volume]
      (fun z => PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r z) := by
    filter_upwards with z
    by_cases hk : PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r z = 0
    · simp [hk]
    · have hz := PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero r hk
      have hdist : dist (x-z) x₀ ≤ R := by
        calc
          dist (x-z) x₀ ≤ dist (x-z) x + dist x x₀ := dist_triangle _ _ _
          _ = dist z 0 + dist x x₀ := by
            have hsub : dist (x-z) x = dist z 0 := by
              rw [dist_eq_norm, dist_eq_norm]
              have heq : x-z-x = -z := by abel
              rw [heq, norm_neg]
              simp
            rw [hsub]
          _ ≤ r.val + dist x x₀ := by
            have hznorm : dist z 0 ≤ r.val := by
              simpa only [dist_zero_right] using hz
            exact add_le_add hznorm (le_rfl)
          _ ≤ R := by linarith only [hx]
      rw [hone (x-z) hdist]
      simp only [mul_one]
  change (∫ z, PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r z*f (x-z)) = 1
  rw [integral_congr_ae hcongr, PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel]


private theorem perron_smoothSpatialCutoff_tsupport {n : ℕ} (p : PParabolic.Exponent)
    (x₀ : PParabolic.Space n) (R' R'' : ℝ) (hRR : R'<R'')
    (δ : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
    tsupport (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffSpatial x₀ R' R'' δ) ⊆
      Metric.closedBall x₀ (R''+δ.val) := by
  have hLip := perronSpatialRamp_lipschitz x₀ hRR
  have hc := perronSpatialRamp_hasCompactSupport x₀ hRR
  have hsup := perron_spatialSmoothing_support_bound p hLip.continuous hc δ x₀
    (perronSpatialRamp_support x₀ hRR)
  change tsupport (PParabolic.Analysis.Internal.SpatialLpMollification.smooth δ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp x₀ R' R'')) ⊆ _
  exact closure_minimal (hsup.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall

end Wiener.Resolutivity.Regularity

namespace Wiener.Resolutivity.Regularity
open Set MeasureTheory Filter Wiener.LocalEnergy
open scoped ENNReal NNReal Topology
open Wiener.LocalEnergy.Degenerate

private theorem dr86_spatial_cutoff {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (alpha rho : ℝ) (halpha : 0 < alpha) (halpha1 : alpha < 1)
    (hrho : 0 < rho) (y : PParabolic.Space n) :
    let sigma := alpha/(8*(n:ℝ))
    ∃ Cn : ℝ, Cn = 3*(n:ℝ) ∧ 0 < Cn ∧
      ∃ phi : PParabolic.Space n → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) phi ∧ HasCompactSupport phi ∧
        (∀ x, 0 ≤ phi x ∧ phi x ≤ 1) ∧
        (∀ x ∈ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ((1-sigma)*rho) y, phi x = 1) ∧
        tsupport phi ⊆ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y ∧
        (∀ x, x ∉ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y → phi x = 0) ∧
        ∃ L : NNReal, LipschitzWith L phi ∧
          (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi x‖ ≤ Cn/(sigma*rho)) := by
  dsimp only
  let sigma : ℝ := alpha/(8*(n:ℝ))
  let r0 : ℝ := (1-sigma)*rho
  let R' : ℝ := r0+sigma*rho/3
  let R'' : ℝ := r0+2*sigma*rho/3
  have hn' : (0:ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 1) hn)
  have hsigma : 0 < sigma := by dsimp [sigma]; positivity
  have hsigma8 : sigma < 1/8 := by
    dsimp [sigma]
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < 8*(n:ℝ))]
    nlinarith [halpha1, hn1]
  have hone : 0 < 1-sigma := by linarith
  have hr0 : 0 < r0 := by dsimp [r0]; positivity
  have hRR : R' < R'' := by
    dsimp [R',R'']; nlinarith [hsigma,hrho]
  have hR' : 0 ≤ R' := le_of_lt (by dsimp [R']; positivity)
  let delta : PParabolic.Analysis.Internal.SpatialLpMollification.Radius := ⟨sigma*rho/6, by positivity⟩
  let phi : PParabolic.Space n → ℝ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSmoothCutoffSpatial y R' R'' delta
  have hprop := perronSmoothCutoffSpatial_properties p y hRR delta
  have hLipRamp : LipschitzWith (Real.toNNReal (1/(R''-R')))
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp y R' R'') := perronSpatialRamp_lipschitz y hRR
  have hRampCompact : HasCompactSupport (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp y R' R'') :=
    perronSpatialRamp_hasCompactSupport y hRR
  have hRampCont : Continuous (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp y R' R'') := hLipRamp.continuous
  have hPlateauRamp : ∀ z, dist z y ≤ R' → PParabolic.Regularity.Internal.LocalEnergy.Degenerate.perronSpatialRamp y R' R'' z = 1 :=
    fun z hz => perronSpatialRamp_eq_one y hRR hz
  have hmargin : ∀ x, dist x y ≤ r0 → dist x y + delta.val ≤ R' := by
    intro x hx
    dsimp [R',r0,delta,sigma]
    nlinarith
  have hplateau : ∀ x, dist x y ≤ r0 → phi x = 1 := by
    intro x hx
    dsimp [phi]
    exact perron_spatialSmoothing_eq_one_of_plateau p hRampCont hRampCompact
      hPlateauRamp delta x (hmargin x hx)
  have hsupport0 : tsupport phi ⊆ Metric.closedBall y (R''+delta.val) := by
    dsimp [phi]
    exact perron_smoothSpatialCutoff_tsupport p y R' R'' hRR delta
  have houter : R''+delta.val < rho := by
    dsimp [R'',r0,delta,sigma]
    nlinarith [halpha,halpha1,hrho,hn']
  have hsupport : tsupport phi ⊆ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y := by
    intro x hx
    have hxball : dist x y ≤ R''+delta.val := hsupport0 hx
    have hxopen : dist x y < rho := lt_of_le_of_lt hxball houter
    have hballcube := (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn hrho y).symm
    exact hballcube ▸ Metric.mem_ball.mpr hxopen
  have houtside : ∀ x, x ∉ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y → phi x = 0 := by
    intro x hx
    by_contra hne
    have hxsup : x ∈ tsupport phi := subset_tsupport phi hne
    exact hx (hsupport hxsup)
  have hplateau' : ∀ x ∈ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube r0 y, phi x = 1 := by
    intro x hx
    have hxball : dist x y < r0 := by
      have hballcube := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn hr0 y
      exact Metric.mem_ball.mp (hballcube ▸ hx)
    exact hplateau x hxball.le
  have hgrad : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi x‖ ≤
      (n:ℝ)*(Real.toNNReal (1/(R''-R')):ℝ) := by
    intro x
    exact perron_smoothSpatialGradient_norm_le hprop.2.2.2 x
  have hgap : R''-R' = sigma*rho/3 := by dsimp [R',R'']; ring
  have hgrad' : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi x‖ ≤ (3*(n:ℝ))/(sigma*rho) := by
    intro x
    have hx := hgrad x
    rw [hgap, Real.coe_toNNReal _ (by positivity)] at hx
    calc
      _ ≤ (n:ℝ)*(1/(sigma*rho/3)) := hx
      _ = 3*(n:ℝ)/(sigma*rho) := by field_simp
  refine ⟨3*(n:ℝ), rfl, by positivity, phi, hprop.1, hprop.2.1, hprop.2.2.1,
    hplateau', hsupport, houtside, ?_⟩
  refine ⟨Real.toNNReal (1/(R''-R')), hprop.2.2.2, ?_⟩
  simpa [sigma] using hgrad'

end Wiener.Resolutivity.Regularity

namespace Wiener.Resolutivity.Regularity
open Set MeasureTheory Filter Wiener.LocalEnergy
open scoped ENNReal NNReal Topology

/- Fixed cutoffs and constants, actual Bochner slices of the source solution,
and a decreasing sequence of nonnegative slices converging to the prescribed
trace. -/
private theorem dr86_step1_data (n : ℕ) (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (alpha : ℝ) (halpha : 0 < alpha) (halpha1 : alpha < 1)
    (Cp : ℝ) (hCp : 0 < Cp) :
      let Cn : ℝ := 3*(n:ℝ)
      let sigma : ℝ := alpha/(8*(n:ℝ))
      let ell : ℝ := alpha/16
      let delta0 : ℝ := min (1/2) (alpha*sigma^p.val/(8*Cp*Cn^p.val))
      0 < ell ∧ ell < 1 ∧
      ∀ (M rho : ℝ), 0 < M → 0 < rho →
        let T : ℝ := delta0*M^(2-p.val)*rho^p.val
        ∀ (s : ℝ) (y : PParabolic.Space n) (U : Set (PParabolic.Space n × ℝ))
          (u : PParabolic.Space n × ℝ → ℝ), IsOpen U →
          PParabolic.IsWeakSupersolution p U u →
          closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*rho) y) ×ˢ Icc s (s+T) ⊆ U →
          (∀ᵐ z ∂volume.restrict
            (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*rho) y ×ˢ Ioo s (s+T)), 0 ≤ u z) →
          (let D := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y
            ∀ (f : PParabolic.Space n → ℝ), Integrable f (volume.restrict D) →
              Tendsto (fun r : ℝ => (ENNReal.ofReal r)⁻¹ *
                ∫⁻ t in Ioo s (s+r), ∫⁻ x, ‖u (x,t)-f x‖ₑ ∂(volume.restrict D))
                (𝓝[>] 0) (𝓝 0) →
              alpha*(volume D).toReal ≤
                volume.real (D ∩ {x | M ≤ f x}) →
              ∃ phi : PParabolic.Space n → ℝ,
                ContDiff ℝ (⊤ : ℕ∞) phi ∧ HasCompactSupport phi ∧
                (∀ x, 0 ≤ phi x ∧ phi x ≤ 1) ∧
                (∀ x ∈ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ((1-sigma)*rho) y, phi x = 1) ∧
                tsupport phi ⊆ D ∧ (∀ x, x ∉ D → phi x = 0) ∧
                ∃ L : NNReal, LipschitzWith L phi ∧
                  (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi x‖ ≤ Cn/(sigma*rho)) ∧
                ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
                  PParabolic.IsWeakSupersolutionWith p U u G ∧
                ∃ F : ℝ → Lp ℝ 1 (volume.restrict D),
                  IntegrableOn F (Ioo s (s+T)) ∧
                  (∀ᵐ t ∂volume.restrict (Ioo s (s+T)),
                    (F t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
                      fun x => u (x,t)) ∧
                  ∃ Good : Set ℝ,
                    (∀ᵐ t ∂volume.restrict (Ioo s (s+T)), t ∈ Good) ∧
                    (∀ t ∈ Good,
                      s < t ∧ t < s+T ∧
                      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
                        ∫⁻ v in Ioo 0 h,
                          eLpNorm (fun x => u (x,t+v)-u (x,t)) 1
                            (volume.restrict D)) (𝓝[>] 0) (𝓝 0) ∧
                      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
                        ∫⁻ v in Ioo 0 h,
                          eLpNorm (fun x => u (x,t-v)-u (x,t)) 1
                            (volume.restrict D)) (𝓝[>] 0) (𝓝 0) ∧
                      Integrable (fun x => u (x,t)) (volume.restrict D) ∧
                      ∀ᵐ x ∂volume.restrict D, 0 ≤ u (x,t)) ∧
                    (∀ᵐ x ∂volume.restrict D, 0 ≤ f x) ∧
                    ∃ ti : ℕ → ℝ, StrictAnti ti ∧
                      Tendsto ti atTop (𝓝 s) ∧
                      (∀ i, ti i ∈ Good ∧ s < ti i ∧ ti i < s+T ∧
                        Integrable (fun x => u (x,ti i))
                          (volume.restrict D)) ∧
                      Tendsto (fun i => ∫ x, |u (x,ti i)-f x|
                        ∂(volume.restrict D)) atTop (𝓝 0)) := by
  dsimp only
  refine ⟨by positivity, by nlinarith [halpha1], ?_⟩
  intro M rho hM hrho s y U u hU hu hcover hnon f hf htrace hshare
  let D := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y
  let Cn : ℝ := 3*(n:ℝ)
  let sigma : ℝ := alpha/(8*(n:ℝ))
  let ell : ℝ := alpha/16
  let delta0 : ℝ := min (1/2) (alpha*sigma^p.val/(8*Cp*Cn^p.val))
  let T : ℝ := delta0*M^(2-p.val)*rho^p.val
  have hn' : (0:ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 1) hn)
  have hCn : 0 < Cn := by dsimp [Cn]; positivity
  have hsigma : 0 < sigma := by dsimp [sigma]; positivity
  have hsigma1 : sigma < 1 := by
    dsimp [sigma]
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < 8*(n:ℝ))]
    nlinarith [halpha1,hn1]
  have hell : 0 < ell ∧ ell < 1/16 := by
    constructor
    · dsimp [ell]; positivity
    · dsimp [ell]; nlinarith [halpha1]
  have hdelta : 0 < delta0 := by
    dsimp [delta0]
    apply lt_min (by norm_num)
    positivity
  have hT : 0 < T := by
    dsimp [T]
    exact mul_pos (mul_pos hdelta (Real.rpow_pos_of_pos hM _))
      (Real.rpow_pos_of_pos hrho _)
  have hDball : D = Metric.ball y rho := by
    exact PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn hrho y
  have hDopen : IsOpen D := hDball ▸ Metric.isOpen_ball
  have hDb : Bornology.IsBounded D := hDball ▸ Metric.isBounded_ball
  have hDfinite : volume D ≠ ∞ := hDb.measure_lt_top.ne
  have hDpos : 0 < volume D := by
    rw [hDball]
    exact Metric.measure_ball_pos volume y hrho
  have hDclosure : closure D ⊆ Metric.closedBall y rho := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    rw [hDball,Metric.mem_ball] at hx
    exact Metric.mem_closedBall.mpr hx.le
  have hDsub : D ⊆ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*rho) y := by
    intro x hx i
    have hx' : x ∈ Metric.ball y rho := hDball ▸ hx
    have hxnorm := Metric.mem_ball.mp hx'
    rw [dist_pi_lt_iff hrho] at hxnorm
    have hxi := hxnorm i
    have hcoord : |x i-y i| < rho := by simpa only [Real.dist_eq] using hxi
    exact lt_of_lt_of_le hcoord (by linarith)
  have hDclosure_sub : closure D ⊆ closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*rho) y) :=
    closure_mono hDsub
  have hcoverD : closure D ×ˢ Icc s (s+T) ⊆ U :=
    (Set.prod_mono hDclosure_sub le_rfl).trans hcover
  have hrawExists :=
    PParabolic.Regularity.Internal.dr1_1_raw_witness_of_weak_supersolution p U hU u hu
  rcases hrawExists with ⟨G,hraw⟩
  have henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D s (s+T) u G :=
    hraw.1.2.2 D hDopen
      ((isCompact_closedBall y rho).of_isClosed_subset isClosed_closure hDclosure)
      s (s+T) (by linarith) hcoverD
  have hBochner := PParabolic.Regularity.Internal.LocalEnergy.Weak.dr86_local_energy_bochner_trace
    p D hDb s (s+T) u G henergy
  rcases hBochner with ⟨F,hFint,hFsec,hFtrace,_,_⟩
  let Good : Set ℝ := {t |
    Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ v in Ioo 0 h,
        eLpNorm (fun x => u (x,t+v)-u (x,t)) 1 (volume.restrict D))
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ v in Ioo 0 h,
        eLpNorm (fun x => u (x,t-v)-u (x,t)) 1 (volume.restrict D))
      (𝓝[>] 0) (𝓝 0)}
  have hGoodTraces : ∀ᵐ t ∂volume.restrict (Ioo s (s+T)), t ∈ Good := by
    filter_upwards [hFtrace] with t ht
    exact ⟨by simpa only [PParabolic.FunctionSpaces.spatialMeasure] using ht.2.1,
      by simpa only [PParabolic.FunctionSpaces.spatialMeasure] using ht.2.2⟩
  have hsectionIntegrable : ∀ᵐ t ∂volume.restrict (Ioo s (s+T)),
      Integrable (fun x => u (x,t)) (volume.restrict D) := by
    filter_upwards [hFsec] with t ht
    have hFint' : Integrable (F t : PParabolic.Space n → ℝ) (PParabolic.FunctionSpaces.spatialMeasure D) := by
      exact memLp_one_iff_integrable.mp (Lp.memLp (F t))
    have huint : Integrable (fun x => u (x,t)) (PParabolic.FunctionSpaces.spatialMeasure D) :=
      hFint'.congr ht
    simpa only [PParabolic.FunctionSpaces.spatialMeasure] using huint
  have hnonD : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo s (s+T)), 0 ≤ u z := by
    apply hnon.filter_mono
    apply ae_mono
    apply Measure.restrict_mono
    · exact Set.prod_mono hDsub le_rfl
    · exact le_rfl
  have huMeas : AEStronglyMeasurable u
      (volume.restrict (D ×ˢ Ioo s (s+T))) := by
    have hDU : D ×ˢ Ioo s (s+T) ⊆ U :=
      (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hcoverD
    exact hraw.1.1.mono_measure (Measure.restrict_mono hDU le_rfl)
  have hGoodSlices := PParabolic.Regularity.Internal.Resolutivity.Regularity.good_slices_of_averaged_L1_trace_euclidean
    hn D s T M alpha Good u f hDopen.measurableSet hDpos hDfinite hT hM
    halpha halpha1 hf huMeas hGoodTraces hshare htrace
  have hnonD' : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo s (s+T)), 0 ≤ u z := hnonD
  rcases hGoodSlices.2 hnonD' with
    ⟨_, hcommon, hfnon, _, ti, hanti, htend, hti, _, _, hseqL1⟩
  have htiGood : ∀ i, ti i ∈ Good ∧ s < ti i ∧ ti i < s+T ∧
      Integrable (fun x => u (x,ti i)) (volume.restrict D) ∧
      (∀ᵐ x ∂volume.restrict D, 0 ≤ u (x,ti i)) := by
    intro i
    rcases hti i with ⟨hGi,hsi,hei,hint,_,_,_,_,_,_,_,_,hnonx,_⟩
    exact ⟨hGi,hsi,hei,hint,hnonx⟩
  obtain ⟨Cn',hCnEq,hCnPos,phi,hphi,hcompact,hphi01,hplateau,hsupport,houtside,
      L,hLip,hgrad⟩ := dr86_spatial_cutoff hn p alpha rho halpha halpha1 hrho y
  have hCnEq' : Cn' = Cn := by simpa [Cn] using hCnEq
  have hCnPos' : 0 < Cn := hCnEq' ▸ hCnPos
  let GoodCommon : Set ℝ := {t | t ∈ Good ∧ s < t ∧ t < s+T ∧
    Integrable (fun x => u (x,t)) (volume.restrict D) ∧
    ∀ᵐ x ∂volume.restrict D, 0 ≤ u (x,t)}
  have hGoodCommon : ∀ᵐ t ∂volume.restrict (Ioo s (s+T)), t ∈ GoodCommon := by
    filter_upwards [hcommon,hsectionIntegrable,
      ae_restrict_mem measurableSet_Ioo] with t ht hint htI
    exact ⟨ht.1,htI.1,htI.2,hint,ht.2⟩
  have htiCommon : ∀ i, ti i ∈ GoodCommon ∧ s < ti i ∧ ti i < s+T ∧
      Integrable (fun x => u (x,ti i)) (volume.restrict D) := by
    intro i
    rcases htiGood i with ⟨hGi,hsi,hei,hint,hnonx⟩
    exact ⟨⟨hGi,hsi,hei,hint,hnonx⟩,hsi,hei,hint⟩
  refine ⟨phi,hphi,hcompact,hphi01,hplateau,?_⟩
  refine ⟨hsupport, houtside, L, hLip, ?_, ?_⟩
  · simpa [hCnEq'] using hgrad
  · refine ⟨G,hraw, F,hFint,hFsec, GoodCommon,hGoodCommon, ?_⟩
    refine ⟨?_, hfnon, ?_⟩
    · intro t ht
      exact ⟨ht.2.1,ht.2.2.1,ht.1.1,ht.1.2,ht.2.2.2.1,ht.2.2.2.2⟩
    · refine ⟨ti,hanti,htend,htiCommon,?_⟩
      exact hseqL1




set_option linter.dupNamespace false in
/-- The endpoint estimate with its named constant, restated so later time-scale
choices use the same `p`-dependent constant. -/
def _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.DR86_DR812_endpoint_property_statement (p : PParabolic.Exponent) : Prop :=
    ∀ (n : ℕ), 1 ≤ n →
      ∀ (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      IsOpen U → PParabolic.IsWeakSupersolutionWith p U u G →
      ∀ (D : Set (PParabolic.Space n)), IsOpen D → Bornology.IsBounded D →
      ∀ (s t k B : ℝ), s < t → 0 < k →
      ∀ (phi : PParabolic.Space n → ℝ), ContDiff ℝ (⊤ : ℕ∞) phi →
        (∃ L : NNReal, LipschitzWith L phi) → HasCompactSupport phi → tsupport phi ⊆ D →
        (∀ x, 0 ≤ phi x ∧ phi x ≤ 1) →
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi x‖ ≤ B) →
      closure D ×ˢ Icc s t ⊆ U →
      (∀ᵐ z ∂volume.restrict (D ×ˢ Ioo s t), 0 ≤ u z) →
      ∀ (fs ft : PParabolic.Space n → ℝ), MemLp fs 1 (volume.restrict D) →
        Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
          ∫⁻ a in Ioo 0 h, eLpNorm (fun x => u (x,s+a)-fs x) 1 (volume.restrict D))
          (𝓝[>] 0) (𝓝 0) →
        MemLp ft 1 (volume.restrict D) →
        Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
          ∫⁻ a in Ioo 0 h, eLpNorm (fun x => u (x,t-a)-ft x) 1 (volume.restrict D))
          (𝓝[>] 0) (𝓝 0) →
        (∫ x in D, (min k (max (k-ft x) 0))^2*(phi x)^p.val) ≤
          (∫ x in D, (min k (max (k-fs x) 0))^2*(phi x)^p.val) +
            PParabolic.Regularity.Internal.Resolutivity.Regularity.DR812Constant p*k^p.val*B^p.val*(volume D).toReal*(t-s)

private theorem DR86_DR812_endpoint_property (p : PParabolic.Exponent) :
    PParabolic.Regularity.Internal.Resolutivity.Regularity.DR86_DR812_endpoint_property_statement p := by
  let C := PParabolic.Regularity.Internal.Resolutivity.Regularity.DR812Constant p
  obtain ⟨hC,hinterior⟩ := PParabolic.Regularity.Internal.Resolutivity.Regularity.DR812Constant_spec p
  intro n hn U u G hU hu D hD hDb s t k B hst hk phi hphi hL hcompact hsupp hphi01 hgrad hcover hnon fs ft hfs hfsTrace hft hftTrace
  have hDf : volume D ≠ ∞ := hDb.measure_lt_top.ne
  have hDbc : Bornology.IsBounded (closure D) := hDb.closure
  have hc : IsCompact (closure D) := Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,hDbc⟩
  have hB : 0 ≤ B := (norm_nonneg (PParabolic.FunctionSpaces.smoothSpatialGradient phi 0)).trans (hgrad 0)
  have hDU : D ×ˢ Ioo s t ⊆ U := (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hcover
  have humeas : AEStronglyMeasurable u (volume.restrict (D ×ˢ Ioo s t)) :=
    hu.1.1.mono_measure (Measure.restrict_mono hDU le_rfl)
  have humeas' : AEStronglyMeasurable u (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t) := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using humeas
  have hnon' : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t, 0 ≤ u z := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using hnon
  let F := fun r => ∫ x in D, (min k (max (k-u (x,r)) 0))^2*(phi x)^p.val
  have hF : Integrable F (volume.restrict (Ioo s t)) :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.integrable_capped_quadratic_profile hDf hk.le p.pos.le
      u humeas' phi hphi.continuous hphi01
  have hw : AEStronglyMeasurable (fun x => (phi x)^p.val) (volume.restrict D) :=
    (hphi.continuous.rpow_const (fun _ => Or.inr p.pos.le)).aestronglyMeasurable
  have hw01 : ∀ᵐ x ∂volume.restrict D, 0 ≤ (phi x)^p.val ∧ (phi x)^p.val ≤ 1 :=
    Eventually.of_forall fun x => ⟨Real.rpow_nonneg (hphi01 x).1 _,
      Real.rpow_le_one (hphi01 x).1 (hphi01 x).2 p.pos.le⟩
  have hright := PParabolic.Regularity.Internal.Resolutivity.Regularity.capped_energy_right_l1_trace_on_source D hDf hst hk.le u humeas fs hfs hfsTrace _ hw hw01
  have hleft := PParabolic.Regularity.Internal.Resolutivity.Regularity.capped_energy_left_l1_trace_on_source D hDf hst hk.le u humeas ft hft hftTrace _ hw hw01
  apply PParabolic.Regularity.Internal.LocalEnergy.Degenerate.endpoint_comparison_of_interior_windows hst F hF hright hleft
  intro e he hgap
  let a := s+e/2
  let b := t-e/2
  let c := t-3*e/4
  let theta := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow s (t-2*e) e
  have hab : a < b := by dsimp only [a,b]; linarith only [he,hgap]
  have hcb : c < b := by dsimp only [c,b]; linarith only [he]
  have hthetagap : s+e ≤ t-2*e := by linarith only [he,hgap]
  have htheta : ContDiff ℝ 1 theta := (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_contDiff s (t-2*e) e).of_le (by simp)
  have hstheta : tsupport theta ⊆ Icc (s+e) (t-e) := by
    simpa only [show t-2*e+e=t-e by ring] using PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_support he hthetagap
  have hstheta' : tsupport theta ⊆ Ioo a c := by
    intro r hr
    have hh := hstheta hr
    dsimp only [a,c]
    constructor <;> linarith only [hh.1,hh.2,he]
  have hctheta : HasCompactSupport theta := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hstheta
  have htheta01 := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_unit_interval he hthetagap
  have hlocal : closure D ×ˢ Icc a b ⊆ U := by
    intro z hz
    apply hcover
    refine ⟨hz.1,?_⟩
    dsimp only [a,b] at hz
    constructor <;> linarith only [hz.2.1,hz.2.2,he]
  have hmu : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s t := by
    apply Measure.prod_mono le_rfl
    apply Measure.restrict_mono _ le_rfl
    intro r hr
    dsimp only [a,b] at hr
    constructor <;> linarith only [hr.1,hr.2,he]
  let zeta := fun z : PParabolic.Space n × ℝ => phi z.1
  obtain ⟨L,hLphi⟩ := hL
  have hzeta : LipschitzWith L zeta := by
    change LipschitzWith L (phi ∘ Prod.fst)
    exact (mul_one L) ▸ hLphi.comp LipschitzWith.prod_fst
  have hsprod : tsupport (fun z => zeta z^p.val*theta z.2) ⊆ PParabolic.spaceTimeCylinder D a c := by
    apply closure_minimal _ ((isClosed_tsupport phi).prod (isClosed_tsupport theta)) |>.trans
      (Set.prod_mono hsupp hstheta')
    intro z hz
    have hphi_ne : phi z.1 ≠ 0 := by
      intro hzero
      exact hz (by dsimp only [zeta]; rw [hzero,Real.zero_rpow p.pos.ne',zero_mul])
    exact ⟨subset_tsupport _ hphi_ne,subset_tsupport _ (right_ne_zero_of_mul hz)⟩
  obtain ⟨hP,hT,hS,hsign⟩ := hinterior n U u G hu D hD
    hc a b c hab hcb hlocal
    (hnon'.filter_mono (ae_mono hmu)) zeta L hzeta (fun z => hphi01 z.1)
    theta htheta hctheta htheta01 hsprod k hk
  have hTzero : (∫ z, (max (k-u z) 0)^2*(theta z.2*p.val*zeta z^(p.val-1))*
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative zeta z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards with z
    have hd := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.stationary_test_derivatives hphi z
    rw [hd.2,mul_zero]
    rfl
  rw [hTzero,add_zero] at hsign
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  have hcap : (fun z => (max (k-u z) 0)^2*zeta z^p.val*deriv theta z.2) =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b]
      (fun z => (min k (max (k-u z) 0))^2*zeta z^p.val*deriv theta z.2) := by
    filter_upwards [hnon'.filter_mono (ae_mono hmu)] with z hz
    rw [min_eq_right (max_le (by linarith only [hz]) hk.le)]
  have hPc := hP.congr hcap
  have hPeq : (∫ z, (max (k-u z) 0)^2*zeta z^p.val*deriv theta z.2 ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) =
      ∫ r in Ioo s t, F r*deriv theta r := by
    rw [integral_congr_ae hcap]
    change (∫ z, (min k (max (k-u z) 0))^2*zeta z^p.val*deriv theta z.2
      ∂(volume.restrict D).prod (volume.restrict (Ioo a b))) = _
    rw [integral_prod_symm _ hPc]
    change (∫ r in Ioo a b, ∫ x in D, (min k (max (k-u (x,r)) 0))^2*(phi x)^p.val*deriv theta r) = _
    simp_rw [integral_mul_const]
    apply PParabolic.Regularity.Internal.LocalEnergy.Degenerate.integral_time_derivative_localization F theta
    · exact hstheta'.trans (Ioo_subset_Ioo le_rfl (by dsimp only [b,c]; linarith only [he]))
    · exact hstheta.trans (by intro r hr; constructor <;> linarith only [hr.1,hr.2,he])
  have hSbound : (∫ z, (max (k-u z) 0)^p.val*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta z‖^p.val*theta z.2
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤ k^p.val*B^p.val*(volume D).toReal*(t-s) := by
    have hpoint : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b,
        (max (k-u z) 0)^p.val*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta z‖^p.val*theta z.2 ≤ k^p.val*B^p.val := by
      filter_upwards [hnon'.filter_mono (ae_mono hmu)] with z hz
      have hwk : max (k-u z) 0 ≤ k := max_le (by linarith only [hz]) hk.le
      have hg : ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient zeta z‖ ≤ B := by
        rw [(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.stationary_test_derivatives hphi z).1]
        exact hgrad z.1
      exact (mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)) (htheta01 z.2).2).trans
          (mul_le_mul (Real.rpow_le_rpow (le_max_right _ _) hwk p.pos.le)
            (Real.rpow_le_rpow (norm_nonneg _) hg p.pos.le)
            (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hk.le _))
    have hh := integral_mono_ae hS (integrable_const (k^p.val*B^p.val)) hpoint
    have heq : (∫ _z : PParabolic.Space n × ℝ, k^p.val*B^p.val ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) =
        k^p.val*B^p.val*(volume D).toReal*(b-a) := by
      simp only [integral_const,Measure.real,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,← Set.univ_prod_univ,
        Measure.prod_prod,Measure.restrict_apply_univ,ENNReal.toReal_mul,Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_pos.mpr hab).le,smul_eq_mul]
      ring
    rw [heq] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg
      (mul_nonneg (Real.rpow_nonneg hk.le _) (Real.rpow_nonneg hB _)) ENNReal.toReal_nonneg)
    dsimp only [a,b]
    linarith only [he]
  rw [hPeq] at hsign
  have hbound := mul_le_mul_of_nonneg_left hSbound hC.le
  have hfinal : 0 ≤ (∫ r in Ioo s t, F r*deriv theta r)+
      C*k^p.val*B^p.val*(volume D).toReal*(t-s) := by
    have heq : C*(k^p.val*B^p.val*(volume D).toReal*(t-s)) =
        C*k^p.val*B^p.val*(volume D).toReal*(t-s) := by ring
    rw [heq] at hbound
    linarith only [hsign,hbound]
  exact hfinal

private theorem DR86_step1_claim1 (n : ℕ) (hn : 1 ≤ n) (p : PParabolic.Exponent) :
    let Cp : ℝ := PParabolic.Regularity.Internal.Resolutivity.Regularity.DR812Constant p
    0 < Cp ∧ PParabolic.Regularity.Internal.Resolutivity.Regularity.DR86_DR812_endpoint_property_statement p ∧
    let Cn : ℝ := 3*(n:ℝ)
    0 < Cn ∧
    ∀ (alpha : ℝ), 0 < alpha → alpha < 1 →
      let sigma : ℝ := alpha/(8*(n:ℝ))
      let ell : ℝ := alpha/16
      let delta0 : ℝ := min (1/2) (alpha*sigma^p.val/(8*Cp*Cn^p.val))
      0 < ell ∧ ell < 1 ∧
      ∀ (M rho : ℝ), 0 < M → 0 < rho →
        let T : ℝ := delta0*M^(2-p.val)*rho^p.val
        ∀ (s : ℝ) (y : PParabolic.Space n) (U : Set (PParabolic.Space n × ℝ))
          (u : PParabolic.Space n × ℝ → ℝ), IsOpen U →
          PParabolic.IsWeakSupersolution p U u →
          closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*rho) y) ×ˢ Icc s (s+T) ⊆ U →
          (∀ᵐ z ∂volume.restrict
            (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*rho) y ×ˢ Ioo s (s+T)), 0 ≤ u z) →
          (let D := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y
            ∀ (f : PParabolic.Space n → ℝ), Integrable f (volume.restrict D) →
              Tendsto (fun r : ℝ => (ENNReal.ofReal r)⁻¹ *
                ∫⁻ t in Ioo s (s+r), ∫⁻ x, ‖u (x,t)-f x‖ₑ ∂(volume.restrict D))
                (𝓝[>] 0) (𝓝 0) →
              alpha*(volume D).toReal ≤
                volume.real (D ∩ {x | M ≤ f x}) →
              ∃ phi : PParabolic.Space n → ℝ,
                ContDiff ℝ (⊤ : ℕ∞) phi ∧ HasCompactSupport phi ∧
                (∀ x, 0 ≤ phi x ∧ phi x ≤ 1) ∧
                (∀ x ∈ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ((1-sigma)*rho) y, phi x = 1) ∧
                tsupport phi ⊆ D ∧ (∀ x, x ∉ D → phi x = 0) ∧
                ∃ L : NNReal, LipschitzWith L phi ∧
                  (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi x‖ ≤ Cn/(sigma*rho)) ∧
                ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
                  PParabolic.IsWeakSupersolutionWith p U u G ∧
                ∃ F : ℝ → Lp ℝ 1 (volume.restrict D),
                  IntegrableOn F (Ioo s (s+T)) ∧
                  (∀ᵐ t ∂volume.restrict (Ioo s (s+T)),
                    (F t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
                      fun x => u (x,t)) ∧
                  ∃ Good : Set ℝ,
                    (∀ᵐ t ∂volume.restrict (Ioo s (s+T)), t ∈ Good) ∧
                    (∀ t ∈ Good,
                      s < t ∧ t < s+T ∧
                      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
                        ∫⁻ v in Ioo 0 h,
                          eLpNorm (fun x => u (x,t+v)-u (x,t)) 1
                            (volume.restrict D)) (𝓝[>] 0) (𝓝 0) ∧
                      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
                        ∫⁻ v in Ioo 0 h,
                          eLpNorm (fun x => u (x,t-v)-u (x,t)) 1
                            (volume.restrict D)) (𝓝[>] 0) (𝓝 0) ∧
                      Integrable (fun x => u (x,t)) (volume.restrict D) ∧
                      ∀ᵐ x ∂volume.restrict D, 0 ≤ u (x,t)) ∧
                    (∀ᵐ x ∂volume.restrict D, 0 ≤ f x) ∧
                    ∃ ti : ℕ → ℝ, StrictAnti ti ∧
                      Tendsto ti atTop (𝓝 s) ∧
                      (∀ i, ti i ∈ Good ∧ s < ti i ∧ ti i < s+T ∧
                        Integrable (fun x => u (x,ti i))
                          (volume.restrict D)) ∧
                      Tendsto (fun i => ∫ x, |u (x,ti i)-f x|
                        ∂(volume.restrict D)) atTop (𝓝 0)) := by
  dsimp only
  refine ⟨(PParabolic.Regularity.Internal.Resolutivity.Regularity.DR812Constant_spec p).1,
    Wiener.Resolutivity.Regularity.DR86_DR812_endpoint_property p,?_⟩
  refine ⟨?_, ?_⟩
  · have hnR : (0 : ℝ) < (n:ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 1) hn)
    positivity
  intro alpha halpha halpha1
  exact dr86_step1_data n hn p alpha halpha halpha1
    (PParabolic.Regularity.Internal.Resolutivity.Regularity.DR812Constant p)
    (PParabolic.Regularity.Internal.Resolutivity.Regularity.DR812Constant_spec p).1

/-- L1 convergence of the actual slices passes through the fixed weighted
capped quadratic deficit. -/
private theorem dr86_weighted_initial_energy_limit {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hDfinite : volume D ≠ ∞)
    (M : ℝ) (hM : 0 < M) (phi : PParabolic.Space n → ℝ)
    (hphi : Continuous phi) (hphi01 : ∀ x, 0 ≤ phi x ∧ phi x ≤ 1)
    (f : PParabolic.Space n → ℝ) (hf : Integrable f (volume.restrict D))
    (u : ℕ → PParabolic.Space n → ℝ)
    (hu : ∀ i, Integrable (u i) (volume.restrict D))
    (htrace : Tendsto (fun i => ∫ x, |u i x-f x| ∂(volume.restrict D))
      atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x in D,
      (min M (max (M-u i x) 0))^2*(phi x)^p.val)
      atTop (𝓝 (∫ x in D,
        (min M (max (M-f x) 0))^2*(phi x)^p.val)) := by
  let mu : Measure (PParabolic.Space n) := volume.restrict D
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr hDfinite
  let w : PParabolic.Space n → ℝ := fun x => (phi x)^p.val
  let q : ℝ → ℝ := fun r => (min M (max (M-r) 0))^2
  let A : ℕ → ℝ := fun i => ∫ x, q (u i x)*w x ∂mu
  let A0 : ℝ := ∫ x, q (f x)*w x ∂mu
  let hq := PParabolic.Regularity.Internal.Resolutivity.Regularity.capped_quadratic_deficit_squared_lipschitz hM.le
  have hwCont : Continuous w := by
    exact (hphi.rpow_const (fun _ => Or.inr p.pos.le))
  have hwBound : ∀ x, 0 ≤ w x ∧ w x ≤ 1 := by
    intro x
    exact ⟨Real.rpow_nonneg (hphi01 x).1 _,
      Real.rpow_le_one (hphi01 x).1 (hphi01 x).2 p.pos.le⟩
  have hqi : ∀ i, Integrable (fun x => q (u i x)*w x) mu := by
    intro i
    have hmeas : AEStronglyMeasurable (fun x => q (u i x)*w x) mu := by
      have hqcont : Continuous q := by
        change Continuous (fun r : ℝ => (min M (max (M-r) 0))^2)
        exact hq.continuous
      exact (hqcont.comp_aestronglyMeasurable (hu i).aestronglyMeasurable).mul
        hwCont.aestronglyMeasurable
    have hbound : ∀ᵐ x ∂mu, ‖q (u i x)*w x‖ ≤ M^2 := by
      filter_upwards [] with x
      dsimp only [q,w]
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hphi01 x).1 _))]
      have hmin0 : 0 ≤ min M (max (M-u i x) 0) := le_min hM.le (le_max_right _ _)
      have hmin1 : min M (max (M-u i x) 0) ≤ M := min_le_left _ _
      have hsquare : min M (max (M-u i x) 0)^2 ≤ M^2 := by nlinarith
      exact (mul_le_of_le_one_right (sq_nonneg _) (hwBound x).2).trans hsquare
    exact (integrable_const (M^2)).mono' hmeas hbound
  have hqf : Integrable (fun x => q (f x)*w x) mu := by
    have hmeas : AEStronglyMeasurable (fun x => q (f x)*w x) mu := by
      have hqcont : Continuous q := by
        change Continuous (fun r : ℝ => (min M (max (M-r) 0))^2)
        exact hq.continuous
      exact (hqcont.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul
        hwCont.aestronglyMeasurable
    have hbound : ∀ᵐ x ∂mu, ‖q (f x)*w x‖ ≤ M^2 := by
      filter_upwards [] with x
      dsimp only [q,w]
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hphi01 x).1 _))]
      have hmin0 : 0 ≤ min M (max (M-f x) 0) := le_min hM.le (le_max_right _ _)
      have hmin1 : min M (max (M-f x) 0) ≤ M := min_le_left _ _
      have hsquare : min M (max (M-f x) 0)^2 ≤ M^2 := by nlinarith
      exact (mul_le_of_le_one_right (sq_nonneg _) (hwBound x).2).trans hsquare
    exact (integrable_const (M^2)).mono' hmeas hbound
  have hbound (i : ℕ) : |A i-A0| ≤ 2*M*(∫ x, |u i x-f x| ∂mu) := by
    have hdiffInt : Integrable (fun x => q (u i x)*w x-q (f x)*w x) mu :=
      (hqi i).sub hqf
    have hL1Int : Integrable (fun x => |u i x-f x|) mu :=
      ((hu i).sub hf).abs
    have hscalar (x : PParabolic.Space n) : |q (u i x)-q (f x)| ≤ 2*M*|u i x-f x| := by
      have hd := hq.dist_le_mul (u i x) (f x)
      have hc : (Real.toNNReal (2*M) : ℝ) = 2*M :=
        Real.coe_toNNReal _ (by positivity)
      simpa only [Real.dist_eq,hc] using hd
    have hpoint (x : PParabolic.Space n) :
        |q (u i x)*w x-q (f x)*w x| ≤ 2*M*|u i x-f x| := by
      rw [← sub_mul, abs_mul, abs_of_nonneg (hwBound x).1]
      calc
        abs (q (u i x)-q (f x))*w x ≤ (2*M*abs (u i x-f x))*w x :=
          mul_le_mul_of_nonneg_right (hscalar x) (hwBound x).1
        _ ≤ 2*M*abs (u i x-f x) :=
          mul_le_of_le_one_right (mul_nonneg (by positivity) (abs_nonneg _)) (hwBound x).2
    have hdom := integral_mono_ae hdiffInt.abs (hL1Int.const_mul (2*M))
      (Eventually.of_forall hpoint)
    have hsum : A i-A0 = ∫ x, q (u i x)*w x-q (f x)*w x ∂mu := by
      dsimp only [A,A0]
      rw [← integral_sub (hqi i) hqf]
    rw [hsum]
    calc
      |∫ x, q (u i x)*w x-q (f x)*w x ∂mu|
          ≤ ∫ x, |q (u i x)*w x-q (f x)*w x| ∂mu := abs_integral_le_integral_abs
      _ ≤ ∫ x, 2*M*|u i x-f x| ∂mu := hdom
      _ = 2*M*(∫ x, |u i x-f x| ∂mu) := by rw [integral_const_mul]
  have hplus : Tendsto (fun i => 2*M*(∫ x, |u i x-f x| ∂mu))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul htrace
  have hminus : Tendsto (fun i => -(2*M*(∫ x, |u i x-f x| ∂mu)))
      atTop (𝓝 0) := by simpa only [neg_zero] using hplus.neg
  have hdiff : Tendsto (fun i => A i-A0) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hminus hplus
      (Eventually.of_forall fun i => (abs_le.mp (hbound i)).1)
      (Eventually.of_forall fun i => (abs_le.mp (hbound i)).2)
  have hA : Tendsto (fun i => A0+(A i-A0)) atTop (𝓝 A0) := by
    simpa only [add_zero] using tendsto_const_nhds.add hdiff
  simpa [mu,A,A0,q,w] using hA

/-- On a finite-measure set, for an integrable nonnegative trace and continuous cutoff valued in [0,
1], an α-fraction at or above M > 0 leaves at most `(1-alpha) M^2 |D|` of initial capped deficit
energy. -/
private theorem dr86_initial_budget {n : ℕ} (D : Set (PParabolic.Space n))
    (hDfinite : volume D ≠ ∞) (M alpha : ℝ) (hM : 0 < M)
    (f : PParabolic.Space n → ℝ) (hf : Integrable f (volume.restrict D))
    (hfn : ∀ᵐ x ∂volume.restrict D, 0 ≤ f x)
    (phi : PParabolic.Space n → ℝ) (hphi : Continuous phi)
    (hphi01 : ∀ x, 0 ≤ phi x ∧ phi x ≤ 1)
    (p : PParabolic.Exponent)
    (hshare : alpha*(volume D).toReal ≤ volume.real (D ∩ {x | M ≤ f x})) :
    (∫ x in D, (min M (max (M-f x) 0))^2*(phi x)^p.val) ≤
      (1-alpha)*M^2*(volume D).toReal := by
  let mu : Measure (PParabolic.Space n) := volume.restrict D
  let A : Set (PParabolic.Space n) := {x | M ≤ f x}
  let q : ℝ → ℝ := fun r => (min M (max (M-r) 0))^2
  let w : PParabolic.Space n → ℝ := fun x => (phi x)^p.val
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr hDfinite
  have hA : NullMeasurableSet A mu := by
    exact nullMeasurableSet_le aemeasurable_const hf.aestronglyMeasurable.aemeasurable
  have hAvol : mu A = volume (D ∩ A) := by
    have h := Measure.restrict_apply₀ (μ := volume) (s := D) hA
    simpa only [mu, Set.inter_comm] using h
  have hshare' : alpha*(volume D).toReal ≤ (mu A).toReal := by
    rw [hAvol]
    exact hshare
  have hsum := congrArg ENNReal.toReal (measure_add_measure_compl₀ hA)
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hsum
  have hsum' : (mu A).toReal+(mu Aᶜ).toReal=(volume D).toReal := by
    simpa only [Measure.restrict_apply_univ, mu] using hsum
  have hcomp : (mu Aᶜ).toReal ≤ (1-alpha)*(volume D).toReal := by
    have hV : 0 ≤ (volume D).toReal := ENNReal.toReal_nonneg
    nlinarith [hsum',hshare']
  have hw01 : ∀ x, 0 ≤ w x ∧ w x ≤ 1 := by
    intro x
    exact ⟨Real.rpow_nonneg (hphi01 x).1 _,
      Real.rpow_le_one (hphi01 x).1 (hphi01 x).2 p.pos.le⟩
  have hqcont : Continuous q := by
    change Continuous (fun r : ℝ => (min M (max (M-r) 0))^2)
    fun_prop
  have hqf : Integrable (fun x => q (f x)*w x) mu := by
    have hwCont : Continuous w :=
      (hphi.rpow_const (fun _ => Or.inr p.pos.le))
    have hmeas : AEStronglyMeasurable (fun x => q (f x)*w x) mu :=
      (hqcont.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul
        hwCont.aestronglyMeasurable
    have hbound : ∀ᵐ x ∂mu, ‖q (f x)*w x‖ ≤ M^2 := by
      filter_upwards [] with x
      dsimp only [q,w]
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hphi01 x).1 _))]
      have hmin0 : 0 ≤ min M (max (M-f x) 0) := le_min hM.le (le_max_right _ _)
      have hmin1 : min M (max (M-f x) 0) ≤ M := min_le_left _ _
      have hsquare : min M (max (M-f x) 0)^2 ≤ M^2 := by nlinarith
      exact (mul_le_of_le_one_right (sq_nonneg _) (hw01 x).2).trans hsquare
    exact (integrable_const (M^2)).mono' hmeas hbound
  have hpoint : ∀ᵐ x ∂mu,
      q (f x)*w x ≤ Aᶜ.indicator (fun _ => M^2) x := by
    filter_upwards [hfn] with x hfx
    by_cases hx : x ∈ A
    · have hfxM : M ≤ f x := hx
      have hqzero : q (f x) = 0 := by
        dsimp [q]
        rw [max_eq_right (sub_nonpos.mpr hfxM), min_eq_right (by linarith : (0:ℝ) ≤ M)]
        simp
      rw [Set.indicator_of_notMem (by simpa [A] using hx), hqzero, zero_mul]
    · have hfxM : f x < M := lt_of_not_ge (by simpa [A] using hx)
      rw [Set.indicator_of_mem (by simpa [A] using hx)]
      have hmax : max (M-f x) 0 ≤ M := max_le (by linarith) hM.le
      have hmin : min M (max (M-f x) 0) ≤ M := min_le_left _ _
      have hmin0 : 0 ≤ min M (max (M-f x) 0) :=
        le_min hM.le (le_max_right _ _)
      have hsquare : min M (max (M-f x) 0)^2 ≤ M^2 := by nlinarith
      dsimp only [q,w]
      exact (mul_le_of_le_one_right (sq_nonneg _) (hw01 x).2).trans hsquare
  have hindicator : Integrable (Aᶜ.indicator (fun _ : PParabolic.Space n => M^2)) mu :=
    (integrable_const (M^2)).indicator₀ hA.compl
  have hmono := integral_mono_ae hqf hindicator hpoint
  rw [integral_indicator₀ hA.compl, integral_const, smul_eq_mul,
    Measure.real] at hmono
  have hmono' :
      (∫ x in D, (min M (max (M-f x) 0))^2*(phi x)^p.val) ≤
        M^2*(mu Aᶜ).toReal := by
    have hres : (mu.restrict Aᶜ) univ = mu Aᶜ := Measure.restrict_apply_univ _
    rw [hres] at hmono
    calc
      _ ≤ (mu Aᶜ).toReal*M^2 := by simpa only [Measure.real] using hmono
      _ = M^2*(mu Aᶜ).toReal := by ring
  calc
    (∫ x in D, (min M (max (M-f x) 0))^2*(phi x)^p.val) =
        ∫ x, q (f x)*w x ∂mu := by rfl
    _ ≤ M^2*(mu Aᶜ).toReal := hmono'
    _ ≤ M^2*((1-alpha)*(volume D).toReal) :=
      mul_le_mul_of_nonneg_left hcomp (sq_nonneg M)
    _ = (1-alpha)*M^2*(volume D).toReal := by ring

/-- The coordinate-cube shell has its exact homothety measure, followed by
the source estimate `1-(1-sigma)^n ≤ n sigma = alpha/8`. -/
private theorem dr86_cube_shell_measure {n : ℕ} (hn : 1 ≤ n)
    (alpha rho : ℝ) (halpha : 0 < alpha) (halpha1 : alpha < 1)
    (hrho : 0 < rho) (y : PParabolic.Space n) :
    let sigma : ℝ := alpha/(8*(n:ℝ))
    let D := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y
    let Din := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ((1-sigma)*rho) y
    volume.real (D \ Din) = (1-(1-sigma)^n)*(volume D).toReal ∧
    volume.real (D \ Din) ≤ (n:ℝ)*sigma*(volume D).toReal ∧
    (n:ℝ)*sigma*(volume D).toReal = alpha/8*(volume D).toReal ∧
    volume.real (D \ Din) ≤ alpha/8*(volume D).toReal := by
  dsimp only
  let sigma : ℝ := alpha/(8*(n:ℝ))
  let D := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y
  let Din := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ((1-sigma)*rho) y
  have hnpos : (0:ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 1) hn)
  have hsigma : 0 < sigma := by dsimp [sigma]; positivity
  have hsigma1 : sigma < 1 := by
    dsimp [sigma]
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [div_lt_iff₀ (by positivity : (0:ℝ)<8*(n:ℝ))]
    nlinarith [halpha1,hn1]
  have hscale : 0 < 1-sigma := by linarith
  have hDinopen : IsOpen Din := by
    change IsOpen (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ((1-sigma)*rho) y)
    rw [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (mul_pos hscale hrho) y]
    exact Metric.isOpen_ball
  have hDball : D = Metric.ball y rho := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn hrho y
  have hDb : Bornology.IsBounded D := by
    rw [hDball]
    exact Metric.isBounded_ball
  have hDinsubset : Din ⊆ D := by
    intro x hx i
    have hcoord := hx i
    have hle : (1-sigma)*rho ≤ rho := by nlinarith
    exact lt_of_lt_of_le hcoord hle
  have hpre :
      PParabolic.Equation.LocalEnergy.Scaling.affineSpace y (1-sigma) ⁻¹' Din =
        PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho (0 : PParabolic.Space n) := by
    ext x
    simp only [Set.mem_preimage, PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
      PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube, Set.mem_ofPred_eq]
    constructor
    · intro hx i
      have hi : (1-sigma)*|x i| < (1-sigma)*rho := by
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          add_sub_cancel_left, abs_mul, abs_of_pos hscale] using hx i
      have hxi : |x i| < rho := (mul_lt_mul_iff_of_pos_left hscale).mp hi
      simpa using hxi
    · intro hx i
      have hx' : |x i| < rho := by simpa using hx i
      have hi : (1-sigma)*|x i| < (1-sigma)*rho :=
        (mul_lt_mul_iff_of_pos_left hscale).mpr hx'
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        add_sub_cancel_left, abs_mul, abs_of_pos hscale] using hi
  have htranslatepre :
      (fun x : PParabolic.Space n => y+x) ⁻¹' D = PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho (0 : PParabolic.Space n) := by
    ext x
    simp [D, PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube, Pi.add_apply]
  have htranslate := measure_preimage_add (volume : Measure (PParabolic.Space n)) y D
  have htranslateVol : volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho (0 : PParabolic.Space n)) = volume D := by
    simpa only [htranslatepre] using htranslate
  have hscaleVol := PParabolic.Equation.Internal.LocalEnergy.Scaling.volume_preimage_affineSpace
    y hscale Din
  have hvolume : volume Din = ENNReal.ofReal ((1-sigma)^n)*volume D := by
    calc
      volume Din = ENNReal.ofReal ((1-sigma)^n) *
          (ENNReal.ofReal (((1-sigma)^n)⁻¹)*volume Din) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_pos hscale n).le,
          mul_inv_cancel₀ (pow_pos hscale n).ne', ENNReal.ofReal_one, one_mul]
      _ = ENNReal.ofReal ((1-sigma)^n)*volume D := by
        rw [← hscaleVol, hpre, htranslateVol]
  have hDfinite : volume D ≠ ∞ := hDb.measure_lt_top.ne
  have hDinDb : Bornology.IsBounded Din := hDb.subset hDinsubset
  have hDinfinite : volume Din ≠ ∞ := hDinDb.measure_lt_top.ne
  have hinnerReal : (volume Din).toReal=(1-sigma)^n*(volume D).toReal := by
    simp [hvolume, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hscale.le n)]
  have hsum := measure_sdiff_add_inter (μ := (volume : Measure (PParabolic.Space n)))
    D hDinopen.measurableSet
  rw [inter_eq_right.mpr hDinsubset] at hsum
  have hsumReal := congrArg ENNReal.toReal hsum
  have hShellBounded : Bornology.IsBounded (D \ Din) := hDb.subset sdiff_subset
  have hShellfinite : volume (D \ Din) ≠ ∞ := hShellBounded.measure_lt_top.ne
  rw [ENNReal.toReal_add hShellfinite hDinfinite] at hsumReal
  have hshellEq : (volume (D \ Din)).toReal =
      (1-(1-sigma)^n)*(volume D).toReal := by
    rw [hinnerReal] at hsumReal
    nlinarith [hsumReal]
  have hbern (m : ℕ) : (1-sigma)^m ≥ 1-(m:ℝ)*sigma := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hfac : 0 ≤ 1-sigma := le_of_lt hscale
      have hm : (0:ℝ) ≤ (m:ℝ) := by positivity
      have hs : (1-sigma)^(m+1) ≥ 1-((m:ℝ)+1)*sigma := by
        calc
          (1-sigma)^(m+1) = (1-sigma)^m*(1-sigma) := by rw [pow_succ]
          _ ≥ (1-(m:ℝ)*sigma)*(1-sigma) := mul_le_mul_of_nonneg_right ih hfac
          _ ≥ 1-((m:ℝ)+1)*sigma := by nlinarith [sq_nonneg sigma, hm]
      simpa only [Nat.cast_succ] using hs
  have hnsigma : (n:ℝ)*sigma = alpha/8 := by dsimp [sigma]; field_simp
  have hShellBound : (1-(1-sigma)^n) ≤ alpha/8 := by
    calc
      1-(1-sigma)^n ≤ (n:ℝ)*sigma := by linarith [hbern n]
      _ = alpha/8 := hnsigma
  have hVnonneg : 0 ≤ (volume D).toReal := ENNReal.toReal_nonneg
  have hmul : (1-(1-sigma)^n)*(volume D).toReal ≤
      alpha/8*(volume D).toReal :=
    mul_le_mul_of_nonneg_right hShellBound hVnonneg
  have hrealShell : volume.real (D \ Din) =
      (1-(1-sigma)^n)*(volume D).toReal := by
    simpa only [Measure.real] using hshellEq
  have hintermediateShell : volume.real (D \ Din) ≤
      (n:ℝ)*sigma*(volume D).toReal := by
    calc
      volume.real (D \ Din) = (1-(1-sigma)^n)*(volume D).toReal := hrealShell
      _ ≤ (n:ℝ)*sigma*(volume D).toReal :=
        mul_le_mul_of_nonneg_right (by linarith [hbern n]) hVnonneg
  have hnsigmaV : (n:ℝ)*sigma*(volume D).toReal =
      alpha/8*(volume D).toReal := by rw [hnsigma]
  have hfinalShell : volume.real (D \ Din) ≤ alpha/8*(volume D).toReal := by
    calc
      volume.real (D \ Din) = (1-(1-sigma)^n)*(volume D).toReal := hrealShell
      _ ≤ alpha/8*(volume D).toReal := hmul
  exact ⟨by simpa [D,Din,sigma] using hrealShell,
    by simpa [D,Din,sigma] using hintermediateShell,
    by simpa [D,Din,sigma] using hnsigmaV,
    by simpa [D,Din,sigma] using hfinalShell⟩

/-- The capped weighted slice energy is integrable on a finite cube for every
integrable slice; nonnegativity supplies the uniform pointwise bound. -/
private theorem dr86_capped_weight_integrable {n : ℕ} (D : Set (PParabolic.Space n))
    (hDfinite : volume D ≠ ∞) (M : ℝ) (hM : 0 < M)
    (u : PParabolic.Space n → ℝ) (hu : Integrable u (volume.restrict D))
    (hnon : ∀ᵐ x ∂volume.restrict D, 0 ≤ u x)
    (phi : PParabolic.Space n → ℝ) (hphi : Continuous phi)
    (hphi01 : ∀ x, 0 ≤ phi x ∧ phi x ≤ 1) (p : PParabolic.Exponent) :
    Integrable (fun x => (min M (max (M-u x) 0))^2*(phi x)^p.val)
      (volume.restrict D) := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDfinite
  have hwCont : Continuous (fun x => (phi x)^p.val) :=
    hphi.rpow_const (fun _ => Or.inr p.pos.le)
  have hmeas : AEStronglyMeasurable
      (fun x => (min M (max (M-u x) 0))^2*(phi x)^p.val)
      (volume.restrict D) := by
    have hq : Continuous (fun r : ℝ => (min M (max (M-r) 0))^2) := by fun_prop
    exact (hq.comp_aestronglyMeasurable hu.aestronglyMeasurable).mul
      hwCont.aestronglyMeasurable
  have hbound : ∀ᵐ x ∂volume.restrict D,
      ‖(min M (max (M-u x) 0))^2*(phi x)^p.val‖ ≤ M^2 := by
    filter_upwards [hnon] with x hx
    have hmin0 : 0 ≤ min M (max (M-u x) 0) :=
      le_min hM.le (le_max_right _ _)
    have hmin1 : min M (max (M-u x) 0) ≤ M := by
      exact min_le_left _ _
    have hq : (min M (max (M-u x) 0))^2 ≤ M^2 := by nlinarith
    have hw0 : 0 ≤ (phi x)^p.val := Real.rpow_nonneg (hphi01 x).1 _
    have hw1 : (phi x)^p.val ≤ 1 :=
      Real.rpow_le_one (hphi01 x).1 (hphi01 x).2 p.pos.le
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hw0)]
    exact (mul_le_of_le_one_right (sq_nonneg _) hw1).trans hq
  exact (integrable_const (M^2)).mono' hmeas hbound

/-- On the plateau of the cutoff, the raw positive-part energy is bounded by
the full weighted capped energy. -/
private theorem dr86_inner_deficit_bound {n : ℕ} (D Din : Set (PParabolic.Space n))
    (hDinSub : Din ⊆ D) (hDinMeas : MeasurableSet Din)
    (hDfinite : volume D ≠ ∞)
    (M : ℝ) (hM : 0 < M) (u : PParabolic.Space n → ℝ)
    (hu : Integrable u (volume.restrict D))
    (hnon : ∀ᵐ x ∂volume.restrict D, 0 ≤ u x)
    (phi : PParabolic.Space n → ℝ) (hphi : Continuous phi)
    (hphi01 : ∀ x, 0 ≤ phi x ∧ phi x ≤ 1)
    (hplateau : ∀ x ∈ Din, phi x = 1) (p : PParabolic.Exponent) (E : ℝ)
    (henergy : (∫ x in D,
      (min M (max (M-u x) 0))^2*(phi x)^p.val) ≤ E) :
    (∫ x in Din, (max (M-u x) 0)^2) ≤ E := by
  have hweighted := dr86_capped_weight_integrable D hDfinite M hM u hu hnon
    phi hphi hphi01 p
  have hsetEq : (∫ x in Din, (max (M-u x) 0)^2) =
      ∫ x in Din, (min M (max (M-u x) 0))^2*(phi x)^p.val := by
    apply integral_congr_ae
    have hnonIn : ∀ᵐ x ∂volume.restrict Din, 0 ≤ u x := by
      apply hnon.filter_mono
      apply ae_mono
      exact Measure.restrict_mono hDinSub le_rfl
    filter_upwards [hnonIn, ae_restrict_mem hDinMeas] with x hx hxDin
    have hmax : max (M-u x) 0 ≤ M := max_le (by linarith) hM.le
    simp [min_eq_right hmax, hplateau x hxDin, Real.one_rpow]
  calc
    _ = ∫ x in Din, (min M (max (M-u x) 0))^2*(phi x)^p.val := hsetEq
    _ ≤ ∫ x in D, (min M (max (M-u x) 0))^2*(phi x)^p.val := by
      apply setIntegral_mono_set (s := Din) (t := D) hweighted
      · exact Eventually.of_forall (fun x => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hphi01 x).1 _))
      · exact Eventually.of_forall (fun x hx => hDinSub hx)
    _ ≤ E := henergy

/-- Convert the inner quadratic deficit bound and the shell estimate into the
source's low-set ratio, including its displayed intermediate bound. -/
private theorem dr86_low_fraction_bound {n : ℕ} (D Din : Set (PParabolic.Space n))
    (hDinSub : Din ⊆ D)
    (hDfinite : volume D ≠ ∞) (hDinfinite : volume Din ≠ ∞)
    (M alpha V E : ℝ) (hM : 0 < M) (halpha : 0 < alpha) (p : PParabolic.Exponent)
    (halpha1 : alpha < 1) (hV : 0 < V)
    (u : PParabolic.Space n → ℝ) (hu : Integrable u (volume.restrict D))
    (hnon : ∀ᵐ x ∂volume.restrict D, 0 ≤ u x)
    (hinner : (∫ x in Din, (max (M-u x) 0)^2) ≤ E)
    (hE : E ≤ (1-7*alpha/8)*M^2*V)
    (hshell : volume.real (D \ Din) ≤ alpha/8*V) :
    volume.real (D ∩ {x | u x ≤ (alpha/16)*M}) / V ≤
        (1-7*alpha/8)/(1-alpha/16)^2 + alpha/8 ∧
      (1-7*alpha/8)/(1-alpha/16)^2 + alpha/8 ≤ 1-alpha/2 := by
  let ell : ℝ := alpha/16
  let A : Set (PParabolic.Space n) := {x | u x ≤ ell*M}
  let mu : Measure (PParabolic.Space n) := volume.restrict Din
  let threshold : ℝ := (1-ell)*M
  have hell : 0 < ell := by dsimp [ell]; positivity
  have hell1 : ell < 1 := by dsimp [ell]; nlinarith [halpha1]
  have hthreshold : 0 < threshold := by
    dsimp [threshold]
    exact mul_pos (by linarith) hM
  have hthresholdSq : 0 < threshold^2 := sq_pos_of_pos hthreshold
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr hDinfinite
  have huIn : Integrable u mu := by
    exact hu.mono_measure (Measure.restrict_mono hDinSub le_rfl)
  have hnonIn : ∀ᵐ x ∂mu, 0 ≤ u x := by
    apply hnon.filter_mono
    apply ae_mono
    exact Measure.restrict_mono hDinSub le_rfl
  have hA : NullMeasurableSet A mu := by
    exact nullMeasurableSet_le huIn.aestronglyMeasurable.aemeasurable
      aemeasurable_const
  have hAvol : mu A = volume (Din ∩ A) := by
    have h := Measure.restrict_apply₀ (μ := volume) (s := Din) hA
    simpa only [mu, Set.inter_comm] using h
  have hGint : Integrable (fun x => (max (M-u x) 0)^2) mu := by
    have hcap := dr86_capped_weight_integrable Din hDinfinite M hM u huIn hnonIn
      (fun _ => (1:ℝ)) continuous_const (fun _ => ⟨by norm_num, le_rfl⟩)
      p
    -- The exponent does not affect a constant unit weight.
    have hcap' : Integrable (fun x => (min M (max (M-u x) 0))^2) mu := by
      simpa [Real.one_rpow] using hcap
    apply hcap'.congr
    filter_upwards [hnonIn] with x hx
    have hmax : max (M-u x) 0 ≤ M := max_le (by linarith) hM.le
    simp [min_eq_right hmax]
  have hlow : threshold^2*(mu A).toReal ≤ ∫ x, (max (M-u x) 0)^2 ∂mu := by
    calc
      threshold^2*(mu A).toReal =
          ∫ x in A, threshold^2 ∂mu := by
            rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ]
            ring
      _ ≤ ∫ x in A, (max (M-u x) 0)^2 ∂mu := by
        apply setIntegral_mono_on₀ (integrable_const _) hGint.integrableOn hA
        intro x hx
        have hleft : threshold ≤ M-u x := by
          dsimp [threshold, ell]
          have hx' : u x ≤ (alpha/16)*M := by simpa [A,ell] using hx
          nlinarith
        have hnonleft : 0 ≤ threshold := hthreshold.le
        exact pow_le_pow_left₀ hnonleft (hleft.trans (le_max_left _ _)) 2
      _ ≤ ∫ x, (max (M-u x) 0)^2 ∂mu :=
        setIntegral_le_integral hGint (Eventually.of_forall fun _ => sq_nonneg _)
  have hinnerMu : (∫ x, (max (M-u x) 0)^2 ∂mu) ≤ E := by
    simpa only [mu] using hinner
  have hmeasureA : volume.real (Din ∩ A) ≤ E/threshold^2 := by
    have hlowE : threshold^2*(mu A).toReal ≤ E := hlow.trans hinnerMu
    have hdiv : (mu A).toReal ≤ E/threshold^2 := by
      apply (le_div_iff₀ hthresholdSq).2
      nlinarith [hlowE]
    calc
      volume.real (Din ∩ A) = (mu A).toReal := by
        rw [Measure.real, ← hAvol]
      _ ≤ E/threshold^2 := hdiv
  have hShellfinite : volume (D \ Din) ≠ ∞ :=
    measure_ne_top_of_subset sdiff_subset hDfinite
  have hInnerfinite : volume (Din ∩ A) ≠ ∞ :=
    measure_ne_top_of_subset inter_subset_left hDinfinite
  have hUnionfinite : volume ((Din ∩ A) ∪ (D \ Din)) ≠ ∞ :=
    measure_union_ne_top hInnerfinite hShellfinite
  have hcontain : D ∩ A ⊆ (Din ∩ A) ∪ (D \ Din) := by
    intro x hx
    rcases hx with ⟨hxD,hxA⟩
    by_cases hxDin : x ∈ Din
    · exact Or.inl ⟨hxDin,hxA⟩
    · apply Or.inr
      change x ∈ D ∧ x ∉ Din
      exact ⟨hxD,hxDin⟩
  have hUnionReal : volume.real ((Din ∩ A) ∪ (D \ Din)) ≤
      volume.real (Din ∩ A)+volume.real (D \ Din) := by
    have hsumFinite : volume (Din ∩ A)+volume (D \ Din) ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨hInnerfinite,hShellfinite⟩
    have h := ENNReal.toReal_mono hsumFinite (measure_union_le (Din ∩ A) (D \ Din))
    simpa only [Measure.real, ENNReal.toReal_add hInnerfinite hShellfinite] using h
  have hbad : volume.real (D ∩ A) ≤ E/threshold^2+alpha/8*V := by
    calc
      volume.real (D ∩ A) ≤ volume.real ((Din ∩ A) ∪ (D \ Din)) :=
        measureReal_mono hcontain hUnionfinite
      _ ≤ volume.real (Din ∩ A)+volume.real (D \ Din) := hUnionReal
      _ ≤ E/threshold^2+alpha/8*V := add_le_add hmeasureA hshell
  have hratio : volume.real (D ∩ A)/V ≤ E/threshold^2/V+alpha/8 := by
    have hmul := mul_le_mul_of_nonneg_right hbad hV.le
    have hdiv := (div_le_div_iff₀ hV hV).2 hmul
    calc
      volume.real (D ∩ A)/V ≤ (E/threshold^2+alpha/8*V)/V := hdiv
      _ = E/threshold^2/V+(alpha/8*V)/V := by rw [add_div]
      _ = E/threshold^2/V+alpha/8 := by field_simp [ne_of_gt hV]
  have hEratio : E/threshold^2/V ≤ (1-7*alpha/8)/(1-ell)^2 := by
    have hscale1 : 0 < (1-ell)^2 := sq_pos_of_pos (by linarith)
    have hEdiv := (div_le_div_iff₀ hthresholdSq hthresholdSq).2
      (mul_le_mul_of_nonneg_right hE hthresholdSq.le)
    have hEdivV := (div_le_div_iff₀ hV hV).2
      (mul_le_mul_of_nonneg_right hEdiv hV.le)
    calc
      E/threshold^2/V ≤ ((1-7*alpha/8)*M^2*V)/threshold^2/V := hEdivV
      _ = (1-7*alpha/8)/(1-ell)^2 := by
        dsimp [threshold]
        field_simp [ne_of_gt hM, ne_of_gt hV, ne_of_gt hscale1]
  have hrecip : 1/(1-ell)^2 ≤ 1+4*ell := by
    apply (div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < 1-ell))).2
    have hell16 : ell ≤ 1/16 := by dsimp [ell]; nlinarith [halpha1]
    have hsmall : 0 ≤ 2-7*ell := by nlinarith [hell16]
    have hprod : 0 ≤ ell*(2-7*ell) := mul_nonneg hell.le hsmall
    nlinarith [hprod, sq_nonneg ell]
  have hcoef : 0 ≤ 1-7*alpha/8 := by nlinarith [halpha1]
  have hratioFactor : (1-7*alpha/8)/(1-ell)^2 ≤
      (1-7*alpha/8)*(1+4*ell) := by
    have h := mul_le_mul_of_nonneg_left hrecip hcoef
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h
  have hnumeric : (1-7*alpha/8)*(1+4*ell)+alpha/8 ≤ 1-alpha/2 := by
    dsimp [ell]
    nlinarith [sq_nonneg alpha]
  constructor
  · calc
      volume.real (D ∩ {x | u x ≤ (alpha/16)*M})/V = volume.real (D ∩ A)/V := by
        congr 2
      _ ≤ E/threshold^2/V+alpha/8 := hratio
      _ ≤ (1-7*alpha/8)/(1-ell)^2+alpha/8 := by linarith [hEratio]
  · calc
      (1-7*alpha/8)/(1-ell)^2+alpha/8 ≤
          (1-7*alpha/8)*(1+4*ell)+alpha/8 := add_le_add hratioFactor le_rfl
      _ ≤ 1-alpha/2 := hnumeric

/-- The time term in the endpoint estimate is at most the stated `alpha/8`
fraction of `M^2 |D|`. -/
private theorem dr86_time_coefficient_bound (p : PParabolic.Exponent)
    (Cp Cn sigma rho M alpha V : ℝ)
    (hCp : 0 < Cp) (hCn : 0 < Cn) (hsigma : 0 < sigma)
    (hrho : 0 < rho) (hM : 0 < M) (hV : 0 ≤ V) (halpha : 0 < alpha) :
    let delta0 := min (1/2) (alpha*sigma^p.val/(8*Cp*Cn^p.val))
    Cp*M^p.val*(Cn/(sigma*rho))^p.val*V*
      (delta0*M^(2-p.val)*rho^p.val) ≤ alpha/8*M^2*V := by
  dsimp only
  let delta0 : ℝ := min (1/2) (alpha*sigma^p.val/(8*Cp*Cn^p.val))
  have hBpow : (Cn/(sigma*rho))^p.val*rho^p.val = (Cn/sigma)^p.val := by
    have hquot : Cn/(sigma*rho) = (Cn/sigma)/rho := by field_simp
    rw [hquot, Real.div_rpow (div_nonneg hCn.le hsigma.le) hrho.le]
    exact div_mul_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos hrho p.val))
  have hMpow : M^p.val*M^(2-p.val) = M^2 := by
    rw [← Real.rpow_add hM, show p.val+(2-p.val)=2 by ring,
      ← Real.rpow_natCast]
    rfl
  have hsigPow : 0 < sigma^p.val := Real.rpow_pos_of_pos hsigma p.val
  have hCnPow : 0 < Cn^p.val := Real.rpow_pos_of_pos hCn p.val
  have hCpCn : 0 < Cp*Cn^p.val := mul_pos hCp hCnPow
  have hdelta : delta0 ≤ alpha*sigma^p.val/(8*Cp*Cn^p.val) := by
    exact min_le_right _ _
  have hmul : Cp*Cn^p.val*delta0 ≤ alpha*sigma^p.val/8 := by
    calc
      Cp*Cn^p.val*delta0 ≤ Cp*Cn^p.val*(alpha*sigma^p.val/(8*Cp*Cn^p.val)) :=
        mul_le_mul_of_nonneg_left hdelta hCpCn.le
      _ = alpha*sigma^p.val/8 := by field_simp [ne_of_gt hCp, ne_of_gt hCnPow]
  have hscaled : Cp*delta0*(Cn/sigma)^p.val ≤ alpha/8 := by
    rw [Real.div_rpow hCn.le hsigma.le]
    have hdiv := (div_le_div_iff₀ hsigPow hsigPow).2
      (mul_le_mul_of_nonneg_right hmul hsigPow.le)
    calc
      Cp*delta0*(Cn^p.val/sigma^p.val) ≤
          (alpha*sigma^p.val/8)/sigma^p.val := by
            simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hdiv
      _ = alpha/8 := by field_simp [ne_of_gt hsigPow]
  have hprod : M^p.val*(Cn/(sigma*rho))^p.val*rho^p.val*M^(2-p.val) =
      (Cn/sigma)^p.val*M^2 := by
    calc
      _ = M^p.val*((Cn/(sigma*rho))^p.val*rho^p.val)*M^(2-p.val) := by ring
      _ = M^p.val*(Cn/sigma)^p.val*M^(2-p.val) := by rw [hBpow]
      _ = (Cn/sigma)^p.val*(M^p.val*M^(2-p.val)) := by ring
      _ = (Cn/sigma)^p.val*M^2 := by rw [hMpow]
  calc
    Cp*M^p.val*(Cn/(sigma*rho))^p.val*V*
        (delta0*M^(2-p.val)*rho^p.val) =
        (Cp*delta0*(M^p.val*(Cn/(sigma*rho))^p.val*rho^p.val*M^(2-p.val)))*V := by ring
    _ = (Cp*delta0*(Cn/sigma)^p.val*M^2)*V := by rw [hprod]; ring
    _ ≤ (alpha/8*M^2)*V := by
      have hnon : 0 ≤ M^2*V := mul_nonneg (sq_nonneg M) hV
      have h := mul_le_mul_of_nonneg_right hscaled hnon
      nlinarith [h]

/-- The reciprocal-square estimate used to choose the numerical parameter. -/
private theorem dr86_reciprocal_square_bound {e : ℝ}
    (he0 : 0 ≤ e) (he1 : e ≤ 1/16) : 1/((1-e)^2) ≤ 1+4*e := by
  have hpos : 0 < 1-e := by linarith
  have hden : 0 < (1-e)^2 := sq_pos_of_pos hpos
  have hfactor : 0 ≤ 2-7*e+4*e^2 := by nlinarith
  have hprod : 0 ≤ e*(2-7*e+4*e^2) := mul_nonneg he0 hfactor
  have hpoly : 1 ≤ (1+4*e)*(1-e)^2 := by nlinarith [hprod]
  rw [div_le_iff₀ hden]
  nlinarith [hpoly]

/-- The fixed-time estimate with the trace limit, initial energy budget, and shell
bound. -/
private theorem dr86_step2_core {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) :
    let Cp : ℝ := PParabolic.Regularity.Internal.Resolutivity.Regularity.DR812Constant p
    0 < Cp ∧ PParabolic.Regularity.Internal.Resolutivity.Regularity.DR86_DR812_endpoint_property_statement p ∧
    let Cn : ℝ := 3*(n:ℝ)
    0 < Cn ∧
    ∀ (alpha : ℝ), 0 < alpha → alpha < 1 →
    let sigma : ℝ := alpha/(8*(n:ℝ))
    let ell : ℝ := alpha/16
    let delta0 : ℝ := min (1/2) (alpha*sigma^p.val/(8*Cp*Cn^p.val))
    ∀ (M rho : ℝ), 0 < M → 0 < rho →
    let T : ℝ := delta0*M^(2-p.val)*rho^p.val
    ∀ (s : ℝ) (y : PParabolic.Space n) (U : Set (PParabolic.Space n × ℝ))
      (u : PParabolic.Space n × ℝ → ℝ), IsOpen U →
      PParabolic.IsWeakSupersolution p U u →
      closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*rho) y) ×ˢ Icc s (s+T) ⊆ U →
      (∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*rho) y ×ˢ Ioo s (s+T)), 0 ≤ u z) →
      ∀ (f : PParabolic.Space n → ℝ), Integrable f (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y)) →
      Tendsto (fun r : ℝ => (ENNReal.ofReal r)⁻¹ *
        ∫⁻ t in Ioo s (s+r), ∫⁻ x, ‖u (x,t)-f x‖ₑ
          ∂(volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y))) (𝓝[>] 0) (𝓝 0) →
      alpha*(volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y)).toReal ≤
        volume.real (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y ∩ {x | M ≤ f x}) →
    ∃ phi : PParabolic.Space n → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) phi ∧ HasCompactSupport phi ∧
      (∀ x, 0 ≤ phi x ∧ phi x ≤ 1) ∧
      (∀ x ∈ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ((1-sigma)*rho) y, phi x = 1) ∧
      tsupport phi ⊆ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y ∧
      ∃ L : NNReal, LipschitzWith L phi ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi x‖ ≤ Cn/(sigma*rho)) ∧
        ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.IsWeakSupersolutionWith p U u G ∧
          ∃ Good : Set ℝ,
            (∀ᵐ t ∂volume.restrict (Ioo s (s+T)), t ∈ Good) ∧
            (∀ t ∈ Good,
              s < t ∧ t < s+T ∧
              Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
                ∫⁻ v in Ioo 0 h, eLpNorm (fun x => u (x,t+v)-u (x,t)) 1
                  (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y))) (𝓝[>] 0) (𝓝 0) ∧
              Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
                ∫⁻ v in Ioo 0 h, eLpNorm (fun x => u (x,t-v)-u (x,t)) 1
                  (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y))) (𝓝[>] 0) (𝓝 0) ∧
              Integrable (fun x => u (x,t)) (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y)) ∧
              ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y), 0 ≤ u (x,t)) ∧
            ∃ ti : ℕ → ℝ,
              StrictAnti ti ∧ Tendsto ti atTop (𝓝 s) ∧
              (∀ i, ti i ∈ Good ∧ s < ti i ∧ ti i < s+T ∧
                Integrable (fun x => u (x,ti i)) (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y))) ∧
              Tendsto (fun i => ∫ x in PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y, |u (x,ti i)-f x|)
                atTop (𝓝 0) ∧
              (∀ᵐ x ∂volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y), 0 ≤ f x) ∧
              LipschitzWith (Real.toNNReal (2*M))
                (fun r : ℝ => (min M (max (M-r) 0))^2) ∧
              Tendsto (fun i => ∫ x in PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y,
                (min M (max (M-u (x,ti i)) 0))^2*(phi x)^p.val) atTop
                (𝓝 (∫ x in PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y,
                  (min M (max (M-f x) 0))^2*(phi x)^p.val)) ∧
              (∫ x in PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y, (min M (max (M-f x) 0))^2*(phi x)^p.val) ≤
                (1-alpha)*M^2*(volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y)).toReal ∧
              (∀ x ∈ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y, M ≤ f x →
                min M (max (M-f x) 0) = 0) ∧
              (volume.real (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y \ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ((1-sigma)*rho) y) =
                (1-(1-sigma)^n)*(volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y)).toReal ∧
               volume.real (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y \ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ((1-sigma)*rho) y) ≤
                alpha/8*(volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y)).toReal) ∧
              volume.real (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y \ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ((1-sigma)*rho) y) ≤
                (n:ℝ)*sigma*(volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y)).toReal ∧
              (n:ℝ)*sigma*(volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y)).toReal =
                alpha/8*(volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y)).toReal ∧
              (0 ≤ ell ∧ ell ≤ 1/16) ∧
              (∀ e : ℝ, 0 ≤ e → e ≤ 1/16 → 1/((1-e)^2) ≤ 1+4*e) ∧
              4*ell = alpha/4 ∧
              (∀ t ∈ Good, ∀ i, ti i < t →
                closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y) ×ˢ Icc (ti i) t ⊆ U) ∧
              (∀ t ∈ Good, ∀ i, ti i < t →
                ∀ᵐ z ∂volume.restrict
                  (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y ×ˢ Ioo (ti i) t), 0 ≤ u z) ∧
              (∀ t ∈ Good, ∀ i, ti i < t →
                (∫ x in PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y,
                  (min M (max (M-u (x,t)) 0))^2*(phi x)^p.val) ≤
                  (∫ x in PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y,
                    (min M (max (M-u (x,ti i)) 0))^2*(phi x)^p.val) +
                    Cp*M^p.val*(Cn/(sigma*rho))^p.val*
                      (volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y)).toReal*(t-ti i)) ∧
              (∀ t ∈ Good,
                Cp*M^p.val*(Cn/(sigma*rho))^p.val*
                  (volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y)).toReal*(t-s) ≤
                    alpha/8*M^2*(volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y)).toReal) ∧
              (∀ t ∈ Good, ∀ i, ti i < t →
                Cp*M^p.val*(Cn/(sigma*rho))^p.val*
                  (volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y)).toReal*(t-ti i) ≤
                    alpha/8*M^2*(volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y)).toReal) ∧
              (∀ t ∈ Good, ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ((1-sigma)*rho) y),
                (max (M-u (x,t)) 0)^2 =
                  (min M (max (M-u (x,t)) 0))^2) ∧
              (∀ t ∈ Good,
                (∫ x in PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ((1-sigma)*rho) y,
                  (max (M-u (x,t)) 0)^2) ≤
                  (1-7*alpha/8)*M^2*(volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y)).toReal) ∧
              (∀ t ∈ Good,
                volume.real (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y ∩ {x | u (x,t) ≤ ell*M}) /
                    (volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y)).toReal ≤
                  (1-7*alpha/8)/(1-ell)^2+alpha/8 ∧
                (1-7*alpha/8)/(1-ell)^2+alpha/8 ≤ 1-alpha/2) ∧
              (∀ t ∈ Good, ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y),
                u (x,t) ≤ ell*M →
                  (1-ell)^2*M^2 ≤ (max (M-u (x,t)) 0)^2) ∧
              ∀ᵐ t ∂volume.restrict (Ioo s (s+T)),
                volume.real (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y ∩ {x | ell*M < u (x,t)}) ≥
                  alpha/2*(volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y)).toReal := by
  dsimp only
  refine ⟨(PParabolic.Regularity.Internal.Resolutivity.Regularity.DR812Constant_spec p).1,
    Wiener.Resolutivity.Regularity.DR86_DR812_endpoint_property p,?_⟩
  refine ⟨?_, ?_⟩
  · have hnR : (0 : ℝ) < (n:ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 1) hn)
    positivity
  intro alpha halpha halpha1
  let Cp : ℝ := PParabolic.Regularity.Internal.Resolutivity.Regularity.DR812Constant p
  intro M rho hM hrho s y U u hU hu hcover hnon f hf htrace hshare
  have hCp : 0 < Cp := by
    dsimp [Cp]
    exact (PParabolic.Regularity.Internal.Resolutivity.Regularity.DR812Constant_spec p).1
  let Cn : ℝ := 3*(n:ℝ)
  let sigma : ℝ := alpha/(8*(n:ℝ))
  let ell : ℝ := alpha/16
  let delta0 : ℝ := min (1/2) (alpha*sigma^p.val/(8*Cp*Cn^p.val))
  let T : ℝ := delta0*M^(2-p.val)*rho^p.val
  let D : Set (PParabolic.Space n) := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y
  let Din : Set (PParabolic.Space n) := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ((1-sigma)*rho) y
  have hell : 0 < ell := by dsimp [ell]; positivity
  have hell1 : ell < 1 :=
    (div_lt_self halpha (by norm_num : (1:ℝ)<16)).trans halpha1
  have hEllRange : 0 ≤ ell ∧ ell ≤ 1/16 := by
    constructor
    · exact hell.le
    · dsimp [ell]
      exact div_le_div_of_nonneg_right (le_of_lt halpha1) (by norm_num)
  have hNumericGeneral : ∀ e : ℝ, 0 ≤ e → e ≤ 1/16 →
      1/((1-e)^2) ≤ 1+4*e := by
    intro e he0 he1
    exact dr86_reciprocal_square_bound he0 he1
  have hFourEll : 4*ell=alpha/4 := by dsimp [ell]; ring
  have hCn : 0 < Cn := by dsimp [Cn]; positivity
  have hsigma : 0 < sigma := by dsimp [sigma]; positivity
  have hsigma1 : sigma < 1 := by
    dsimp [sigma]
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [div_lt_iff₀ (by positivity : (0:ℝ)<8*(n:ℝ))]
    nlinarith [halpha1,hn1]
  have hdelta : 0 < delta0 := by
    dsimp [delta0]
    apply lt_min (by norm_num)
    positivity
  have hT : 0 < T := by
    dsimp [T]
    exact mul_pos (mul_pos hdelta (Real.rpow_pos_of_pos hM _))
      (Real.rpow_pos_of_pos hrho _)
  have hstage := dr86_step1_data n hn p alpha halpha halpha1 Cp hCp
  dsimp only at hstage
  rcases hstage with ⟨hell,hell1,hstageAll⟩
  have hdata := hstageAll M rho hM hrho s y U u hU hu hcover hnon f hf htrace hshare
  rcases hdata with ⟨phi,hphi,hcompact,hphi01,hplateau,hsupport,houtside,
    L,hLip,hgrad,G,hraw,F,hFint,hFsec,Good,hGood,hGoodProps,hfnon,
    ti,hanti,htend,hti,hseqL1⟩
  have hDball : D = Metric.ball y rho := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn hrho y
  have hDopen : IsOpen D := by rw [hDball]; exact Metric.isOpen_ball
  have hDb : Bornology.IsBounded D := by rw [hDball]; exact Metric.isBounded_ball
  have hDfinite : volume D ≠ ∞ := hDb.measure_lt_top.ne
  have hDpos : 0 < (volume D).toReal := by
    have hballfinite : volume (Metric.ball y rho) ≠ ∞ := by
      simpa [← hDball] using hDfinite
    rw [hDball]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume y hrho).ne' hballfinite
  have hDsubset : D ⊆ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*rho) y := by
    intro x hx i
    have hx' : x ∈ Metric.ball y rho := by rw [← hDball]; exact hx
    have hcoord := (Metric.mem_ball.mp hx')
    rw [dist_pi_lt_iff hrho] at hcoord
    have hxi : |x i-y i| < rho := by simpa only [Real.dist_eq] using hcoord i
    exact lt_of_lt_of_le hxi (by linarith)
  have hDclosureSub : closure D ⊆ closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*rho) y) :=
    closure_mono hDsubset
  have hcoverD : closure D ×ˢ Icc s (s+T) ⊆ U :=
    (Set.prod_mono hDclosureSub le_rfl).trans hcover
  have hDinSub : Din ⊆ D := by
    intro x hx i
    have hle : (1-sigma)*rho ≤ rho := by nlinarith
    exact lt_of_lt_of_le (hx i) hle
  have hDine : IsOpen Din := by
    change IsOpen (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ((1-sigma)*rho) y)
    rw [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (mul_pos (by linarith : 0 < 1-sigma) hrho) y]
    exact Metric.isOpen_ball
  have hDinfinite : volume Din ≠ ∞ :=
    (hDb.subset hDinSub).measure_lt_top.ne
  have hShellFull := dr86_cube_shell_measure hn alpha rho halpha halpha1 hrho y
  have hShellExact : volume.real (D \ Din) =
      (1-(1-sigma)^n)*(volume D).toReal := by
    rcases hShellFull with ⟨hExact,_,_,_⟩
    simpa [D,Din,sigma] using hExact
  have hShellIntermediate : volume.real (D \ Din) ≤
      (n:ℝ)*sigma*(volume D).toReal := by
    rcases hShellFull with ⟨_,hIntermediate,_,_⟩
    simpa [D,Din,sigma] using hIntermediate
  have hShellScale : (n:ℝ)*sigma*(volume D).toReal =
      alpha/8*(volume D).toReal := by
    rcases hShellFull with ⟨_,_,hScale,_⟩
    simpa [D,Din,sigma] using hScale
  have hShellBound : volume.real (D \ Din) ≤ alpha/8*(volume D).toReal := by
    rcases hShellFull with ⟨_,_,_,hFinal⟩
    simpa [D,Din,sigma] using hFinal
  have hShellPair : volume.real (D \ Din) =
      (1-(1-sigma)^n)*(volume D).toReal ∧
      volume.real (D \ Din) ≤ alpha/8*(volume D).toReal :=
    ⟨hShellExact,hShellBound⟩
  have hScalarLip : LipschitzWith (Real.toNNReal (2*M))
      (fun r : ℝ => (min M (max (M-r) 0))^2) :=
    PParabolic.Regularity.Internal.Resolutivity.Regularity.capped_quadratic_deficit_squared_lipschitz hM.le
  have hInitialBudget : (∫ x in D,
      (min M (max (M-f x) 0))^2*(phi x)^p.val) ≤
        (1-alpha)*M^2*(volume D).toReal := by
    exact dr86_initial_budget D hDfinite M alpha hM f hf hfnon phi
      hphi.continuous hphi01 p hshare
  have hDonorZero : ∀ x ∈ D, M ≤ f x →
      min M (max (M-f x) 0) = 0 := by
    intro x _ hMx
    rw [max_eq_right (by linarith : M-f x ≤ 0)]
    exact min_eq_right hM.le
  have hInitialLimit : Tendsto (fun i => ∫ x in D,
      (min M (max (M-u (x,ti i)) 0))^2*(phi x)^p.val) atTop
      (𝓝 (∫ x in D, (min M (max (M-f x) 0))^2*(phi x)^p.val)) := by
    apply dr86_weighted_initial_energy_limit p D hDfinite M hM phi
      hphi.continuous hphi01 f hf (fun i x => u (x,ti i))
    · intro i
      exact (hti i).2.2.2
    · simpa only [] using hseqL1
  have hLocalNonnegAll : ∀ t ∈ Good, ∀ i, ti i < t →
      ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo (ti i) t), 0 ≤ u z := by
    intro t ht i hti_t
    rcases hGoodProps t ht with ⟨_,htT,_,_,_,_⟩
    rcases hti i with ⟨_,hsi,_,_⟩
    have hIoo : Ioo (ti i) t ⊆ Ioo s (s+T) := by
      intro r hr
      exact ⟨lt_trans hsi hr.1, lt_trans hr.2 htT⟩
    apply hnon.filter_mono
    apply ae_mono
    apply Measure.restrict_mono
    · exact Set.prod_mono hDsubset hIoo
    · exact le_rfl
  have hEndpoint (t : ℝ) (ht : t ∈ Good) (i : ℕ) (hti_t : ti i < t) :
      (∫ x in D, (min M (max (M-u (x,t)) 0))^2*(phi x)^p.val) ≤
        (∫ x in D, (min M (max (M-u (x,ti i)) 0))^2*(phi x)^p.val) +
          Cp*M^p.val*(Cn/(sigma*rho))^p.val*(volume D).toReal*(t-ti i) := by
    rcases hGoodProps t ht with ⟨hst,htT,hright,hleft,hInt,hnon_t⟩
    rcases hti i with ⟨hGi,hsi,hiT,hInti⟩
    rcases hGoodProps (ti i) hGi with ⟨_,_,hright_i,_,_,_⟩
    have hIcc : Icc (ti i) t ⊆ Icc s (s+T) := by
      intro r hr
      exact ⟨le_trans hsi.le hr.1, le_trans hr.2 htT.le⟩
    have hcoverEnd : closure D ×ˢ Icc (ti i) t ⊆ U :=
      (Set.prod_mono subset_rfl hIcc).trans hcoverD
    have hnonEnd := hLocalNonnegAll t ht i hti_t
    have hfs : MemLp (fun x => u (x,ti i)) 1 (volume.restrict D) :=
      memLp_one_iff_integrable.mpr hInti
    have hft : MemLp (fun x => u (x,t)) 1 (volume.restrict D) :=
      memLp_one_iff_integrable.mpr hInt
    have hgradB : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi x‖ ≤ Cn/(sigma*rho) := by
      simpa [Cn] using hgrad
    exact Wiener.Resolutivity.Regularity.DR86_DR812_endpoint_property p n hn U u G hU hraw D hDopen hDb (ti i) t M
      (Cn/(sigma*rho)) hti_t hM phi hphi ⟨L,hLip⟩ hcompact hsupport
      hphi01 hgradB hcoverEnd hnonEnd (fun x => u (x,ti i))
      (fun x => u (x,t)) hfs hright_i hft hleft
  have hEndpointCover : ∀ t ∈ Good, ∀ i, ti i < t →
      closure D ×ˢ Icc (ti i) t ⊆ U := by
    intro t ht i hti_t
    rcases hGoodProps t ht with ⟨hst,htT,_,_,_,_⟩
    rcases hti i with ⟨_,hsi,_,_⟩
    have hIcc : Icc (ti i) t ⊆ Icc s (s+T) := by
      intro r hr
      exact ⟨le_trans hsi.le hr.1, le_trans hr.2 htT.le⟩
    exact (Set.prod_mono subset_rfl hIcc).trans hcoverD
  have hdurationLimit (t : ℝ) (ht : t ∈ Good) :
      Tendsto (fun i => Cp*M^p.val*(Cn/(sigma*rho))^p.val*(volume D).toReal*(t-ti i))
        atTop (𝓝 (Cp*M^p.val*(Cn/(sigma*rho))^p.val*(volume D).toReal*(t-s))) := by
    have hdiff : Tendsto (fun i : ℕ => t-ti i) atTop (𝓝 (t-s)) :=
      tendsto_const_nhds.sub htend
    let K : ℝ := Cp*M^p.val*(Cn/(sigma*rho))^p.val*(volume D).toReal
    have hK : Tendsto (fun i : ℕ => K*(t-ti i)) atTop (𝓝 (K*(t-s))) :=
      tendsto_const_nhds.mul hdiff
    have hfun :
        (fun i : ℕ => Cp*M^p.val*(Cn/(sigma*rho))^p.val*(volume D).toReal*(t-ti i)) =
          (fun i => K*(t-ti i)) := by
      funext i
      dsimp [K]
    rw [hfun]
    simpa only [K] using hK
  have hTimeBoundAll : ∀ t ∈ Good,
      Cp*M^p.val*(Cn/(sigma*rho))^p.val*(volume D).toReal*(t-s) ≤
        alpha/8*M^2*(volume D).toReal := by
    intro t ht
    rcases hGoodProps t ht with ⟨hst,htT,_,_,_,_⟩
    have htimeT := dr86_time_coefficient_bound p Cp Cn sigma rho M alpha
      (volume D).toReal hCp hCn hsigma hrho hM (ENNReal.toReal_nonneg) halpha
    have hdt : 0 ≤ t-s ∧ t-s ≤ T := ⟨by linarith [hst], by linarith [htT]⟩
    have hcoef : 0 ≤ Cp*M^p.val*(Cn/(sigma*rho))^p.val*(volume D).toReal := by
      positivity
    calc
      _ ≤ Cp*M^p.val*(Cn/(sigma*rho))^p.val*(volume D).toReal*T :=
        mul_le_mul_of_nonneg_left hdt.2 hcoef
      _ ≤ alpha/8*M^2*(volume D).toReal := by
        simpa [T,delta0,Cn,sigma] using htimeT
  have hTimeTermAll : ∀ t ∈ Good, ∀ i, ti i < t →
      Cp*M^p.val*(Cn/(sigma*rho))^p.val*(volume D).toReal*(t-ti i) ≤
        alpha/8*M^2*(volume D).toReal := by
    intro t ht i hti_t
    have hsi : s < ti i := (hti i).2.1
    have hcoef : 0 ≤ Cp*M^p.val*(Cn/(sigma*rho))^p.val*(volume D).toReal := by
      positivity
    calc
      Cp*M^p.val*(Cn/(sigma*rho))^p.val*(volume D).toReal*(t-ti i) ≤
          Cp*M^p.val*(Cn/(sigma*rho))^p.val*(volume D).toReal*(t-s) :=
        mul_le_mul_of_nonneg_left (by linarith) hcoef
      _ ≤ alpha/8*M^2*(volume D).toReal := hTimeBoundAll t ht
  have huncappedEq : ∀ t ∈ Good,
      ∀ᵐ x ∂volume.restrict Din,
        (max (M-u (x,t)) 0)^2 = (min M (max (M-u (x,t)) 0))^2 := by
    intro t ht
    rcases hGoodProps t ht with ⟨_,_,_,_,_,hnon_t⟩
    have hnonDin : ∀ᵐ x ∂volume.restrict Din, 0 ≤ u (x,t) := by
      apply hnon_t.filter_mono
      apply ae_mono
      exact Measure.restrict_mono hDinSub le_rfl
    filter_upwards [hnonDin] with x hx
    have hmax : max (M-u (x,t)) 0 ≤ M := max_le (by linarith) hM.le
    rw [min_eq_right hmax]
  have hpointwise (t : ℝ) (ht : t ∈ Good) :
      (∫ x in Din, (max (M-u (x,t)) 0)^2) ≤
          (1-7*alpha/8)*M^2*(volume D).toReal ∧
        (volume.real (D ∩ {x | u (x,t) ≤ ell*M})/(volume D).toReal ≤
          (1-7*alpha/8)/(1-ell)^2+alpha/8 ∧
         (1-7*alpha/8)/(1-ell)^2+alpha/8 ≤ 1-alpha/2) := by
    rcases hGoodProps t ht with ⟨hst,htT,hright,hleft,hInt,hnon_t⟩
    have hEventually : ∀ᶠ i : ℕ in atTop, ti i < t :=
      htend.eventually (eventually_lt_nhds hst)
    have hEndpointEventually : ∀ᶠ i : ℕ in atTop,
        (∫ x in D, (min M (max (M-u (x,t)) 0))^2*(phi x)^p.val) ≤
          (∫ x in D, (min M (max (M-u (x,ti i)) 0))^2*(phi x)^p.val) +
            Cp*M^p.val*(Cn/(sigma*rho))^p.val*(volume D).toReal*(t-ti i) := by
      filter_upwards [hEventually] with i hi
      exact hEndpoint t ht i hi
    have hRightLimit := hInitialLimit.add (hdurationLimit t ht)
    have hlimEnergy : (∫ x in D,
        (min M (max (M-u (x,t)) 0))^2*(phi x)^p.val) ≤
        (∫ x in D, (min M (max (M-f x) 0))^2*(phi x)^p.val) +
          Cp*M^p.val*(Cn/(sigma*rho))^p.val*(volume D).toReal*(t-s) :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hRightLimit hEndpointEventually
    have htimeBound := hTimeBoundAll t ht
    have hweightedBound : (∫ x in D,
        (min M (max (M-u (x,t)) 0))^2*(phi x)^p.val) ≤
        (1-7*alpha/8)*M^2*(volume D).toReal := by
      calc
        _ ≤ (∫ x in D, (min M (max (M-f x) 0))^2*(phi x)^p.val) +
            Cp*M^p.val*(Cn/(sigma*rho))^p.val*(volume D).toReal*(t-s) := hlimEnergy
        _ ≤ (1-alpha)*M^2*(volume D).toReal+
            alpha/8*M^2*(volume D).toReal := add_le_add hInitialBudget htimeBound
        _ = (1-7*alpha/8)*M^2*(volume D).toReal := by ring
    have hinner := dr86_inner_deficit_bound D Din hDinSub hDine.measurableSet
      hDfinite M hM (fun x => u (x,t)) hInt hnon_t phi hphi.continuous
      hphi01 hplateau p ((1-7*alpha/8)*M^2*(volume D).toReal) hweightedBound
    have hfrac := dr86_low_fraction_bound D Din hDinSub hDfinite hDinfinite M alpha
      (volume D).toReal ((1-7*alpha/8)*M^2*(volume D).toReal) hM halpha p
      halpha1 hDpos (fun x => u (x,t)) hInt hnon_t hinner le_rfl hShellPair.2
    exact ⟨hinner, by simpa [ell] using hfrac⟩
  have hsubsetLowerAll : ∀ t ∈ Good,
      ∀ᵐ x ∂volume.restrict D,
        u (x,t) ≤ ell*M → (1-ell)^2*M^2 ≤ (max (M-u (x,t)) 0)^2 := by
    intro t ht
    rcases hGoodProps t ht with ⟨_,_,_,_,_,hnon_t⟩
    filter_upwards [hnon_t] with x hx
    intro hlow
    have hmaxnon : 0 ≤ M-u (x,t) := by nlinarith
    rw [max_eq_left hmaxnon]
    have hthreshold : (1-ell)*M ≤ M-u (x,t) := by nlinarith
    have hthresholdNon : 0 ≤ (1-ell)*M := mul_nonneg (by linarith) hM.le
    have hsq : 0 ≤ (M-u (x,t))^2-((1-ell)*M)^2 := by
      rw [show (M-u (x,t))^2-((1-ell)*M)^2 =
        ((M-u (x,t))-(1-ell)*M)*((M-u (x,t))+(1-ell)*M) by ring]
      exact mul_nonneg (sub_nonneg.mpr hthreshold)
        (add_nonneg (le_trans hthresholdNon hthreshold) hthresholdNon)
    nlinarith [hsq]
  have hfinal (t : ℝ) (ht : t ∈ Good) :
      volume.real (D ∩ {x | ell*M < u (x,t)}) ≥ alpha/2*(volume D).toReal := by
    have hlow := (hpointwise t ht).2.1
    let A : Set (PParabolic.Space n) := {x | u (x,t) ≤ ell*M}
    let muD : Measure (PParabolic.Space n) := volume.restrict D
    let : IsFiniteMeasure muD := isFiniteMeasure_restrict.mpr hDfinite
    have hA : NullMeasurableSet A muD := by
      have hInt := (hGoodProps t ht).2.2.2.2.1
      exact nullMeasurableSet_le hInt.aestronglyMeasurable.aemeasurable aemeasurable_const
    have hsum := MeasureTheory.measureReal_add_measureReal_compl₀ hA
    have hbad : muD.real A = volume.real (D ∩ A) := by
      rw [MeasureTheory.measureReal_restrict_apply₀ hA]
      simp only [Set.inter_comm]
    have hgood : muD.real Aᶜ = volume.real (D ∩ Aᶜ) := by
      rw [MeasureTheory.measureReal_restrict_apply₀ hA.compl]
      simp only [Set.inter_comm]
    have htotal : volume.real (D ∩ A)+volume.real (D ∩ Aᶜ)=volume.real D := by
      simpa only [hbad,hgood,MeasureTheory.measureReal_restrict_apply_univ,muD] using hsum
    change volume.real (D ∩ A)+volume.real (D ∩ Aᶜ)=(volume D).toReal at htotal
    have hbadbound : volume.real (D ∩ A) ≤ (1-alpha/2)*(volume D).toReal := by
      have hmul := (div_le_iff₀ hDpos).1 hlow
      calc
        volume.real (D ∩ A) ≤
            ((1-7*alpha/8)/(1-ell)^2+alpha/8)*(volume D).toReal := by
          simpa [A] using hmul
        _ ≤ (1-alpha/2)*(volume D).toReal :=
          mul_le_mul_of_nonneg_right (hpointwise t ht).2.2 ENNReal.toReal_nonneg
    have hset : D ∩ {x | ell*M < u (x,t)} = D ∩ Aᶜ := by
      ext x
      simp [A, not_le]
    rw [hset]
    nlinarith [htotal,hbadbound,halpha1]
  have hFinalAE : ∀ᵐ t ∂volume.restrict (Ioo s (s+T)),
      volume.real (D ∩ {x | ell*M < u (x,t)}) ≥ alpha/2*(volume D).toReal := by
    filter_upwards [hGood] with t ht
    exact hfinal t ht
  refine ⟨phi,hphi,hcompact,hphi01,hplateau,hsupport,L,hLip,?_,G,hraw,
    Good,hGood,hGoodProps,ti,hanti,htend,hti,hseqL1,hfnon,hScalarLip,hInitialLimit,
    hInitialBudget,hDonorZero,hShellPair,hShellIntermediate,hShellScale,hEllRange,
    hNumericGeneral,hFourEll,hEndpointCover,hLocalNonnegAll,hEndpoint,?_,?_,
    huncappedEq,?_,?_,?_,?_⟩
  · simpa [Cn] using hgrad
  · intro t ht
    exact hTimeBoundAll t ht
  · intro t ht i hti_t
    exact hTimeTermAll t ht i hti_t
  · intro t ht
    exact (hpointwise t ht).1
  · intro t ht
    exact (hpointwise t ht).2
  · exact hsubsetLowerAll
  · simpa [D,ell,T,delta0,Cn,sigma] using hFinalAE

set_option linter.dupNamespace false in
/-- The cutoff, source trace, and early-slice conclusions. -/
alias _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.DR86_step1 := DR86_step1_claim1

set_option linter.dupNamespace false in
/-- The endpoint estimate, its trace limit, the initial and shell budgets, and
the final fraction on the original source data. -/
alias _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.DR86_step2_claim1 := dr86_step2_core

set_option linter.dupNamespace false in
/-- Passing the selected starting times to the prescribed trace and taking
complements gives the claimed almost-everywhere persistence estimate. -/
alias _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.DR86_step2_claim2 := dr86_step2_core

set_option linter.dupNamespace false in
/-- The fixed-time estimate and its limiting conclusion. -/
alias _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.DR86_step2 := dr86_step2_core

set_option linter.dupNamespace false in
/-- Cube persistence from the prescribed right `L¹` trace. The constants are
selected before the source data, and the conclusion holds at almost every time
in the source cylinder. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.DR86 (n : ℕ) (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (alpha : ℝ) (halpha : 0 < alpha) (halpha1 : alpha < 1) :
    ∃ delta0 ell : ℝ, 0 < delta0 ∧ delta0 < 1 ∧ 0 < ell ∧ ell < 1 ∧
      ∀ (M rho : ℝ), 0 < M → 0 < rho →
        let T : ℝ := delta0*M^(2-p.val)*rho^p.val
        ∀ (s : ℝ) (y : PParabolic.Space n) (U : Set (PParabolic.Space n × ℝ))
          (u : PParabolic.Space n × ℝ → ℝ), IsOpen U →
          PParabolic.IsWeakSupersolution p U u →
          closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*rho) y) ×ˢ Icc s (s+T) ⊆ U →
          (∀ᵐ z ∂volume.restrict
            (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*rho) y ×ˢ Ioo s (s+T)), 0 ≤ u z) →
          (let D := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube rho y
            ∀ (f : PParabolic.Space n → ℝ), Integrable f (volume.restrict D) →
              Tendsto (fun r : ℝ => (ENNReal.ofReal r)⁻¹ *
                ∫⁻ t in Ioo s (s+r), ∫⁻ x, ‖u (x,t)-f x‖ₑ
                  ∂(volume.restrict D)) (𝓝[>] 0) (𝓝 0) →
              alpha*(volume D).toReal ≤
                volume.real (D ∩ {x | M ≤ f x}) →
              ∀ᵐ t ∂volume.restrict (Ioo s (s+T)),
                volume.real (D ∩ {x | ell*M < u (x,t)}) ≥
                  alpha/2*(volume D).toReal) := by
  rcases Wiener.Resolutivity.Regularity.dr86_step2_core hn p with ⟨hCp,hCpEndpoint,_,hCpall⟩
  have hCpAlpha := hCpall alpha halpha halpha1
  dsimp only at hCpAlpha
  let Cp : ℝ := PParabolic.Regularity.Internal.Resolutivity.Regularity.DR812Constant p
  let Cn : ℝ := 3*(n:ℝ)
  let sigma : ℝ := alpha/(8*(n:ℝ))
  let ell : ℝ := alpha/16
  let delta0 : ℝ := min (1/2) (alpha*sigma^p.val/(8*Cp*Cn^p.val))
  have hCn : 0 < Cn := by dsimp [Cn]; positivity
  have hsigma : 0 < sigma := by dsimp [sigma]; positivity
  have hell : 0 < ell := by dsimp [ell]; positivity
  have hell1 : ell < 1 :=
    (div_lt_self halpha (by norm_num : (1:ℝ)<16)).trans halpha1
  have hdelta : 0 < delta0 := by
    dsimp [delta0]
    apply lt_min (by norm_num)
    positivity
  have hdelta1 : delta0 < 1 := by
    dsimp [delta0]
    calc
      min (1/2) (alpha*(alpha/(8*(n:ℝ)))^p.val /
          (8*Cp*(3*(n:ℝ))^p.val)) ≤ 1/2 := min_le_left _ _
      _ < 1 := by norm_num
  refine ⟨delta0,ell,hdelta,hdelta1,hell,hell1,?_⟩
  intro M rho hM hrho Tsource s y U u hU hu hcover hnon D f hf htrace hshare
  dsimp [delta0,ell,Cn,sigma]
  have hdata := hCpAlpha M rho hM hrho s y U u hU hu hcover hnon f hf htrace hshare
  rcases hdata with ⟨phi,hphi,hcompact,hphi01,hplateau,hsupport,L,hLip,
    hgrad,G,hraw,Good,hGood,hGoodProps,ti,hanti,htend,hti,hseqL1,hfnon,
    hScalarLip,hInitialLimit,hInitialBudget,hDonorZero,hShellPair,hShellIntermediate,
    hShellScale,hEllRange,hNumericGeneral,hFourEll,hEndpointCover,hLocalNonneg,
    hEndpoint,hTimeBound,hTimeTerm,huncappedEq,hinner,hpointwise,hsubsetLower,
    hFinalAE⟩
  exact hFinalAE

end Wiener.Resolutivity.Regularity
