/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Elliptic.Equation.Structure
public import PParabolic.Coefficient.Foundations.ShiftedField
public import PParabolic.Equation.Coefficient.Weak
import PParabolic.Coefficient.Resolutivity.Envelope

/-! The signed cutoff test and strict-monotonicity compactness for the local stability step of
`thm:coefficient-resolutivity` (forthcoming revision of arXiv:2610.26466) (KKP Theorem 5.3). -/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace PParabolic.Coefficient.Internal

open Equation.LocalEnergy.Weak (testSpatialGradient testTimeDerivative)
open Equation.Internal.LocalEnergy.Weak (memLp_testSpatialGradient memLp_testTimeDerivative)
open Equation.Internal.LocalEnergy.Weak.Raw (HasEnergyOnOpen)

/-- A countable dense sequence in a compact set detects the minimum of each continuous fiber. -/
private theorem exists_measurable_positive_gap {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [SecondCountableTopology E] {μ : Measure Ω}
    {S : Set E} (hS : IsCompact S) (hne : S.Nonempty)
    (f : Ω → E → ℝ) (hm : ∀ x ∈ S, AEMeasurable (fun z => f z x) μ)
    (hc : ∀ᵐ z ∂μ, ContinuousOn (f z) S)
    (hp : ∀ᵐ z ∂μ, ∀ x ∈ S, 0 < f z x) :
    ∃ m : Ω → ℝ, Measurable m ∧ ∀ᵐ z ∂μ, 0 < m z ∧ ∀ x ∈ S, m z ≤ f z x := by
  let : Nonempty S := hne.to_subtype
  obtain ⟨s, hs⟩ := exists_dense_seq S
  let m₀ : Ω → ℝ := fun z => ⨅ i : ℕ, f z (s i)
  have hm₀ : AEMeasurable m₀ μ := AEMeasurable.iInf (fun i => hm (s i) (s i).property)
  refine ⟨hm₀.mk m₀, hm₀.measurable_mk, ?_⟩
  filter_upwards [hc, hp, hm₀.ae_eq_mk] with z hzc hzp hzm
  rw [← hzm]
  obtain ⟨x, hx, hxmin⟩ := hS.exists_isMinOn hne hzc
  have hmin (i : ℕ) : f z x ≤ f z (s i) := hxmin (s i).property
  have hbdd : BddBelow (range fun i : ℕ => f z (s i)) := by
    refine ⟨f z x, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hmin i
  refine ⟨(hzp x hx).trans_le (le_ciInf hmin), ?_⟩
  intro y hy
  have hclosed : IsClosed {v : S | m₀ z ≤ f z v} :=
    isClosed_le continuous_const (continuousOn_iff_continuous_domRestrict.mp hzc)
  exact hs.induction_on (p := fun v : S => m₀ z ≤ f z v) (⟨y, hy⟩ : S) hclosed
    (ciInf_le hbdd)

/-- On bounded gradient pairs separated by `δ`, strict monotonicity gives an
almost everywhere positive gap that depends measurably on the space-time point. -/
theorem exists_field_gap {n : ℕ} (A : StructureOperator n)
    {μ : Measure (Space n × ℝ)} (hmeas : ∀ ξ, AEMeasurable (fun z => A z ξ) μ)
    (hA : ∀ᵐ z ∂μ, Continuous (A z) ∧
      ∀ ξ η, ξ ≠ η → 0 < inner ℝ (A z ξ - A z η) (ξ - η))
    (R δ : ℝ) (hδ : 0 < δ) :
    ∃ m : Space n × ℝ → ℝ, Measurable m ∧ ∀ᵐ z ∂μ, 0 < m z ∧
      ∀ ξ η : HilbertVec n, ‖ξ‖ ≤ R → ‖η‖ ≤ R → δ ≤ ‖ξ - η‖ →
        m z ≤ inner ℝ (A z ξ - A z η) (ξ - η) := by
  let S := (Metric.closedBall (0 : HilbertVec n) R ×ˢ Metric.closedBall (0 : HilbertVec n) R) ∩
    {v : HilbertVec n × HilbertVec n | δ ≤ ‖v.1 - v.2‖}
  have hS : IsCompact S := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
    (isClosed_le continuous_const ((continuous_fst.sub continuous_snd).norm))
  have mem_S (ξ η : HilbertVec n) (hξ : ‖ξ‖ ≤ R) (hη : ‖η‖ ≤ R) (hsep : δ ≤ ‖ξ - η‖) :
      (ξ, η) ∈ S := ⟨⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hξ,
                       by simpa only [Metric.mem_closedBall, dist_zero_right] using hη⟩, hsep⟩
  by_cases hne : S.Nonempty
  · let f := fun (z : Space n × ℝ) (v : HilbertVec n × HilbertVec n) =>
      inner ℝ (A z v.1 - A z v.2) (v.1 - v.2)
    have hm (v : HilbertVec n × HilbertVec n) : AEMeasurable (fun z => f z v) μ :=
      (continuous_id.inner continuous_const).measurable.comp_aemeasurable
        ((hmeas v.1).sub (hmeas v.2))
    have hc : ∀ᵐ z ∂μ, ContinuousOn (f z) S := by
      filter_upwards [hA] with z hz
      exact (((hz.1.comp continuous_fst).sub (hz.1.comp continuous_snd)).inner
        (continuous_fst.sub continuous_snd)).continuousOn
    have hp : ∀ᵐ z ∂μ, ∀ v ∈ S, 0 < f z v := by
      filter_upwards [hA] with z hz
      intro v hv
      have hd : δ ≤ ‖v.1 - v.2‖ := hv.2
      refine hz.2 v.1 v.2 (fun he => hδ.not_ge ?_)
      simpa only [he, sub_self, norm_zero] using hd
    obtain ⟨m, hm, hmb⟩ := exists_measurable_positive_gap hS hne f (fun v _ => hm v) hc hp
    exact ⟨m, hm, hmb.mono fun _ hz =>
      ⟨hz.1, fun ξ η hξ hη hsep => hz.2 (ξ, η) (mem_S ξ η hξ hη hsep)⟩⟩
  · exact ⟨fun _ => 1, measurable_const, Eventually.of_forall fun _ =>
      ⟨one_pos, fun ξ η hξ hη hsep => (hne ⟨(ξ, η), mem_S ξ η hξ hη hsep⟩).elim⟩⟩

/-- Uniform local `Lp` bounds make the large-gradient sets uniformly small. -/
theorem exists_uniform_gradient_tail {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} (p : Exponent) (G : ℕ → Ω → E)
    {C : ℝ} (hG : ∀ i, MemLp (G i) p.q μ ∧ lpNorm (G i) p.q μ ≤ C)
    (b : ℝ≥0∞) (hb : 0 < b) (hbtop : b ≠ ∞) :
    ∃ R : ℝ, ∀ i, μ {z | R ≤ ‖G i z‖} ≤ b := by
  let B : ℝ≥0∞ := (ENNReal.ofReal C) ^ p.val
  have hB : B ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg p.pos.le ENNReal.ofReal_ne_top
  have hBb : B / b ≠ ∞ := ENNReal.div_ne_top hB hb.ne'
  have hlim : Tendsto (fun R : ℝ => ENNReal.ofReal (R ^ p.val)) atTop (𝓝 ∞) :=
    ENNReal.tendsto_ofReal_atTop.comp (tendsto_rpow_atTop p.pos)
  obtain ⟨R, hR, hbig⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((tendsto_order.mp hlim).1 _ (lt_top_iff_ne_top.mpr hBb))).exists
  have hbig' : B ≤ b * (ENNReal.ofReal R) ^ p.val := by
    rw [ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans hR) p.pos.le, mul_comm]
    exact (ENNReal.div_le_iff_le_mul (Or.inl hb.ne') (Or.inl hbtop)).mp hbig.le
  refine ⟨R, fun i => ?_⟩
  have hbound := mul_meas_ge_le_pow_eLpNorm' μ p.q_ne_zero ENNReal.ofReal_ne_top
    (f := G i) (ENNReal.ofReal R)
  have hset : {z | ENNReal.ofReal R ≤ ‖G i z‖ₑ} = {z | R ≤ ‖G i z‖} := by
    ext z
    change ENNReal.ofReal R ≤ ‖G i z‖ₑ ↔ R ≤ ‖G i z‖
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)]
  have hpow : eLpNorm (G i) p.q μ ^ p.val ≤ B :=
    ENNReal.rpow_le_rpow (by rw [← ofReal_lpNorm (hG i).1]; exact ENNReal.ofReal_le_ofReal (hG i).2)
      p.pos.le
  have hRpos : (ENNReal.ofReal R) ^ p.val ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hR))
      ENNReal.ofReal_ne_top).ne'
  have hRtop : (ENNReal.ofReal R) ^ p.val ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg p.pos.le ENNReal.ofReal_ne_top
  rw [hset, p.q_toReal] at hbound
  rw [← ENNReal.mul_le_mul_iff_right hRpos hRtop, mul_comm _ b]
  exact hbound.trans (hpow.trans hbig')

/-- The sublevel sets of an almost everywhere positive gap have vanishing measure. -/
theorem exists_small_gap_sublevel {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {m : Ω → ℝ} (hm : Measurable m)
    (hpos : ∀ᵐ z ∂μ, 0 < m z) (b : ℝ≥0∞) (hb : 0 < b) :
    ∃ t : ℝ, 0 < t ∧ μ {z | m z ≤ t} ≤ b := by
  let t (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let S (j : ℕ) := {z | m z ≤ t j}
  have hS : Antitone S := by
    intro i j hij z hz
    exact hz.trans (one_div_le_one_div_of_le (by positivity : 0 < (i : ℝ) + 1)
      (add_le_add (Nat.cast_le.mpr hij) le_rfl))
  have hnull : μ (⋂ j, S j) = 0 := by
    refine measure_mono_null (t := {z | ¬ 0 < m z}) ?_ (ae_iff.mp hpos)
    intro z hz hzp
    exact hzp.not_ge (ge_of_tendsto' ht fun j => show m z ≤ t j from mem_iInter.mp hz j)
  have hlim : Tendsto (fun j => μ (S j)) atTop (𝓝 0) := by
    rw [← hnull]
    exact tendsto_measure_iInter_atTop
      (fun j => (measurableSet_le hm (measurable_const (a := t j))).nullMeasurableSet)
      hS ⟨0, measure_ne_top μ _⟩
  obtain ⟨j, hj⟩ := (ENNReal.tendsto_nhds_zero.mp hlim b hb).exists
  exact ⟨t j, by dsimp [t]; positivity, hj⟩

set_option linter.unusedVariables false in
/-- The strict-monotonicity step cited from KKP Theorem 5.3 in the local
stability proof of `thm:coefficient-resolutivity` (forthcoming revision of arXiv:2610.26466). -/
theorem strict_mono_defect_cauchy_in_measure {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (U : Set (Space n × ℝ)) (hU : IsOpen U) (A : StructureOperator n)
    (hmeas : ∀ ξ, AEMeasurable (fun z => A z ξ) (volume.restrict U))
    (hA : ∀ᵐ z ∂volume.restrict U, Continuous (A z) ∧
      ∀ ξ η, ξ ≠ η → 0 < inner ℝ (A z ξ - A z η) (ξ - η))
    (G : ℕ → Space n × ℝ → HilbertVec n)
    (hG : ∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ i,
      MemLp (G i) p.q (volume.restrict K) ∧ lpNorm (G i) p.q (volume.restrict K) ≤ C)
    (hdefect : ∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ U →
      Tendsto (fun ij : ℕ × ℕ => ∫⁻ z in K, ENNReal.ofReal
        (inner ℝ (A z (G ij.1 z) - A z (G ij.2 z)) (G ij.1 z - G ij.2 z)))
        (atTop ×ˢ atTop) (𝓝 0)) :
    ∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ U →
      TendstoInMeasure (volume.restrict K) (fun ij : ℕ × ℕ => G ij.1 - G ij.2)
        (atTop ×ˢ atTop) 0 := by
  intro K hK hKU
  let μ : Measure (Space n × ℝ) := volume.restrict K
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hμ : μ ≤ volume.restrict U := Measure.restrict_mono_set _ hKU
  obtain ⟨C, hC⟩ := hG K hK hKU
  apply tendstoInMeasure_iff_norm.mpr
  intro δ hδ
  simp only [Pi.sub_apply, Pi.zero_apply, sub_zero]
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  let b := min ε 1 / 2 / 2
  have hb : 0 < b := ENNReal.half_pos (ENNReal.half_pos (lt_min hε zero_lt_one).ne').ne'
  have hbudget : (b + b) + (b + b) ≤ ε := by
    simp only [b, ENNReal.add_halves, min_le_left]
  have hbtop : b ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (ENNReal.half_le_self.trans (ENNReal.half_le_self.trans (min_le_right _ _)))
  obtain ⟨R, htail⟩ := exists_uniform_gradient_tail p G hC b hb hbtop
  obtain ⟨m, hm, hmgap⟩ :=
    exists_field_gap A (fun ξ => (hmeas ξ).mono_measure hμ) (ae_mono hμ hA) R δ hδ
  obtain ⟨t, ht, hsmall⟩ := exists_small_gap_sublevel hm (hmgap.mono fun _ h => h.1) b hb
  let target (ij : ℕ × ℕ) := {z | δ ≤ ‖G ij.1 z - G ij.2 z‖}
  let tail (i : ℕ) := {z | R ≤ ‖G i z‖}
  let bad := {z | m z ≤ t}
  let good (ij : ℕ × ℕ) :=
    target ij ∩ ({z | ‖G ij.1 z‖ ≤ R} ∩ ({z | ‖G ij.2 z‖ ≤ R} ∩ {z | t ≤ m z}))
  let d (ij : ℕ × ℕ) (z : Space n × ℝ) :=
    ENNReal.ofReal (inner ℝ (A z (G ij.1 z) - A z (G ij.2 z)) (G ij.1 z - G ij.2 z))
  have hnorm (i : ℕ) : AEMeasurable (fun z => ‖G i z‖) μ :=
    (hC i).1.aestronglyMeasurable.aemeasurable.norm
  have hgood (ij : ℕ × ℕ) : NullMeasurableSet (good ij) μ := by
    have hdiff : AEMeasurable (fun z => ‖G ij.1 z - G ij.2 z‖) μ :=
      (((hC ij.1).1.sub (hC ij.2).1).aestronglyMeasurable.aemeasurable).norm
    exact (hdiff.nullMeasurableSet_preimage measurableSet_Ici).inter
      (((hnorm ij.1).nullMeasurableSet_preimage measurableSet_Iic).inter
        (((hnorm ij.2).nullMeasurableSet_preimage measurableSet_Iic).inter
          (hm.aemeasurable.nullMeasurableSet_preimage measurableSet_Ici)))
  have htpos : 0 < ENNReal.ofReal t := ENNReal.ofReal_pos.mpr ht
  have hdt : ∀ᶠ ij : ℕ × ℕ in atTop ×ˢ atTop,
      (∫⁻ z, d ij z ∂μ) ≤ ENNReal.ofReal t * b :=
    ENNReal.tendsto_nhds_zero.mp (hdefect K hK hKU) _ (ENNReal.mul_pos htpos.ne' hb.ne')
  filter_upwards [hdt] with ij hij
  have hcover : target ij ⊆ (tail ij.1 ∪ tail ij.2) ∪ (bad ∪ good ij) := by
    intro z hz
    by_cases h₁ : z ∈ tail ij.1
    · exact Or.inl (Or.inl h₁)
    by_cases h₂ : z ∈ tail ij.2
    · exact Or.inl (Or.inr h₂)
    by_cases h₃ : z ∈ bad
    · exact Or.inr (Or.inl h₃)
    have h₁' : ‖G ij.1 z‖ ≤ R := le_of_not_ge h₁
    have h₂' : ‖G ij.2 z‖ ≤ R := le_of_not_ge h₂
    have h₃' : t ≤ m z := le_of_not_ge h₃
    exact Or.inr (Or.inr ⟨hz, h₁', h₂', h₃'⟩)
  have hmass : ENNReal.ofReal t * μ (good ij) ≤ ∫⁻ z, d ij z ∂μ := by
    rw [← lintegral_indicator_const₀ (hgood ij)]
    apply lintegral_mono_ae
    filter_upwards [hmgap] with z hz
    by_cases h : z ∈ good ij
    · rw [indicator_of_mem h]
      exact ENNReal.ofReal_le_ofReal (h.2.2.2.trans (hz.2 _ _ h.2.1 h.2.2.1 h.1))
    · rw [indicator_of_notMem h]
      exact bot_le
  have hgood_mass : μ (good ij) ≤ b :=
    (ENNReal.mul_le_mul_iff_right htpos.ne' ENNReal.ofReal_ne_top).mp (hmass.trans hij)
  change μ (target ij) ≤ ε
  calc
    μ (target ij) ≤ μ ((tail ij.1 ∪ tail ij.2) ∪ (bad ∪ good ij)) := measure_mono hcover
    _ ≤ (μ (tail ij.1) + μ (tail ij.2)) + (μ bad + μ (good ij)) :=
      (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) (measure_union_le _ _))
    _ ≤ (b + b) + (b + b) := add_le_add (add_le_add (htail _) (htail _))
      (add_le_add hsmall hgood_mass)
    _ ≤ ε := hbudget

theorem lpNorm_flux_le {n : ℕ} (p : Exponent) {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A] {μ : Measure (Space n × ℝ)} (hμ : μ ≤ volume)
    {F : Space n × ℝ → HilbertVec n} (hF : MemLp F p.q μ) :
    lpNorm (fun z => A z (F z)) p.dual.q μ ≤ Λ * lpNorm F p.q μ ^ (p.val - 1) := by
  have hΛ := (IsPStructure.Λ_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)).le
  have hflux := memLp_flux p (ν := ν) (Λ := Λ) A hμ hF
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  have hnorm : eLpNorm (fun z => A z (F z)) p.dual.q μ ≤
      ENNReal.ofReal Λ * eLpNorm F p.q μ ^ (p.val - 1) := by
    calc
      _ ≤ eLpNorm (Λ • fun z => Equation.pFlux p (F z)) p.dual.q μ := by
        apply eLpNorm_mono_ae hflux.aestronglyMeasurable
        filter_upwards [ae_mono hμ (IsPStructure.growth (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))]
          with z hz
        simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hΛ,
          Equation.Internal.norm_pFlux] using hz (F z)
      _ = _ := by
        rw [eLpNorm_const_smul, Exponent.dual_q, Existence.Internal.eLpNorm_pFlux,
          Real.enorm_of_nonneg hΛ]
  have hfinite : ENNReal.ofReal Λ * eLpNorm F p.q μ ^ (p.val - 1) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr p.one_lt.le) hF.eLpNorm_ne_top)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_rpow, ENNReal.toReal_ofReal hΛ]
    using ENNReal.toReal_mono hfinite hnorm

theorem tendsto_pairwise_lpNorm_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r : ℝ≥0∞} (hr : 1 ≤ r) {v : ℕ → X → ℝ} {u : X → ℝ}
    (hu : MemLp u r μ) (hv : ∀ i, MemLp (v i) r μ)
    (h : Tendsto (fun i => eLpNorm (v i - u) r μ) atTop (𝓝 0)) :
    Tendsto (fun ij : ℕ × ℕ => lpNorm (v ij.1 - v ij.2) r μ)
      (atTop ×ˢ atTop) (𝓝 0) := by
  let : Fact (1 ≤ r) := ⟨hr⟩
  have hLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' v hv u hu).2 h
  have hdiff := ((hLp.comp tendsto_fst).sub (hLp.comp tendsto_snd)).norm
  simpa only [Function.comp_apply, sub_self, norm_zero, ← MemLp.toLp_sub, Lp.norm_toLp,
    toReal_eLpNorm] using hdiff

theorem lpNorm_smul_le {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure X} {r s t : ℝ≥0∞} [ENNReal.HolderTriple r s t]
    {b : X → ℝ} {f : X → E} (hb : MemLp b r μ) (hf : MemLp f s μ) :
    lpNorm (b • f) t μ ≤ lpNorm b r μ * lpNorm f s μ := by
  have hbf : MemLp (b • f) t μ := hb.smul hf
  rw [← toReal_eLpNorm, ← toReal_eLpNorm,
    ← toReal_eLpNorm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hb.eLpNorm_ne_top hf.eLpNorm_ne_top)
    (eLpNorm_smul_le_mul_eLpNorm hb.aestronglyMeasurable hf.aestronglyMeasurable)

theorem tendsto_integral_bilinear_of_bounded_of_lpNorm_zero
    {X E F ι : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] {μ : Measure X} {l : Filter ι} {r s : ℝ≥0∞}
    [Fact (1 ≤ r)] [Fact (1 ≤ s)] [ENNReal.HolderConjugate r s]
    (B : E →L[ℝ] F →L[ℝ] ℝ) {f : ι → X → E} {g : ι → X → F}
    (hf : ∀ i, MemLp (f i) r μ) (hg : ∀ i, MemLp (g i) s μ) {M : ℝ}
    (hbound : ∀ᶠ i in l, lpNorm (f i) r μ ≤ M)
    (hsmall : Tendsto (fun i => lpNorm (g i) s μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ z, B (f i z) (g i z) ∂μ) l (𝓝 0) := by
  let P := B.lpPairing μ r s
  apply squeeze_zero_norm' (a := fun i => (‖P‖ * M) * lpNorm (g i) s μ)
  · filter_upwards [hbound] with i hi
    have hpair : P ((hf i).toLp (f i)) ((hg i).toLp (g i)) =
        ∫ z, B (f i z) (g i z) ∂μ := by
      rw [ContinuousLinearMap.lpPairing_eq_integral]
      apply integral_congr_ae
      filter_upwards [(hf i).coeFn_toLp, (hg i).coeFn_toLp] with z hfz hgz
      rw [hfz, hgz]
    rw [← hpair]
    calc
      _ ≤ ‖P‖ * ‖(hf i).toLp (f i)‖ * ‖(hg i).toLp (g i)‖ := P.le_opNorm₂ _ _
      _ ≤ _ := by
        rw [Lp.norm_toLp, Lp.norm_toLp, toReal_eLpNorm, toReal_eLpNorm]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (norm_nonneg P)) lpNorm_nonneg
  · simpa only [mul_zero] using hsmall.const_mul (‖P‖ * M)

set_option linter.unusedVariables false in
/-- The signed cutoff identity and vanishing pairwise defect for the rough shifted flux. -/
theorem shifted_local_difference_test {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (Q U : Set (Space n × ℝ)) (hQ : IsOpen Q) (hU : IsOpen U) (hUQ : U ⊆ Q)
    (a : Space n × ℝ → HilbertVec n) (ha : MemLp a p.q (volume.restrict Q))
    (q : Space n × ℝ → ℝ) (hq : MemLp q ∞ (volume.restrict Q))
    (v : ℕ → Space n × ℝ → ℝ) (G : ℕ → Space n × ℝ → HilbertVec n)
    (u : Space n × ℝ → ℝ) (hv : ∀ k, HasEnergyOnOpen p Q (v k) (G k))
    (hp : MemLp u p.q (volume.restrict Q) ∧ (∀ i, MemLp (v i) p.q (volume.restrict Q)) ∧
      Tendsto (fun i => eLpNorm (v i - u) p.q (volume.restrict Q)) atTop (𝓝 0))
    (h₂ : MemLp u 2 (volume.restrict Q) ∧ (∀ i, MemLp (v i) 2 (volume.restrict Q)) ∧
      Tendsto (fun i => eLpNorm (v i - u) 2 (volume.restrict Q)) atTop (𝓝 0))
    (C : ℝ) (hG : ∀ i, MemLp (G i) p.q (volume.restrict Q) ∧
      lpNorm (G i) p.q (volume.restrict Q) ≤ C)
    (heq : ∀ (D : Set (Space n)) (b c : ℝ), IsOpen D → b < c →
      IsCompact (closure (spaceTimeCylinder D b c)) → closure (spaceTimeCylinder D b c) ⊆ U →
      ∃ N : ℕ, ∀ k ≥ N, PParabolic.Coefficient.IsWeakSolutionWith p (shiftedField A a)
        (spaceTimeCylinder D b c) (v k) (G k) q)
    (D : Set (Space n)) (s t : ℝ) (hD : IsOpen D) (hst : s < t)
    (hK : IsCompact (closure (spaceTimeCylinder D s t)))
    (hKU : closure (spaceTimeCylinder D s t) ⊆ U)
    (η : Analysis.smoothTestSubmodule (spaceTimeCylinder D s t)) :
    (∀ᶠ ij : ℕ × ℕ in (atTop ×ˢ atTop),
      (∫ z in (spaceTimeCylinder D s t), η.val z ^ (2 : ℕ) *
        inner ℝ (shiftedField A a z (G ij.1 z) - shiftedField A a z (G ij.2 z))
          (G ij.1 z - G ij.2 z)) =
      (∫ z in (spaceTimeCylinder D s t),
        η.val z * testTimeDerivative η.val z * (v ij.1 z - v ij.2 z) ^ (2 : ℕ)) -
      2 * ∫ z in (spaceTimeCylinder D s t), η.val z * (v ij.1 z - v ij.2 z) *
        inner ℝ (shiftedField A a z (G ij.1 z) - shiftedField A a z (G ij.2 z))
          (testSpatialGradient η.val z)) ∧
    Tendsto (fun ij : ℕ × ℕ =>
      (∫ z in (spaceTimeCylinder D s t),
        η.val z * testTimeDerivative η.val z * (v ij.1 z - v ij.2 z) ^ (2 : ℕ)) -
      2 * ∫ z in (spaceTimeCylinder D s t), η.val z * (v ij.1 z - v ij.2 z) *
        inner ℝ (shiftedField A a z (G ij.1 z) - shiftedField A a z (G ij.2 z))
          (testSpatialGradient η.val z)) (atTop ×ˢ atTop) (𝓝 0) ∧
    Tendsto (fun ij : ℕ × ℕ =>
      (∫ z in (spaceTimeCylinder D s t), η.val z ^ (2 : ℕ) *
        inner ℝ (shiftedField A a z (G ij.1 z) - shiftedField A a z (G ij.2 z))
          (G ij.1 z - G ij.2 z))) (atTop ×ˢ atTop) (𝓝 0) := by
  let V := spaceTimeCylinder D s t
  let μ : Measure (Space n × ℝ) := volume.restrict V
  have hVQ : V ⊆ Q := subset_closure.trans (hKU.trans hUQ)
  have hμ : μ ≤ volume.restrict Q := Measure.restrict_mono hVQ le_rfl
  let d (ij : ℕ × ℕ) := v ij.1 - v ij.2
  let F (i : ℕ) := fun z => A z (a z + G i z)
  let J (ij : ℕ × ℕ) := F ij.1 - F ij.2
  have hshift (ij : ℕ × ℕ) (z : Space n × ℝ) :
      shiftedField A a z (G ij.1 z) - shiftedField A a z (G ij.2 z) = J ij z := by
    simp only [shiftedField, J, F, Pi.sub_apply, sub_sub_sub_cancel_right]
  let B := lpNorm a p.q (volume.restrict Q) + C
  have htotal (i : ℕ) : MemLp (a + G i) p.q (volume.restrict Q) :=
    ha.add (hG i).1
  have htotalBound (i : ℕ) : lpNorm (a + G i) p.q (volume.restrict Q) ≤ B :=
    (lpNorm_add_le ha p.q_one_lt.le).trans (add_le_add_right (hG i).2 _)
  have hF (i : ℕ) : MemLp (F i) p.dual.q (volume.restrict Q) :=
    memLp_flux p (ν := ν) (Λ := Λ) A Measure.restrict_le_self (htotal i)
  let M := Λ * B ^ (p.val - 1)
  have hΛ := (IsPStructure.Λ_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)).le
  have hFbound (i : ℕ) : lpNorm (F i) p.dual.q (volume.restrict Q) ≤ M :=
    (lpNorm_flux_le p (ν := ν) (Λ := Λ) A Measure.restrict_le_self (htotal i)).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow lpNorm_nonneg (htotalBound i) (sub_nonneg.mpr p.one_lt.le)) hΛ)
  have hJ (ij : ℕ × ℕ) : MemLp (J ij) p.dual.q (volume.restrict Q) :=
    (hF ij.1).sub (hF ij.2)
  have hJbound (ij : ℕ × ℕ) : lpNorm (J ij) p.dual.q μ ≤ M + M := by
    have hle : lpNorm (J ij) p.dual.q μ ≤ lpNorm (J ij) p.dual.q (volume.restrict Q) := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact ENNReal.toReal_mono (hJ ij).eLpNorm_ne_top (eLpNorm_mono_measure _ hμ)
    exact hle.trans ((lpNorm_sub_le (hF ij.1) p.dual.q_one_lt.le).trans
      (add_le_add (hFbound ij.1) (hFbound ij.2)))
  let defect (ij : ℕ × ℕ) :=
    ∫ z, η.val z ^ (2 : ℕ) * inner ℝ (J ij z) (G ij.1 z - G ij.2 z) ∂μ
  let cutoffTerms (ij : ℕ × ℕ) :=
    (∫ z, η.val z * testTimeDerivative η.val z * (d ij z) ^ (2 : ℕ) ∂μ) -
    2 * ∫ z, η.val z * d ij z * inner ℝ (J ij z) (testSpatialGradient η.val z) ∂μ
  have hident : defect =ᶠ[atTop ×ˢ atTop] cutoffTerms := by
    obtain ⟨N, hN⟩ := heq D s t hD hst hK hKU
    have htail : ∀ᶠ i : ℕ in atTop, N ≤ i := eventually_ge_atTop N
    filter_upwards [htail.prod_mk htail] with ij hij
    exact Internal.structural_local_test hn p ν Λ A V (v ij.1) (v ij.2) (G ij.1) (G ij.2) a q
      (hN ij.1 hij.1) (hN ij.2 hij.2)
      (fun K _ hKV => ((h₂.2.1 ij.1).sub (h₂.2.1 ij.2)).mono_measure
        (Measure.restrict_mono (hKV.trans hVQ) le_rfl))
      (fun K _ hKV => (hJ ij).mono_measure (Measure.restrict_mono (hKV.trans hVQ) le_rfl)) η
  have hvalue {r : ℝ≥0∞} (hr : 1 ≤ r) (hu : MemLp u r (volume.restrict Q))
      (hv : ∀ i, MemLp (v i) r (volume.restrict Q))
      (h : Tendsto (fun i => eLpNorm (v i - u) r (volume.restrict Q)) atTop (𝓝 0)) :
      (∀ ij, MemLp (d ij) r μ) ∧
        Tendsto (fun ij => lpNorm (d ij) r μ) (atTop ×ˢ atTop) (𝓝 0) := by
    refine ⟨fun ij => ((hv ij.1).sub (hv ij.2)).mono_measure hμ, ?_⟩
    refine tendsto_pairwise_lpNorm_zero hr (hu.mono_measure hμ)
      (fun i => (hv i).mono_measure hμ) ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      (fun _ => eLpNorm_mono_measure _ hμ)
  obtain ⟨hdp, hdp0⟩ := hvalue p.q_one_lt.le hp.1 hp.2.1 hp.2.2
  obtain ⟨hd₂, hd₂0⟩ := hvalue (r := 2) (by norm_num) h₂.1 h₂.2.1 h₂.2.2
  have hη : MemLp η.val ∞ μ := η.property.1.continuous.memLp_of_hasCompactSupport η.property.2.1
  have htime : Tendsto (fun ij : ℕ × ℕ =>
      ∫ z, η.val z * testTimeDerivative η.val z * (d ij z) ^ (2 : ℕ) ∂μ)
      (atTop ×ˢ atTop) (𝓝 0) := by
    let b := η.val • testTimeDerivative η.val
    have hb : MemLp b ∞ μ := hη.smul (memLp_testTimeDerivative η.property.1 η.property.2.1 ∞ μ)
    let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    let : ENNReal.HolderConjugate 2 2 := by
      simpa only [ENNReal.ofReal_ofNat] using Real.HolderConjugate.two_two.ennrealOfReal
    let : ENNReal.HolderTriple ∞ 2 2 := (ENNReal.holderTriple_iff ∞ 2 2).2 (by simp)
    have hsmall : Tendsto (fun ij => lpNorm (b • d ij) 2 μ) (atTop ×ˢ atTop) (𝓝 0) :=
      squeeze_zero (fun _ => lpNorm_nonneg) (fun ij => lpNorm_smul_le hb (hd₂ ij))
        (by simpa only [mul_zero] using hd₂0.const_mul (lpNorm b ∞ μ))
    have hpair := tendsto_integral_bilinear_of_bounded_of_lpNorm_zero (ContinuousLinearMap.mul ℝ ℝ)
      hd₂ (fun ij => hb.smul (hd₂ ij)) (hd₂0.eventually_le_const zero_lt_one) hsmall
    apply hpair.congr'
    filter_upwards [] with ij
    apply integral_congr_ae
    filter_upwards [] with z
    change d ij z * ((η.val z * testTimeDerivative η.val z) * d ij z) =
      η.val z * testTimeDerivative η.val z * (d ij z) ^ (2 : ℕ)
    ring
  have hcross : Tendsto (fun ij : ℕ × ℕ =>
      ∫ z, η.val z * d ij z * inner ℝ (J ij z) (testSpatialGradient η.val z) ∂μ)
      (atTop ×ˢ atTop) (𝓝 0) := by
    let W := η.val • testSpatialGradient η.val
    have hW : MemLp W ∞ μ :=
      hη.smul (memLp_testSpatialGradient η.property.1 η.property.2.1 ∞ μ)
    let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
    let : ENNReal.HolderTriple p.q ∞ p.q := (ENNReal.holderTriple_iff p.q ∞ p.q).2 (by simp)
    have hsmall : Tendsto (fun ij => lpNorm (d ij • W) p.q μ) (atTop ×ˢ atTop) (𝓝 0) :=
      squeeze_zero (fun _ => lpNorm_nonneg) (fun ij => lpNorm_smul_le (hdp ij) hW)
        (by simpa only [zero_mul] using hdp0.mul_const (lpNorm W ∞ μ))
    have hpair := tendsto_integral_bilinear_of_bounded_of_lpNorm_zero (innerSL ℝ)
      (fun ij => (hJ ij).mono_measure hμ) (fun ij => (hdp ij).smul hW)
      (Eventually.of_forall hJbound) hsmall
    apply hpair.congr'
    filter_upwards [] with ij
    apply integral_congr_ae
    filter_upwards [] with z
    change inner ℝ (J ij z) (d ij z • (η.val z • testSpatialGradient η.val z)) =
      η.val z * d ij z * inner ℝ (J ij z) (testSpatialGradient η.val z)
    rw [real_inner_smul_right, real_inner_smul_right]
    ring
  have hright : Tendsto cutoffTerms (atTop ×ˢ atTop) (𝓝 0) := by
    simpa only [cutoffTerms, mul_zero, sub_zero] using htime.sub (hcross.const_mul (2 : ℝ))
  have hdefect : Tendsto defect (atTop ×ˢ atTop) (𝓝 0) := hright.congr' hident.symm
  simp only [hshift]
  change (∀ᶠ ij : ℕ × ℕ in (atTop ×ˢ atTop), defect ij = cutoffTerms ij) ∧
    Tendsto cutoffTerms (atTop ×ˢ atTop) (𝓝 0) ∧ Tendsto defect (atTop ×ˢ atTop) (𝓝 0)
  exact ⟨hident, hright, hdefect⟩

/-- Vanishing compact defects force the gradients for the rough shifted flux
to be locally Cauchy in measure. -/
theorem shifted_local_gradients_cauchy_in_measure {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (Q U : Set (Space n × ℝ)) (hU : IsOpen U) (hUQ : U ⊆ Q)
    (a : Space n × ℝ → HilbertVec n) (ha : MemLp a p.q (volume.restrict Q))
    (G : ℕ → Space n × ℝ → HilbertVec n) (C : ℝ)
    (hG : ∀ i, MemLp (G i) p.q (volume.restrict Q) ∧ lpNorm (G i) p.q (volume.restrict Q) ≤ C)
    (hdefect : ∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ U →
      Tendsto (fun ij : ℕ × ℕ => ∫⁻ z in K, ENNReal.ofReal
        (inner ℝ (shiftedField A a z (G ij.1 z) - shiftedField A a z (G ij.2 z))
          (G ij.1 z - G ij.2 z))) (atTop ×ˢ atTop) (𝓝 0)) :
    ∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ U →
      TendstoInMeasure (volume.restrict K) (fun ij : ℕ × ℕ => G ij.1 - G ij.2)
        (atTop ×ˢ atTop) 0 := by
  refine strict_mono_defect_cauchy_in_measure hn p U hU (shiftedField A a) ?_ ?_ G ?_ hdefect
  · intro ξ
    have haU := (ha.mono_measure (Measure.restrict_mono_set _ hUQ)).aestronglyMeasurable
    have hξ : AEStronglyMeasurable (a + fun _ => ξ) (volume.restrict U) :=
      haU.add aestronglyMeasurable_const
    exact ((aestronglyMeasurable_flux p (ν := ν) (Λ := Λ) A Measure.restrict_le_self hξ).sub
      (aestronglyMeasurable_flux p (ν := ν) (Λ := Λ) A Measure.restrict_le_self haU)).aemeasurable
  · filter_upwards
      [ae_mono (Measure.restrict_le_self (s := U))
        (IsPStructure.continuous (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)),
       ae_mono (Measure.restrict_le_self (s := U))
        (IsPStructure.strictMono (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))] with z hcont hmono
    refine ⟨(hcont.comp (continuous_const.add continuous_id)).sub continuous_const, ?_⟩
    intro ξ η hne
    simpa only [shiftedField, sub_sub_sub_cancel_right, add_sub_add_left_eq_sub] using
      hmono (a z + ξ) (a z + η) (fun h => hne (add_left_cancel h))
  · intro K _ hKU
    have hμ : volume.restrict K ≤ volume.restrict Q :=
      Measure.restrict_mono_set _ (hKU.trans hUQ)
    refine ⟨C, fun i => ⟨(hG i).1.mono_measure hμ, ?_⟩⟩
    refine le_trans ?_ (hG i).2
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact ENNReal.toReal_mono (hG i).1.eLpNorm_ne_top (eLpNorm_mono_measure _ hμ)

/-- The compact-local convergence uses one almost-everywhere subsequence
on the entire open set (`lem:r-local`). -/
theorem exists_ae_subsequence_of_compact_tendstoInMeasure {n : ℕ}
    {U : Set (Space n × ℝ)} (hU : IsOpen U) (G : ℕ → Space n × ℝ → HilbertVec n) (J : Space n × ℝ → HilbertVec n)
    (hsm : ∀ i, AEStronglyMeasurable (G i) (volume.restrict U))
    (hlim : ∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ U →
      TendstoInMeasure (volume.restrict K) G atTop J) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ z ∂volume.restrict U, Tendsto (fun j => G (σ j) z) atTop (𝓝 (J z)) := by
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let E := CompactExhaustion.choice U
  let K (j : ℕ) : Set (Space n × ℝ) := Subtype.val '' E j
  have hK (j : ℕ) : IsCompact (K j) := (E.isCompact j).image continuous_subtype_val
  have hKU (j : ℕ) : K j ⊆ U := by
    rintro _ ⟨z, _, rfl⟩
    exact z.property
  have hcover : (⋃ j, K j) = U := by
    refine subset_antisymm (iUnion_subset hKU) ?_
    intro z hz
    obtain ⟨j, hj⟩ := E.exists_mem (⟨z, hz⟩ : U)
    exact mem_iUnion.mpr ⟨j, ⟨⟨z, hz⟩, hj, rfl⟩⟩
  let μ : Measure (Space n × ℝ) := volume.restrict U
  obtain ⟨η, hη, hμη, hημ⟩ := exists_isFiniteMeasure_absolutelyContinuous μ
  let : IsFiniteMeasure η := hη
  have hsmη (j : ℕ) := (hsm j).mono_ac hημ
  have hηK (j : ℕ) : η.restrict (K j) ≪ volume.restrict (K j) := by
    intro S hS
    rw [Measure.restrict_apply' (hK j).measurableSet] at hS ⊢
    exact hημ ((Measure.absolutelyContinuous_restrict (s := U)) hS)
  have hlimη (j : ℕ) : TendstoInMeasure (η.restrict (K j)) G atTop J := by
    apply (exists_seq_tendstoInMeasure_atTop_iff fun i =>
      (hsmη i).mono_measure Measure.restrict_le_self).mpr
    intro σ hσ
    obtain ⟨τ, hτ, hστ⟩ := ((hlim (K j) (hK j) (hKU j)).comp hσ.tendsto_atTop).exists_seq_tendsto_ae
    exact ⟨τ, hτ, hστ.filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr (hηK j))⟩
  have htail : Tendsto (fun j => η (K j)ᶜ) atTop (𝓝 0) := by
    have him : (⋂ j, (K j)ᶜ) = Uᶜ := by rw [← compl_iUnion, hcover]
    have hzero : η Uᶜ = 0 := hημ (by simp [μ, Measure.restrict_apply' hU.measurableSet])
    have ht := tendsto_measure_iInter_atTop (μ := η) (s := fun j => (K j)ᶜ)
      (fun j => (hK j).measurableSet.compl.nullMeasurableSet)
      (fun i j hij => compl_subset_compl.mpr (image_mono (E.subset hij)))
      ⟨0, measure_ne_top _ _⟩
    simpa only [Function.comp_def, him, hzero] using ht
  have hfull : TendstoInMeasure η G atTop J := by
    intro δ hδ
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    by_cases hεtop : ε = ∞
    · exact Eventually.of_forall (fun _ => hεtop ▸ le_top)
    let r := ε.toReal / 2
    have hr : 0 < r := div_pos (ENNReal.toReal_pos hε.ne' hεtop) (by norm_num)
    obtain ⟨j, hj⟩ := (ENNReal.tendsto_nhds_zero.mp htail _ (ENNReal.ofReal_pos.mpr hr)).exists
    filter_upwards [ENNReal.tendsto_nhds_zero.mp (hlimη j δ hδ) _ (ENNReal.ofReal_pos.mpr hr)]
      with i hi
    let B := {z | δ ≤ edist (G i z) (J z)}
    have hb : (η.restrict (K j)) B ≤ ENNReal.ofReal r := hi
    rw [Measure.restrict_apply' (hK j).measurableSet] at hb
    calc
      η B ≤ η ((B ∩ K j) ∪ (K j)ᶜ) := measure_mono (by
        intro z hz
        by_cases h : z ∈ K j
        · exact Or.inl ⟨hz, h⟩
        · exact Or.inr h)
      _ ≤ η (B ∩ K j) + η (K j)ᶜ := measure_union_le _ _
      _ ≤ ENNReal.ofReal r + ENNReal.ofReal r := add_le_add hb hj
      _ = ε := by
        rw [← ENNReal.ofReal_add hr.le hr.le, show r + r = ε.toReal by dsimp [r]; ring,
          ENNReal.ofReal_toReal hεtop]
  obtain ⟨σ, hσ, hσlim⟩ := hfull.exists_seq_tendsto_ae
  exact ⟨σ, hσ, hσlim.filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr hμη)⟩

/-- Flux pairing against every local primal Lᵖ test passes under convergence
in measure and a uniform conjugate bound (`lem:r-local`). -/
theorem tendsto_integral_inner_of_bounded_flux {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ] (p : Exponent)
    (Fᵢ : ℕ → Ω → HilbertVec n) (F : Ω → HilbertVec n)
    (hFᵢ : ∀ i, MemLp (Fᵢ i) p.dual.q μ) (hF : MemLp F p.dual.q μ)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ i, eLpNorm (Fᵢ i) p.dual.q μ ≤ ENNReal.ofReal C)
    (hlim : TendstoInMeasure μ Fᵢ atTop F) (V : Ω → HilbertVec n) (hV : MemLp V p.q μ) :
    Tendsto (fun i => ∫ z, inner ℝ (Fᵢ i z) (V z) ∂μ) atTop
      (𝓝 (∫ z, inner ℝ (F z) (V z) ∂μ)) := by
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hpair (i : ℕ) := Analysis.Internal.integrable_dual_inner p (hFᵢ i) hV
  have hpairF := Analysis.Internal.integrable_dual_inner p hF hV
  have hui : UnifIntegrable (fun i z => inner ℝ (Fᵢ i z) (V z)) 1 μ := by
    apply unifIntegrable_iff'.2
    intro ε hε
    by_cases he : ε = ⊤
    · exact ⟨1, zero_lt_one, fun _ _ _ _ => he ▸ le_top⟩
    have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' he
    have hC₁ : 0 < C + 1 := add_pos_of_nonneg_of_pos hC one_pos
    obtain ⟨δ, hδ, hsmall⟩ := hV.eLpNorm_indicator_le p.q_one_lt.le ENNReal.ofReal_ne_top
      (ENNReal.ofReal_pos.mpr (div_pos hεr hC₁))
    refine ⟨δ, hδ, fun i S hS hμS => ?_⟩
    have hVi := hV.indicator hS.nullMeasurableSet
    have heq : S.indicator (fun z => inner ℝ (Fᵢ i z) (V z)) =
        fun z => inner ℝ (Fᵢ i z) (S.indicator V z) := by
      funext z
      by_cases hz : z ∈ S <;> simp [hz]
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet, heq]
    have hh := eLpNorm_le_eLpNorm_mul_eLpNorm (p := p.dual.q) (q := p.q)
      (r := 1) (inner ℝ) 1 continuous_inner (hFᵢ i).aestronglyMeasurable hVi.aestronglyMeasurable
      (Eventually.of_forall fun z => by
        simpa only [one_mul] using nnnorm_inner_le_nnnorm (Fᵢ i z) (S.indicator V z))
    calc
      _ ≤ eLpNorm (Fᵢ i) p.dual.q μ * eLpNorm (S.indicator V) p.q μ := by
        simpa only [ENNReal.coe_one, one_mul] using hh
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal (ε.toReal / (C + 1)) :=
        mul_le_mul (hb i) (hsmall S hS.nullMeasurableSet hμS) bot_le bot_le
      _ = ENNReal.ofReal (C * (ε.toReal / (C + 1))) := (ENNReal.ofReal_mul hC).symm
      _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal (by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hC₁).mpr
        rw [mul_add, mul_one, mul_comm C]
        exact le_add_of_nonneg_right hεr.le)
      _ = ε := ENNReal.ofReal_toReal he
  have hmeasure : TendstoInMeasure μ (fun i z => inner ℝ (Fᵢ i z) (V z)) atTop
      (fun z => inner ℝ (F z) (V z)) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun i => (hpair i).1)).mpr
    intro σ hσ
    obtain ⟨τ, hτ, hστ⟩ := (hlim.comp hσ.tendsto_atTop).exists_seq_tendsto_ae
    exact ⟨τ, hτ, hστ.mono fun _ hz => hz.inner tendsto_const_nhds⟩
  exact tendsto_integral_of_L1' _ (Eventually.of_forall hpair)
    (tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top (fun i => (hpair i).1)
      (memLp_one_iff_integrable.mpr hpairF) hui hmeasure)

private theorem weak_integrand_sum_test {n : ℕ} {ι : Type*} [Fintype ι]
    {A : StructureOperator n} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (ψ : ι → Space n × ℝ → ℝ) (hψ : ∀ i, ContDiff ℝ (↑(⊤ : ℕ∞)) (ψ i)) :
    weakIntegrand A u G (∑ i, ψ i) = ∑ i, weakIntegrand A u G (ψ i) := by
  classical
  have h (s : Finset ι) :
      weakIntegrand A u G (∑ i ∈ s, ψ i) = ∑ i ∈ s, weakIntegrand A u G (ψ i) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      funext z
      exact PParabolic.Coefficient.weakIntegrand_eq_zero_of_notMem_tsupport (by simp)
    | insert i s hi ih =>
      have hs : ContDiff ℝ (↑(⊤ : ℕ∞)) (∑ j ∈ s, ψ j) := by
        have heq : (∑ j ∈ s, ψ j) = fun z => ∑ j ∈ s, ψ j z := by
          funext z
          exact Finset.sum_apply z s ψ
        rw [heq]
        exact ContDiff.sum (s := s) fun j _ => hψ j
      rw [Finset.sum_insert hi, Finset.sum_insert hi, weakIntegrand_add_test (hψ i) hs, ih]
  exact h Finset.univ

/-- The identities on interior cylinders give the full equation by a finite
smooth partition of each test. -/
private theorem weak_solution_with_of_interior_cylinder_identities {n : ℕ} {p : Exponent}
    {A : StructureOperator n} {U : Set (Space n × ℝ)} {u q : Space n × ℝ → ℝ}
    {J : Space n × ℝ → HilbertVec n} (hd : WeakData p A U u J q)
    (heq : ∀ (D : Set (Space n)) (b c : ℝ), IsOpen D → b < c →
      IsCompact (closure (spaceTimeCylinder D b c)) →
      closure (spaceTimeCylinder D b c) ⊆ U →
      ∀ φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D b c),
        (∫ z in spaceTimeCylinder D b c, weakIntegrand A u J φ z) =
          ∫ z in spaceTimeCylinder D b c, q z * φ.val z) :
    PParabolic.Coefficient.IsWeakSolutionWith p A U u J q := by
  classical
  refine ⟨hd, ?_⟩
  intro φ
  choose D b c hD hc hbc hQ hmem using
    Equation.Internal.LocalEnergy.Weak.exists_point_interior_cylinder hd.isOpen
  let V (z : U) := spaceTimeCylinder (D z) (b z) (c z)
  have hclosure (z : U) : closure (V z) = closure (D z) ×ˢ Icc (b z) (c z) := by
    change closure (D z ×ˢ Ioo (b z) (c z)) = _
    rw [closure_prod_eq, closure_Ioo (hbc z).ne]
  have hopen (z : U) : IsOpen (V z) := (hD z).prod isOpen_Ioo
  have hcompact (z : U) : IsCompact (closure (V z)) := by
    rw [hclosure]
    exact (hc z).prod isCompact_Icc
  have hclosureU (z : U) : closure (V z) ⊆ U := by
    rw [hclosure]
    exact hQ z
  have hsub (z : U) : V z ⊆ U := subset_closure.trans (hclosureU z)
  have hcover : tsupport φ.val ⊆ ⋃ z : U, V z := fun z hz =>
    mem_iUnion.mpr ⟨⟨z, φ.property.2.2 hz⟩, hmem ⟨z, φ.property.2.2 hz⟩⟩
  obtain ⟨s, hs⟩ := φ.property.2.1.elim_finite_subcover V hopen hcover
  let I := {z : U // z ∈ s}
  have hsI : tsupport φ.val ⊆ ⋃ i : I, V i.val := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hs hz)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hzi⟩
  obtain ⟨χ, hχ, hcχ, hsχ, _, hχ1⟩ :=
    Equation.Internal.LocalEnergy.Weak.exists_joint_finite_smooth_partition φ.property.2.1
      (fun i : I => V i.val) (fun i => hopen i.val)
      (fun i => (hcompact i.val).isBounded.subset subset_closure) hsI
  let ψ : I → Space n × ℝ → ℝ := fun i z => χ i z * φ.val z
  have hψ (i : I) : ContDiff ℝ (↑(⊤ : ℕ∞)) (ψ i) := (hχ i).mul φ.property.1
  have hsum : (∑ i, ψ i) = φ.val := by
    funext z
    simp only [Finset.sum_apply, ψ, ← Finset.sum_mul]
    by_cases hz : z ∈ tsupport φ.val
    · rw [hχ1 z hz, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  let Φ (i : I) : Analysis.smoothTestSubmodule (V i.val) :=
    ⟨ψ i, hψ i, (hcχ i).mul_right, tsupport_mul_subset_left.trans (hsχ i)⟩
  have htest (i : I) : (∫ z in U, weakIntegrand A u J (ψ i) z) = ∫ z in U, q z * ψ i z := by
    have hh := heq (D i.val) (b i.val) (c i.val) (hD i.val) (hbc i.val) (hcompact i.val)
      (hclosureU i.val) (Φ i)
    rw [integral_weakIntegrand_of_subset (hsub i.val) (Φ i),
      integral_source_of_subset (hsub i.val) (Φ i)] at hh
    exact hh
  have hint (i : I) : Integrable (weakIntegrand A u J (ψ i)) (volume.restrict U) :=
    hd.integrableTests (smoothTestOfSubset (hsub i.val) (Φ i))
  have hsrc (i : I) : Integrable (fun z => q z * ψ i z) (volume.restrict U) :=
    integrable_source_mul_test hd.source_memLp (smoothTestOfSubset (hsub i.val) (Φ i))
  change (∫ z in U, weakIntegrand A u J φ.val z) = ∫ z in U, q z * φ.val z
  rw [← hsum, weak_integrand_sum_test ψ hψ]
  simp only [Finset.sum_apply, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hint i), integral_finsetSum _ (fun i _ => hsrc i)]
  exact Finset.sum_congr rfl fun i _ => htest i

set_option linter.unusedVariables false in
/-- Identify the gradient, the shifted flux, and the equation from compact-local
Cauchy convergence in measure and a uniform gradient energy bound. -/
theorem shifted_local_weak_flux_limit {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (Q U : Set (Space n × ℝ)) (hQ : IsOpen Q) (hU : IsOpen U) (hUQ : U ⊆ Q)
    (a : Space n × ℝ → HilbertVec n) (ha : MemLp a p.q (volume.restrict Q))
    (q : Space n × ℝ → ℝ) (hq : MemLp q ∞ (volume.restrict Q))
    (v : ℕ → Space n × ℝ → ℝ) (G : ℕ → Space n × ℝ → HilbertVec n)
    (u : Space n × ℝ → ℝ) (hv : ∀ k, HasEnergyOnOpen p Q (v k) (G k))
    (hp : MemLp u p.q (volume.restrict Q) ∧ (∀ i, MemLp (v i) p.q (volume.restrict Q)) ∧
      Tendsto (fun i => eLpNorm (v i - u) p.q (volume.restrict Q)) atTop (𝓝 0))
    (h₂ : MemLp u 2 (volume.restrict Q) ∧ (∀ i, MemLp (v i) 2 (volume.restrict Q)) ∧
      Tendsto (fun i => eLpNorm (v i - u) 2 (volume.restrict Q)) atTop (𝓝 0))
    (C : ℝ)
    (hG : ∀ i, MemLp (G i) p.q (volume.restrict Q) ∧ lpNorm (G i) p.q (volume.restrict Q) ≤ C)
    (heq : ∀ (D : Set (Space n)) (b c : ℝ), IsOpen D → b < c →
      IsCompact (closure (spaceTimeCylinder D b c)) → closure (spaceTimeCylinder D b c) ⊆ U →
      ∃ N : ℕ, ∀ k ≥ N, PParabolic.Coefficient.IsWeakSolutionWith p (shiftedField A a)
        (spaceTimeCylinder D b c) (v k) (G k) q)
    (hCauchy : ∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ U →
      TendstoInMeasure (volume.restrict K) (fun ij : ℕ × ℕ => G ij.1 - G ij.2)
        (atTop ×ˢ atTop) 0) :
    ∃ J : Space n × ℝ → HilbertVec n,
      PParabolic.Coefficient.IsWeakSolutionWith p (shiftedField A a) U u J q ∧
      (∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ U →
        TendstoInMeasure (volume.restrict K) G atTop J) ∧
      (∃ σ : ℕ → ℕ, StrictMono σ ∧
        (∀ᵐ z ∂(volume.restrict U), Tendsto (fun j => (G ∘ σ) j z) atTop (𝓝 (J z)))) ∧
      (∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ U →
        MemLp (fun z => shiftedField A a z (J z)) p.dual.q (volume.restrict K) ∧
        ∀ Ψ : Space n × ℝ → HilbertVec n, MemLp Ψ p.q (volume.restrict K) →
          Tendsto (fun k => ∫ z in K, inner ℝ (shiftedField A a z (G k z)) (Ψ z)) atTop
            (𝓝 (∫ z in K, inner ℝ (shiftedField A a z (J z)) (Ψ z)))) := by
  have hμU : volume.restrict U ≤ volume.restrict Q := Measure.restrict_mono hUQ le_rfl
  have hC : 0 ≤ C := lpNorm_nonneg.trans (hG 0).2
  have hGb (i : ℕ) : eLpNorm (G i) p.q (volume.restrict Q) ≤ ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_toReal (hG i).1.eLpNorm_ne_top, toReal_eLpNorm]
    exact ENNReal.ofReal_le_ofReal (hG i).2
  obtain ⟨J, hJm, hlocal⟩ :=
    Regularity.Internal.LocalEnergy.Weak.exists_global_limit_of_compact_cauchy p U hU G
      (fun K _ hKU => ⟨C, hC, fun i => ⟨(hG i).1.mono_measure (Measure.restrict_mono
        (hKU.trans hUQ) le_rfl), (eLpNorm_mono_measure _ (Measure.restrict_mono
          (hKU.trans hUQ) le_rfl)).trans (hGb i)⟩⟩)
      (fun K hK hKU ε hε => by
        simpa only [Filter.prod_atTop_atTop_eq, Pi.sub_apply, sub_zero, Pi.zero_apply] using
          (tendstoInMeasure_iff_norm.mp (hCauchy K hK hKU)) ε hε)
  have hstrong {r : ℝ≥0∞}
      (hl : Tendsto (fun i => eLpNorm (v i - u) r (volume.restrict Q)) atTop (𝓝 0))
      {μ : Measure (Space n × ℝ)} (hμ : μ ≤ volume.restrict Q) :
      Tendsto (fun i => eLpNorm (fun z => v i z - u z) r μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun _ => zero_le) (fun _ => eLpNorm_mono_measure _ hμ)
  have henergy : HasEnergyOnOpen p U u J := by
    refine ⟨(hp.1.mono_measure hμU).aestronglyMeasurable, hJm, ?_⟩
    intro D hD hDc b c hbc hDU
    let K := closure D ×ˢ Icc b c
    let μ := Equation.LocalEnergy.Weak.cylinderMeasure D b c
    have hμ : μ ≤ volume.restrict K := by
      rw [show μ = volume.restrict (spaceTimeCylinder D b c) from Measure.prod_restrict _ _]
      exact Measure.restrict_mono (Set.prod_mono subset_closure Ioo_subset_Icc_self) le_rfl
    have hμQ := hμ.trans (Measure.restrict_mono (hDU.trans hUQ) le_rfl)
    obtain ⟨hJ, hGlim, _⟩ := hlocal K (hDc.prod isCompact_Icc) hDU
    have hJlim : Tendsto (fun i => eLpNorm (fun z => G i z - J z) 1 μ) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hGlim
        (fun _ => zero_le) (fun _ => eLpNorm_mono_measure _ hμ)
    exact Equation.LocalEnergy.Weak.HasEnergyOn.Internal.of_valueLp_gradientL1_limit
      p D (hDc.isBounded.subset subset_closure) b c v G u J
      (fun i => (hv i).2.2 D hD hDc b c hbc (hDU.trans hUQ))
      (hp.1.mono_measure hμQ) (hJ.mono_measure hμ) (hstrong hp.2.2 hμQ) hJlim
  let F (H : Space n × ℝ → HilbertVec n) := fun z => shiftedField A a z (H z)
  have hFmem {μ : Measure (Space n × ℝ)} (hμ : μ ≤ volume.restrict Q)
      {H : Space n × ℝ → HilbertVec n} (hH : MemLp H p.q μ) : MemLp (F H) p.dual.q μ := by
    have hμv := hμ.trans Measure.restrict_le_self
    exact (memLp_flux p (ν := ν) (Λ := Λ) A hμv ((ha.mono_measure hμ).add hH)).sub
      (memLp_flux p (ν := ν) (Λ := Λ) A hμv (ha.mono_measure hμ))
  let M := Λ * (lpNorm a p.q (volume.restrict Q) + C) ^ (p.val - 1) +
    Λ * lpNorm a p.q (volume.restrict Q) ^ (p.val - 1)
  have hΛ := (IsPStructure.Λ_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)).le
  have hM : 0 ≤ M :=
    add_nonneg (mul_nonneg hΛ (Real.rpow_nonneg (add_nonneg lpNorm_nonneg hC) _))
      (mul_nonneg hΛ (Real.rpow_nonneg lpNorm_nonneg _))
  have hFbound (i : ℕ) : eLpNorm (F (G i)) p.dual.q (volume.restrict Q) ≤ ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal (hFmem le_rfl (hG i).1).eLpNorm_ne_top,
      toReal_eLpNorm]
    apply ENNReal.ofReal_le_ofReal
    have htotal := ha.add (hG i).1
    have hFtotal := memLp_flux p (ν := ν) (Λ := Λ) A Measure.restrict_le_self htotal
    refine (lpNorm_sub_le hFtotal p.dual.q_one_lt.le).trans (add_le_add ?_
      (lpNorm_flux_le p (ν := ν) (Λ := Λ) A Measure.restrict_le_self ha))
    apply (lpNorm_flux_le p (ν := ν) (Λ := Λ) A Measure.restrict_le_self htotal).trans
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow lpNorm_nonneg
      ((lpNorm_add_le ha p.q_one_lt.le).trans (add_le_add_right (hG i).2 _))
      (sub_nonneg.mpr p.one_lt.le)) hΛ
  have hflux (K : Set (Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :
      MemLp (F J) p.dual.q (volume.restrict K) ∧
        ∀ Ψ : Space n × ℝ → HilbertVec n, MemLp Ψ p.q (volume.restrict K) →
          Tendsto (fun i => ∫ z in K, inner ℝ (F (G i) z) (Ψ z)) atTop
            (𝓝 (∫ z in K, inner ℝ (F J z) (Ψ z))) := by
    let μ := volume.restrict K
    let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    have hμ : μ ≤ volume.restrict Q := Measure.restrict_mono (hKU.trans hUQ) le_rfl
    obtain ⟨hJ, _, hlim⟩ := hlocal K hK hKU
    have hFᵢ (i : ℕ) := hFmem hμ ((hG i).1.mono_measure hμ)
    have hFJ := hFmem hμ hJ
    have hFm : TendstoInMeasure μ (fun i => F (G i)) atTop (F J) := by
      apply (exists_seq_tendstoInMeasure_atTop_iff fun i => (hFᵢ i).aestronglyMeasurable).mpr
      intro σ hσ
      obtain ⟨τ, hτ, hae⟩ := (hlim.comp hσ.tendsto_atTop).exists_seq_tendsto_ae
      refine ⟨τ, hτ, ?_⟩
      filter_upwards [hae, ae_mono Measure.restrict_le_self
        (IsPStructure.continuous (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))] with z hz hc
      have hcont : Continuous (shiftedField A a z) :=
        (hc.comp (continuous_const.add continuous_id)).sub continuous_const
      exact (hcont.tendsto (J z)).comp hz
    exact ⟨hFJ, fun Ψ hΨ => tendsto_integral_inner_of_bounded_flux μ p
      (fun i => F (G i)) (F J) hFᵢ hFJ M hM
      (fun i => (eLpNorm_mono_measure _ hμ).trans (hFbound i)) hFm Ψ hΨ⟩
  have hmeasure (K : Set (Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :=
    (hlocal K hK hKU).2.2
  refine ⟨J, ?_, hmeasure, exists_ae_subsequence_of_compact_tendstoInMeasure hU G J
    (fun i => ((hG i).1.mono_measure hμU).aestronglyMeasurable) hmeasure, hflux⟩
  have hd : WeakData p (shiftedField A a) U u J q := by
    refine ⟨hU, henergy.localBochnerSobolev, henergy.coherent, ?_, hq.mono_measure hμU⟩
    intro φ
    let K := tsupport φ.val
    have hKU := φ.property.2.2
    have hμ : volume.restrict K ≤ volume.restrict Q := Measure.restrict_mono (hKU.trans hUQ) le_rfl
    have hdt := memLp_testTimeDerivative φ.property.1 φ.property.2.1 p.dual.q (volume.restrict K)
    have hdx := memLp_testSpatialGradient φ.property.1 φ.property.2.1 p.q (volume.restrict K)
    let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
    have hint : IntegrableOn (weakIntegrand (shiftedField A a) u J φ) K volume :=
      (((hp.1.mono_measure hμ).neg.integrable_mul hdt).add
        (Analysis.Internal.integrable_dual_inner p (hflux K φ.property.2.1 hKU).1 hdx))
    have hs : Function.support (weakIntegrand (shiftedField A a) u J φ) ⊆ K :=
      fun z hz => by
        by_contra hn
        exact hz (weakIntegrand_eq_zero_of_notMem_tsupport hn)
    exact ((integrableOn_iff_integrable_of_support_subset hs).mp hint).mono_measure
      Measure.restrict_le_self
  apply weak_solution_with_of_interior_cylinder_identities hd
  intro D b c hD hbc hK hKU φ
  obtain ⟨N, hN⟩ := heq D b c hD hbc hK hKU
  let V := spaceTimeCylinder D b c
  let K := tsupport φ.val
  have hKsub : K ⊆ U := φ.property.2.2.trans (subset_closure.trans hKU)
  let μ := volume.restrict K
  have hμ : μ ≤ volume.restrict Q := Measure.restrict_mono (hKsub.trans hUQ) le_rfl
  have hdt := memLp_testTimeDerivative φ.property.1 φ.property.2.1 2 μ
  have hdx := memLp_testSpatialGradient φ.property.1 φ.property.2.1 p.q μ
  let : ENNReal.HolderConjugate (2 : ℝ≥0∞) 2 := by
    simpa only [ENNReal.ofReal_ofNat] using Real.HolderConjugate.two_two.ennrealOfReal
  have htime := Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_integral_mul_fixed
    hdt.neg (h₂.1.mono_measure hμ) (fun i => (h₂.2.1 i).mono_measure hμ) (hstrong h₂.2.2 hμ)
  have hspace := (hflux K φ.property.2.1 hKsub).2 _ hdx
  have hsum (w : Space n × ℝ → ℝ) (H : Space n × ℝ → HilbertVec n)
      (hw : MemLp w 2 μ) (hH : MemLp (F H) p.dual.q μ) :
      (∫ z, -testTimeDerivative φ.val z * w z ∂μ) +
        (∫ z, inner ℝ (F H z) (testSpatialGradient φ.val z) ∂μ) =
          ∫ z in V, weakIntegrand (shiftedField A a) w H φ z := by
    have hT : Integrable (fun z => -testTimeDerivative φ.val z * w z) μ :=
      hdt.neg.integrable_mul hw
    rw [← integral_add hT (Analysis.Internal.integrable_dual_inner p hH hdx)]
    have hz (z : Space n × ℝ) (hz : z ∉ K) :
        weakIntegrand (shiftedField A a) w H φ z = 0 := weakIntegrand_eq_zero_of_notMem_tsupport hz
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hzV =>
      hz z (fun hzK => hzV (φ.property.2.2 hzK))),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    apply integral_congr_ae
    filter_upwards with z
    simp only [weakIntegrand, F, neg_mul, mul_comm (testTimeDerivative φ.val z)]
  have htend : Tendsto (fun i => ∫ z in V, weakIntegrand (shiftedField A a) (v i) (G i) φ z)
      atTop (𝓝 (∫ z in V, weakIntegrand (shiftedField A a) u J φ z)) := by
    rw [← hsum u J (h₂.1.mono_measure hμ) (hflux K φ.property.2.1 hKsub).1]
    exact (htime.add hspace).congr fun i =>
      hsum (v i) (G i) ((h₂.2.1 i).mono_measure hμ) (hFmem hμ ((hG i).1.mono_measure hμ))
  exact tendsto_nhds_unique_of_eventuallyEq htend tendsto_const_nhds
    (eventually_atTop.mpr ⟨N, fun i hi => (hN i hi).2 φ⟩)

/-- The structural local difference test yields compact convergence in measure and
weak convergence of the shifted flux to the flux of the limit solution. -/
theorem shifted_local_gradient_compactness {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (Q U : Set (Space n × ℝ)) (hQ : IsOpen Q) (hU : IsOpen U) (hUQ : U ⊆ Q)
    (a : Space n × ℝ → HilbertVec n) (ha : MemLp a p.q (volume.restrict Q))
    (q : Space n × ℝ → ℝ) (hq : MemLp q ∞ (volume.restrict Q))
    (v : ℕ → Space n × ℝ → ℝ) (G : ℕ → Space n × ℝ → HilbertVec n)
    (u : Space n × ℝ → ℝ) (hv : ∀ k, HasEnergyOnOpen p Q (v k) (G k))
    (hp : MemLp u p.q (volume.restrict Q) ∧ (∀ i, MemLp (v i) p.q (volume.restrict Q)) ∧
      Tendsto (fun i => eLpNorm (v i - u) p.q (volume.restrict Q)) atTop (𝓝 0))
    (h₂ : MemLp u 2 (volume.restrict Q) ∧ (∀ i, MemLp (v i) 2 (volume.restrict Q)) ∧
      Tendsto (fun i => eLpNorm (v i - u) 2 (volume.restrict Q)) atTop (𝓝 0))
    (C : ℝ) (hG : ∀ i, MemLp (G i) p.q (volume.restrict Q) ∧ lpNorm (G i) p.q (volume.restrict Q) ≤ C)
    (heq : ∀ (D : Set (Space n)) (b c : ℝ), IsOpen D → b < c →
      IsCompact (closure (spaceTimeCylinder D b c)) → closure (spaceTimeCylinder D b c) ⊆ U →
      ∃ N : ℕ, ∀ k ≥ N, PParabolic.Coefficient.IsWeakSolutionWith p (shiftedField A a)
        (spaceTimeCylinder D b c) (v k) (G k) q) :
    ∃ J : Space n × ℝ → HilbertVec n,
      PParabolic.Coefficient.IsWeakSolutionWith p (shiftedField A a) U u J q ∧
      (∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ U →
        TendstoInMeasure (volume.restrict K) G atTop J) ∧
      (∃ σ : ℕ → ℕ, StrictMono σ ∧
        (∀ᵐ z ∂(volume.restrict U), Tendsto (fun j => (G ∘ σ) j z) atTop (𝓝 (J z)))) ∧
      (∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ U →
        MemLp (fun z => shiftedField A a z (J z)) p.dual.q (volume.restrict K) ∧
        ∀ Ψ : Space n × ℝ → HilbertVec n, MemLp Ψ p.q (volume.restrict K) →
          Tendsto (fun k => ∫ z in K, inner ℝ (shiftedField A a z (G k z)) (Ψ z)) atTop
            (𝓝 (∫ z in K, inner ℝ (shiftedField A a z (J z)) (Ψ z)))) := by
  classical
  refine shifted_local_weak_flux_limit hn p ν Λ A Q U hQ hU hUQ a ha q hq v G u hv hp h₂ C hG heq ?_
  apply shifted_local_gradients_cauchy_in_measure hn p ν Λ A Q U hU hUQ a ha G C hG
  intro K hK hKU
  choose D b c hD hc hbc hfit hmem using
    Equation.Internal.LocalEnergy.Weak.exists_point_interior_cylinder hU
  let V (z : U) := spaceTimeCylinder (D z) (b z) (c z)
  have hopen (z : U) : IsOpen (V z) := (hD z).prod isOpen_Ioo
  have hclosure (z : U) : closure (V z) = closure (D z) ×ˢ Icc (b z) (c z) := by
    change closure (D z ×ˢ Ioo (b z) (c z)) = _
    rw [closure_prod_eq, closure_Ioo (hbc z).ne]
  have hcompact (z : U) : IsCompact (closure (V z)) := by
    rw [hclosure]
    exact (hc z).prod isCompact_Icc
  have hVU (z : U) : closure (V z) ⊆ U := by
    rw [hclosure]
    exact hfit z
  choose L hL hLint hLV using fun z : U => exists_compact_subset (hopen z) (hmem z)
  have hcover : K ⊆ ⋃ z : U, interior (L z) := fun z hz =>
    mem_iUnion.mpr ⟨⟨z, hKU hz⟩, hLint ⟨z, hKU hz⟩⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun z => interior (L z))
    (fun _ => isOpen_interior) hcover
  let I := {z : U // z ∈ s}
  have hcoverL : K ⊆ ⋃ i : I, L i.val := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hs hz)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, interior_subset hzi⟩
  let defect (ij : ℕ × ℕ) (z : Space n × ℝ) :=
    inner ℝ (shiftedField A a z (G ij.1 z) - shiftedField A a z (G ij.2 z))
      (G ij.1 z - G ij.2 z)
  have hnonneg (ij : ℕ × ℕ) : 0 ≤ᵐ[volume] defect ij := by
    filter_upwards [IsPStructure.strictMono (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)]
      with z hz
    by_cases h : G ij.1 z = G ij.2 z
    · simp only [Pi.zero_apply, defect, h, sub_self, inner_zero_right, le_refl]
    · simpa only [Pi.zero_apply, defect, shiftedField, sub_sub_sub_cancel_right,
        add_sub_add_left_eq_sub] using
        (hz (a z + G ij.1 z) (a z + G ij.2 z) (fun h' => h (add_left_cancel h'))).le
  let F (i : ℕ) := fun z => A z (a z + G i z)
  have hF (i : ℕ) : MemLp (F i) p.dual.q (volume.restrict Q) :=
    memLp_flux p (ν := ν) (Λ := Λ) A Measure.restrict_le_self (ha.add (hG i).1)
  have hint (ij : ℕ × ℕ) : Integrable (defect ij) (volume.restrict Q) := by
    simpa only [defect, shiftedField, sub_sub_sub_cancel_right, F, Pi.sub_apply] using
      Analysis.Internal.integrable_dual_inner p ((hF ij.1).sub (hF ij.2))
        ((hG ij.1).1.sub (hG ij.2).1)
  have hlocal (i : I) : Tendsto (fun ij => ∫⁻ z in L i.val, ENNReal.ofReal (defect ij z))
      (atTop ×ˢ atTop) (𝓝 0) := by
    let x := i.val
    obtain ⟨χ, hχ, hcχ, hsχ, _, hχone⟩ :=
      Analysis.Internal.exists_smooth_compact_cutoff (hL x) (hopen x) (hLV x)
    let η : Analysis.smoothTestSubmodule (V x) := ⟨χ, hχ, hcχ, hsχ⟩
    have htest := (shifted_local_difference_test hn p ν Λ A Q U hQ hU hUQ a ha q hq
      v G u hv hp h₂ C hG heq (D x) (b x) (c x) (hD x) (hbc x) (hcompact x) (hVU x) η).2.2
    let μ := volume.restrict (V x)
    have hμ : μ ≤ volume.restrict Q :=
      Measure.restrict_mono_set _ (subset_closure.trans ((hVU x).trans hUQ))
    have hχtop : MemLp χ ∞ μ := hχ.continuous.memLp_of_hasCompactSupport hcχ
    let weighted (ij : ℕ × ℕ) (z : Space n × ℝ) := χ z ^ (2 : ℕ) * defect ij z
    have hweighted (ij : ℕ × ℕ) : Integrable (weighted ij) μ := by
      simp only [weighted, pow_two]
      change Integrable ((χ * χ) * defect ij) μ
      rw [mul_assoc]
      exact (((hint ij).mono_measure hμ).mul_of_top_right hχtop).mul_of_top_right hχtop
    have hweighted_nonneg (ij : ℕ × ℕ) : 0 ≤ᵐ[μ] weighted ij := by
      filter_upwards [ae_mono (Measure.restrict_le_self (s := V x)) (hnonneg ij)] with z hz
      exact mul_nonneg (sq_nonneg _) hz
    have hlimit : Tendsto (fun ij => ∫⁻ z in V x, ENNReal.ofReal (weighted ij z))
        (atTop ×ˢ atTop) (𝓝 0) := by
      apply ((ENNReal.continuous_ofReal.tendsto' 0 0 ENNReal.ofReal_zero).comp htest).congr
      intro ij
      exact ofReal_integral_eq_lintegral_ofReal (hweighted ij) (hweighted_nonneg ij)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlimit
      (fun _ => zero_le) fun ij => ?_
    calc
      (∫⁻ z in L x, ENNReal.ofReal (defect ij z)) =
          ∫⁻ z in L x, ENNReal.ofReal (weighted ij z) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (hL x).measurableSet] with z hz
        simp only [weighted, hχone.self_of_nhdsSet z hz, one_pow, one_mul]
      _ ≤ ∫⁻ z in V x, ENNReal.ofReal (weighted ij z) := lintegral_mono_set (hLV x)
  have hsum : Tendsto (fun ij => ∑ i : I, ∫⁻ z in L i.val, ENNReal.ofReal (defect ij z))
      (atTop ×ˢ atTop) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ => hlocal i)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun ij => ?_
  calc
    (∫⁻ z in K, ENNReal.ofReal (defect ij z)) ≤
        ∫⁻ z in ⋃ i : I, L i.val, ENNReal.ofReal (defect ij z) := lintegral_mono_set hcoverL
    _ ≤ ∑ i : I, ∫⁻ z in L i.val, ENNReal.ofReal (defect ij z) := by
      simpa only [tsum_fintype] using
        (lintegral_iUnion_le (μ := volume) (fun i : I => L i.val)
          (fun z => ENNReal.ofReal (defect ij z)))

end PParabolic.Coefficient.Internal
