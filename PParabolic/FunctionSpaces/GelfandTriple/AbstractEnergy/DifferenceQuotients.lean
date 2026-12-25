/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.FundamentalTheorem
public import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.Banach
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.AbstractEnergy
end Wiener.Evolution.AbstractEnergy

/-! Literal forward quotient identity, finite-q Minkowski bound and convergence.
The auxiliary zero extension is used only as a Bochner field.
-/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Evolution.AbstractEnergy
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [NormedSpace ℝ X] [CompleteSpace X] in
private theorem restriction_memLp {q : ℝ≥0∞} {F : ℝ → X}
    (hF : MemLp F q volume) (a c : ℝ) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => F t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) := by
  have hi := hF.mono_measure (Measure.restrict_le_self (s := Ioo a c))
  rw [← map_comap_subtype_coe measurableSet_Ioo,
    (MeasurableEmbedding.subtype_coe measurableSet_Ioo).memLp_map_measure_iff] at hi
  exact hi

omit [NormedSpace ℝ X] [CompleteSpace X] in
private theorem restriction_norm (F : ℝ → X) (q : ℝ≥0∞) (a c : ℝ) :
    eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => F t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ≤ eLpNorm F q volume := by
  have he : eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => F t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) =
      eLpNorm F q (volume.restrict (Ioo a c)) := by
    rw [← map_comap_subtype_coe measurableSet_Ioo,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioo).eLpNorm_map_measure]
    rfl
  rw [he]
  exact eLpNorm_mono_measure F Measure.restrict_le_self

private theorem coe_qmp (a c : ℝ) :
    Measure.QuasiMeasurePreserving (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time a c → ℝ) (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) volume := by
  refine ⟨measurable_subtype_coe.aemeasurable, ?_⟩
  change Measure.map Subtype.val (volume.comap (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time a c → ℝ)) ≪ volume
  rw [map_comap_subtype_coe measurableSet_Ioo]
  exact Measure.absolutelyContinuous_restrict

omit [NormedSpace ℝ X] [CompleteSpace X] in
private theorem shifted_product_aesm {F : ℝ → X} (hF : AEStronglyMeasurable F volume)
    (a c h : ℝ) : AEStronglyMeasurable
      (fun z : PParabolic.FunctionSpaces.Evolution.Time a c × PParabolic.FunctionSpaces.Evolution.Time 0 h => F (z.1.val + z.2.val) - F z.1.val)
      ((PParabolic.FunctionSpaces.Evolution.timeMeasure a c).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 h)) := by
  have hs : Measure.QuasiMeasurePreserving
      (fun z : PParabolic.FunctionSpaces.Evolution.Time a c × PParabolic.FunctionSpaces.Evolution.Time 0 h => z.1.val + z.2.val)
      ((PParabolic.FunctionSpaces.Evolution.timeMeasure a c).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 h)) volume := by
    apply MeasureTheory.QuasiMeasurePreserving.prod_of_left
      ((measurable_subtype_coe.comp measurable_fst).add
        (measurable_subtype_coe.comp measurable_snd)).aemeasurable
    exact Eventually.of_forall fun s =>
      (measurePreserving_add_right volume s.val).quasiMeasurePreserving.comp (coe_qmp a c)
  exact (hF.comp_quasiMeasurePreserving hs).sub
    ((hF.comp_quasiMeasurePreserving (coe_qmp a c)).comp_fst)

omit [NormedSpace ℝ X] [CompleteSpace X] in
private theorem shifted_norm_bound (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {F : ℝ → X} (hF : MemLp F q volume) (a c s : ℝ) :
    eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => F (t.val+s)-F t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ≤
      eLpNorm F q volume + eLpNorm F q volume := by
  have hshift := hF.comp_measurePreserving (measurePreserving_add_right volume s)
  exact (restriction_norm (fun t => F (t+s)-F t) q a c).trans
    ((eLpNorm_sub_le (f := F ∘ (· + s)) (g := F) (Fact.out : 1 ≤ q)).trans_eq
      (congrArg (fun z => z + eLpNorm F q volume)
        (eLpNorm_comp_measurePreserving hF.aestronglyMeasurable (measurePreserving_add_right volume s))))

omit [NormedSpace ℝ X] [CompleteSpace X] in
private theorem finite_mixed_norm (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {F : ℝ → X} (hF : MemLp F q volume) (a c h : ℝ) :
    (∫⁻ s : PParabolic.FunctionSpaces.Evolution.Time 0 h, eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => F (t.val+s.val)-F t.val) q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 h) < ∞ := by
  have hb : (∫⁻ s : PParabolic.FunctionSpaces.Evolution.Time 0 h,
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => F (t.val+s.val)-F t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 h) ≤
      (eLpNorm F q volume + eLpNorm F q volume) * (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 h) univ := by
    calc
      _ ≤ ∫⁻ _s : PParabolic.FunctionSpaces.Evolution.Time 0 h, (eLpNorm F q volume + eLpNorm F q volume)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 h := lintegral_mono fun s => shifted_norm_bound q hF a c s.val
      _ = _ := lintegral_const _
  exact hb.trans_lt (ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨hF.eLpNorm_lt_top, hF.eLpNorm_lt_top⟩)
    (measure_lt_top _ _))


omit [NormedSpace ℝ X] [CompleteSpace X] in
private theorem shifted_integrable (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {F : ℝ → X} (hF : MemLp F q volume) (h t : ℝ) :
    Integrable (fun s : PParabolic.FunctionSpaces.Evolution.Time 0 h => F (t+s.val)-F t) (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 h) := by
  have hi := restriction_memLp
    (hF.comp_measurePreserving (measurePreserving_add_left volume t)) 0 h
  exact (hi.integrable (Fact.out : 1 ≤ q)).sub (integrable_const _)

private theorem average_bound (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞)
    {F : ℝ → X} (hF : MemLp F q volume) {a c h : ℝ} (hac : a < c) (hh : 0 < h) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => h⁻¹ • ∫ s : PParabolic.FunctionSpaces.Evolution.Time 0 h,
      (F (t.val+s.val)-F t.val) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 h) q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∧
    eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => h⁻¹ • ∫ s : PParabolic.FunctionSpaces.Evolution.Time 0 h,
      (F (t.val+s.val)-F t.val) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 h) q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ≤
      ENNReal.ofReal (h⁻¹) * ∫⁻ s : PParabolic.FunctionSpaces.Evolution.Time 0 h,
        eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => F (t.val+s.val)-F t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 h := by
  have hM := PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.bochner_minkowski hac hh q hq
    (fun z : PParabolic.FunctionSpaces.Evolution.Time a c × PParabolic.FunctionSpaces.Evolution.Time 0 h => F (z.1.val+z.2.val)-F z.1.val)
    (shifted_product_aesm hF.aestronglyMeasurable a c h) (finite_mixed_norm q hF a c h)
  exact ⟨hM.1, hM.2.2⟩

private theorem tendsto_average_translation_norm (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞)
    {F : ℝ → X} (hF : MemLp F q volume) (a c : ℝ) :
    Tendsto (fun h : ℝ => ENNReal.ofReal (h⁻¹) * ∫⁻ s : PParabolic.FunctionSpaces.Evolution.Time 0 h,
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => F (t.val+s.val)-F t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 h) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  have hcont := (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.translation_density_isometry q hq F hF).2.1
  have hevent := ENNReal.tendsto_nhds_zero.1 hcont ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hevent
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), h < δ :=
    (gt_mem_nhds hδ).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hsmall] with h hh hδh
  have hb : ∀ s : PParabolic.FunctionSpaces.Evolution.Time 0 h,
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => F (t.val+s.val)-F t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ≤ ε := by
    intro s
    apply (restriction_norm (fun t => F (t+s.val)-F t) q a c).trans
    apply hball
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos s.property.1] using
      s.property.2.trans hδh
  calc
    _ ≤ ENNReal.ofReal (h⁻¹) * ∫⁻ _s : PParabolic.FunctionSpaces.Evolution.Time 0 h, ε ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 h :=
      mul_le_mul le_rfl (lintegral_mono hb) bot_le bot_le
    _ = ENNReal.ofReal (h⁻¹) * (ε * ENNReal.ofReal h) := by
      rw [lintegral_const, PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_univ, Real.volume_Ioo, sub_zero]
    _ = (ENNReal.ofReal (h⁻¹) * ENNReal.ofReal h) * ε := by ac_rfl
    _ = ε := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (show 0 ≤ h from le_of_lt hh)),
        inv_mul_cancel₀ (ne_of_gt hh), ENNReal.ofReal_one, one_mul]

omit [NormedSpace ℝ X] [CompleteSpace X] in
private theorem zero_coe {b T : ℝ} (g : PParabolic.FunctionSpaces.Evolution.Time b T → X) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g t.val = g t := by
  simp only [PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend, dif_pos t.property]

omit [NormedSpace ℝ X] [CompleteSpace X] in
private theorem zero_memLp {b T : ℝ} {q : ℝ≥0∞} {g : PParabolic.FunctionSpaces.Evolution.Time b T → X}
    (hg : MemLp g q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) : MemLp (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g) q volume := by
  have hi : MemLp (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g) q (volume.restrict (Ioo b T)) := by
    rw [← map_comap_subtype_coe measurableSet_Ioo,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioo).memLp_map_measure_iff]
    simpa only [Function.comp_def, zero_coe, PParabolic.FunctionSpaces.Evolution.timeMeasure] using hg
  have he : (Ioo b T).indicator (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g) =
      PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend g := by
    funext x
    by_cases hx : x ∈ Ioo b T
    · exact indicator_of_mem hx _
    · simp only [indicator_of_notMem hx, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend, dif_neg hx]
  rw [← he]
  exact (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hi

omit [CompleteSpace X] in
private theorem integral_comp_real {b T : ℝ} (f : ℝ → X) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, f t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = ∫ x in Ioo b T, f x :=
  integral_subtype_comap measurableSet_Ioo f

omit [CompleteSpace X] in
private theorem integral_slice_real {b T : ℝ}
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val ≤ t.val) (f : ℝ → X) :
    (∫ τ, f τ.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) = ∫ x in s.val..t.val, f x := by
  change (∫ τ in PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t, f τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = _
  rw [← integral_indicator (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice s t)]
  have hi : (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice s t).indicator (fun τ => f τ.val) τ) =
      fun τ => (Ioc s.val t.val).indicator f τ.val := by
    funext τ
    exact Set.indicator_comp_right (s := Ioc s.val t.val)
      (g := f) (x := τ) (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
  rw [hi, integral_comp_real, setIntegral_indicator measurableSet_Ioc,
    intervalIntegral.integral_of_le hst]
  apply setIntegral_congr_set
  filter_upwards [Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)) (a := s.val) (b := t.val)] with x hx
  change (x ∈ Ioo b T ∩ Ioc s.val t.val) ↔ x ∈ Ioc s.val t.val
  constructor
  · exact And.right
  · intro h
    have h' := hx.mpr h
    exact ⟨⟨lt_of_le_of_lt s.property.1 h'.1,
      lt_of_lt_of_le h'.2 t.property.2⟩, h⟩

private theorem raw_quotient_identity {b T a c h : ℝ}
    (hba : b < a) (hcT : c < T) (hh : 0 < h) (hshift : c+h ≤ T)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (u d : PParabolic.FunctionSpaces.Evolution.Time b T → X)
    (hd : MemLp d q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (U : ℝ → X)
    (hAE : u =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] fun t => U t.val)
    (hinc : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
      U t.val-U s.val = ∫ τ, d τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      h⁻¹ • (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend u (t.val+h)-PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend u t.val) -
          PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d t.val =
        h⁻¹ • ∫ s : PParabolic.FunctionSpaces.Evolution.Time 0 h,
          (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d (t.val+s.val)-PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d t.val)
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 h := by
  have hreal : ∀ᵐ x ∂volume.restrict (Ioo b T), PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend u x = U x := by
    rw [← map_comap_subtype_coe measurableSet_Ioo]
    apply (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mpr
    change ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend u t.val = U t.val
    filter_upwards [hAE] with t ht
    exact (zero_coe u t).trans ht
  have hall : ∀ᵐ x ∂volume, x ∈ Ioo b T → PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend u x = U x :=
    (ae_restrict_iff' measurableSet_Ioo).mp hreal
  have ht := MeasureTheory.QuasiMeasurePreserving.ae (coe_qmp a c) hall
  have hth := MeasureTheory.QuasiMeasurePreserving.ae
    ((measurePreserving_add_right volume h).quasiMeasurePreserving.comp (coe_qmp a c)) hall
  filter_upwards [ht, hth] with t ht hth
  change t.val+h ∈ Ioo b T → PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend u (t.val+h) = U (t.val+h) at hth
  have htin : t.val ∈ Ioo b T := ⟨hba.trans t.property.1, t.property.2.trans hcT⟩
  have hthin : t.val+h ∈ Ioo b T :=
    ⟨htin.1.trans (lt_add_of_pos_right _ hh),
      by linarith only [t.property.2, hshift]⟩
  let s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T := ⟨t.val, htin.1.le, htin.2.le⟩
  let r : PParabolic.FunctionSpaces.Evolution.ClosedTime b T := ⟨t.val+h, hthin.1.le, hthin.2.le⟩
  have hsr : s.val ≤ r.val := le_add_of_nonneg_right hh.le
  have he : U (t.val+h)-U t.val =
      ∫ x in t.val..t.val+h, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d x := by
    calc
      _ = ∫ τ, d τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s r := hinc s r hsr
      _ = ∫ τ, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d τ.val ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s r :=
        integral_congr_ae (Eventually.of_forall fun τ => (zero_coe d τ).symm)
      _ = _ := integral_slice_real s r hsr _
  have hm : (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 h).real univ = h := by
    rw [measureReal_def, PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_univ, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hh.le]
  have hishift : Integrable (fun s : PParabolic.FunctionSpaces.Evolution.Time 0 h => PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d (t.val+s.val))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 h) :=
    (restriction_memLp ((zero_memLp hd).comp_measurePreserving
      (measurePreserving_add_left volume t.val)) 0 h).integrable (Fact.out : 1 ≤ q)
  have hchange : (∫ s : PParabolic.FunctionSpaces.Evolution.Time 0 h, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d (t.val+s.val) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 h) =
      ∫ x in t.val..t.val+h, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d x := by
    rw [integral_comp_real (fun x : ℝ => PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d (t.val+x)),
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hh.le,
      intervalIntegral.integral_comp_add_left, add_zero]
  rw [ht htin, hth hthin, he, integral_sub hishift (integrable_const _), hchange,
    integral_const, hm, smul_sub, smul_smul, inv_mul_cancel₀ hh.ne', one_smul]

private theorem average_bound_le (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞)
    {F : ℝ → X} (hF : MemLp F q volume) {a c h : ℝ} (hac : a ≤ c) (hh : 0 < h) :
    eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => h⁻¹ • ∫ s : PParabolic.FunctionSpaces.Evolution.Time 0 h,
      (F (t.val+s.val)-F t.val) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 h) q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ≤
      ENNReal.ofReal (h⁻¹) * ∫⁻ s : PParabolic.FunctionSpaces.Evolution.Time 0 h,
        eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => F (t.val+s.val)-F t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 h := by
  rcases lt_or_eq_of_le hac with hlt | rfl
  · exact (average_bound q hq hF hlt hh).2
  · have hz : PParabolic.FunctionSpaces.Evolution.timeMeasure a a = 0 := Measure.measure_univ_eq_zero.mp (by
      rw [PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_univ, Ioo_self, measure_empty])
    simp only [hz, eLpNorm_measure_zero, zero_le]

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.forward_difference_quotients {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {b T : ℝ} (hbt : b < T)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (u d : PParabolic.FunctionSpaces.Evolution.Time b T → X)
    (hu : MemLp u q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hd : MemLp d q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (L : StrongDual ℝ X) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, L (u t) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
          -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, L (d t) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    {a c : ℝ} (hba : b < a) (hac : a ≤ c) (hcT : c < T) :
    (∀ h : ℝ, 0 < h → c + h ≤ T →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
        h⁻¹ • (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend u (t.val+h) - PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend u t.val) -
            PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d t.val =
          h⁻¹ • ∫ s : PParabolic.FunctionSpaces.Evolution.Time 0 h,
            (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d (t.val+s.val) - PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d t.val)
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 h) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a c, Integrable
        (fun s : PParabolic.FunctionSpaces.Evolution.Time 0 h => PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d (t.val+s.val) -
          PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 h)) ∧
      MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a c =>
        h⁻¹ • (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend u (t.val+h) - PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend u t.val) -
          PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∧
      (∫⁻ s : PParabolic.FunctionSpaces.Evolution.Time 0 h,
        eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d (t.val+s.val) -
          PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 h) < ∞ ∧
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time a c =>
        h⁻¹ • (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend u (t.val+h) - PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend u t.val) -
          PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ≤
        ENNReal.ofReal (h⁻¹) * ∫⁻ s : PParabolic.FunctionSpaces.Evolution.Time 0 h,
          eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d (t.val+s.val) -
            PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 h) ∧
    Tendsto (fun h : ℝ =>
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time a c =>
        h⁻¹ • (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend u (t.val+h) - PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend u t.val) -
          PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hU := Wiener.Evolution.AbstractEnergy.zero_memLp hu
  have hF := Wiener.Evolution.AbstractEnergy.zero_memLp hd
  obtain ⟨U, _hAC, hAE, _hderiv, hinc⟩ :=
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_absolutelyContinuous_representative hbt
      (hu.integrable (Fact.out : 1 ≤ q)) (hd.integrable (Fact.out : 1 ≤ q)) hweak
  have hstep : (∀ h : ℝ, 0 < h → c + h ≤ T →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
        h⁻¹ • (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend u (t.val+h) - PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend u t.val) -
            PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d t.val =
          h⁻¹ • ∫ s : PParabolic.FunctionSpaces.Evolution.Time 0 h,
            (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d (t.val+s.val) - PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d t.val)
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 h) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a c, Integrable
        (fun s : PParabolic.FunctionSpaces.Evolution.Time 0 h => PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d (t.val+s.val) -
          PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 h)) ∧
      MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a c =>
        h⁻¹ • (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend u (t.val+h) - PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend u t.val) -
          PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∧
      (∫⁻ s : PParabolic.FunctionSpaces.Evolution.Time 0 h,
        eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d (t.val+s.val) -
          PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 h) < ∞ ∧
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time a c =>
        h⁻¹ • (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend u (t.val+h) - PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend u t.val) -
          PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ≤
        ENNReal.ofReal (h⁻¹) * ∫⁻ s : PParabolic.FunctionSpaces.Evolution.Time 0 h,
          eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d (t.val+s.val) -
            PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 h) := by
    intro h hh hshift
    have he := Wiener.Evolution.AbstractEnergy.raw_quotient_identity hba hcT hh hshift q u d hd U hAE hinc
    have herror : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a c =>
        h⁻¹ • (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend u (t.val+h)-PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend u t.val) -
          PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend d t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) :=
      ((Wiener.Evolution.AbstractEnergy.restriction_memLp
        ((hU.comp_measurePreserving (measurePreserving_add_right volume h)).sub hU) a c).const_smul
          h⁻¹).sub (Wiener.Evolution.AbstractEnergy.restriction_memLp hF a c)
    refine ⟨he, fun t => Wiener.Evolution.AbstractEnergy.shifted_integrable q hF h t.val, herror,
      Wiener.Evolution.AbstractEnergy.finite_mixed_norm q hF a c h, ?_⟩
    rw [eLpNorm_congr_ae he]
    exact Wiener.Evolution.AbstractEnergy.average_bound_le q hq hF hac hh
  refine ⟨hstep, ENNReal.tendsto_nhds_zero.2 ?_⟩
  intro ε hε
  have hevent := ENNReal.tendsto_nhds_zero.1
    (Wiener.Evolution.AbstractEnergy.tendsto_average_translation_norm q hq hF a c) ε hε
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), h < T-c :=
    (gt_mem_nhds (sub_pos.mpr hcT)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hevent, hsmall, self_mem_nhdsWithin] with h he hhsmall hh
  exact (hstep h hh (by linarith only [hhsmall])).2.2.2.2.trans he


end Wiener.Evolution.AbstractEnergy
end
