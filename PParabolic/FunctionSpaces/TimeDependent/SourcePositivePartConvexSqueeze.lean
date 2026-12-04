/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.FunctionSpaces.TimeDependent.SourcePositivePartDifferenceLimits
public import PParabolic.FunctionSpaces.TimeDependent.PositivePartTimeChain
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Source-level positive-part convex squeeze, using the literal continuous
value inclusion and no numerical Sobolev threshold.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

/-- The actual forward difference of the continuous H path, embedded into its
original V-star carrier by the literal source inclusion.
-/
def _root_.PParabolic.FunctionSpaces.Internal.Evolution.sourceHPathDifferenceQuotient
    (J : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb) (U : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hsmall : h < δ)
    (t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ)) : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb :=
  h⁻¹ • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual J.toValue
    (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t) -
      U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)))

/-- Convex supporting bounds for the source positive-part energy, expressed
through the actual continuous inclusion into the H carrier.
-/
private theorem source_positivePartEnergy_sub_bounds_dual
    (J : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb)
    (x y c : PParabolic.FunctionSpaces.ValueLp D) (wx wy : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hx : J.toValue wx = Lp.posPart (x-c))
    (hy : J.toValue wy = Lp.posPart (y-c)) :
    PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual J.toValue (x-y) wy ≤
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy x c - PParabolic.Analysis.Internal.Analysis.positivePartEnergy y c ∧
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy x c - PParabolic.Analysis.Internal.Analysis.positivePartEnergy y c ≤
        PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual J.toValue (x-y) wx := by
  have hl := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_remainder_bounds y c (x-y)).1
  have hu := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_remainder_bounds x c (y-x)).1
  rw [add_sub_cancel] at hl hu
  rw [PParabolic.Analysis.Internal.Analysis.positivePartEnergyDerivative_apply, real_inner_comm] at hl hu
  have hneg : inner ℝ (y-x) (Lp.posPart (x-c)) =
      -inner ℝ (x-y) (Lp.posPart (x-c)) := by
    rw [← neg_sub x y, inner_neg_left]
  rw [hneg] at hu
  constructor
  · change inner ℝ (x-y) (J.toValue wy) ≤ _
    rw [hy]
    linarith
  · change _ ≤ inner ℝ (x-y) (J.toValue wx)
    rw [hx]
    linarith

private theorem source_ae_real_of_time {P : ℝ → Prop}
    (hP : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, P t.val) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ioo b T → P x := by
  have hi : ∀ᵐ x ∂volume.restrict (Ioo b T), P x := by
    rw [← map_comap_subtype_coe measurableSet_Ioo]
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mpr hP
  exact (ae_restrict_iff' measurableSet_Ioo).mp hi

private theorem source_ae_real_restriction {P : ℝ → Prop}
    (hP : ∀ᵐ x ∂(volume : Measure ℝ), P x) {a c : ℝ} :
    ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time a c ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, P t.val := by
  have hi : ∀ᵐ x ∂volume.restrict (Ioo a c), P x := ae_restrict_of_ae hP
  rw [← map_comap_subtype_coe measurableSet_Ioo] at hi
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mp hi

/-- The genuine two-sided energy quotient estimate on an inner source window.
Both positive-part profiles are the same actual W0^(1,p) path at the base and
shifted times.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.source_ae_positivePartEnergy_differenceQuotient_bounds
    (J : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb) (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) (c : PParabolic.FunctionSpaces.ValueLp D)
    {w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      J.toValue (w t) = Lp.posPart (PParabolic.FunctionSpaces.Evolution.HPath.interior U t-c))
    {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hsmall : h < δ) :
    ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ),
      PParabolic.FunctionSpaces.Internal.Evolution.sourceHPathDifferenceQuotient J U hδ hh hsmall t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) ≤
          (PParabolic.Analysis.Internal.Analysis.positivePartEnergy
              (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) c -
            PParabolic.Analysis.Internal.Analysis.positivePartEnergy
              (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) c) / h ∧
        (PParabolic.Analysis.Internal.Analysis.positivePartEnergy
              (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) c -
            PParabolic.Analysis.Internal.Analysis.positivePartEnergy
              (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) c) / h ≤
          PParabolic.FunctionSpaces.Internal.Evolution.sourceHPathDifferenceQuotient J U hδ hh hsmall t
            (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall w t) := by
  let P : ℝ → Prop := fun x => ∀ hx : x ∈ Ioo b T,
    J.toValue (w ⟨x, hx⟩) =
      Lp.posPart (PParabolic.FunctionSpaces.Evolution.HPath.interior U ⟨x, hx⟩-c)
  have hP : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, P t.val := by
    filter_upwards [hshared] with t ht
    intro hx
    exact ht
  have hreal : ∀ᵐ x ∂(volume : Measure ℝ), P x := by
    filter_upwards [Wiener.Evolution.source_ae_real_of_time hP] with x hx
    by_cases hmem : x ∈ Ioo b T
    · exact hx hmem
    · intro hm
      exact False.elim (hmem hm)
  have hshift : ∀ᵐ x ∂(volume : Measure ℝ), P (x+h) :=
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hreal
  have hbase := Wiener.Evolution.source_ae_real_restriction (a := b+δ) (c := T-δ) hreal
  have hnext := Wiener.Evolution.source_ae_real_restriction (a := b+δ) (c := T-δ) hshift
  filter_upwards [hbase, hnext] with t ht hs
  have hy := ht (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t).property
  have hx := hs (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTime hδ hh hsmall t).property
  have hbound := Wiener.Evolution.source_positivePartEnergy_sub_bounds_dual J
    (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t))
    (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) c
    (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ hh hsmall w t)
    (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) hx hy
  have hdiv := And.intro
    (div_le_div_of_nonneg_right hbound.1 hh.le)
    (div_le_div_of_nonneg_right hbound.2 hh.le)
  simpa only [PParabolic.FunctionSpaces.Internal.Evolution.sourceHPathDifferenceQuotient, PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual_apply,
    map_smul, smul_apply, smul_eq_mul,
    div_eq_mul_inv, mul_comm] using hdiv

private theorem sourceHPathDifferenceQuotient_eq_zeroExtended
    (J : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb) (U : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hsmall : h < δ)
    (t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ)) :
    PParabolic.FunctionSpaces.Internal.Evolution.sourceHPathDifferenceQuotient J U hδ hh hsmall t =
      h⁻¹ • (PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend
          (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual J.toValue (PParabolic.FunctionSpaces.Evolution.HPath.interior U τ))
          (t.val+h) -
        PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend
          (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual J.toValue (PParabolic.FunctionSpaces.Evolution.HPath.interior U τ))
          t.val) := by
  have hmem₁ : t.val+h ∈ Ioo b T :=
    (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTime hδ hh hsmall t).property
  have hmem₀ : t.val ∈ Ioo b T := (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t).property
  simp only [PParabolic.FunctionSpaces.Internal.Evolution.sourceHPathDifferenceQuotient, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend,
    dif_pos hmem₁, dif_pos hmem₀, PParabolic.FunctionSpaces.Evolution.HPath.interior]
  have hs : PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t =
      PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t.val+h, hmem₁⟩ := by
    apply Subtype.ext
    rfl
  have hbaseEq : PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t) = PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t.val, hmem₀⟩ := by
    apply Subtype.ext
    rfl
  rw [hs, hbaseEq]
  rw [map_sub]

private theorem sourceHPathDifferenceQuotient_continuous
    (J : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb) (U : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hsmall : h < δ) :
    Continuous (PParabolic.FunctionSpaces.Internal.Evolution.sourceHPathDifferenceQuotient J U hδ hh hsmall) := by
  have hs : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) =>
      PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t) :=
    (continuous_subtype_val.add continuous_const).subtype_mk _
  have hbaseC : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) =>
      PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t)) := continuous_subtype_val.subtype_mk _
  have hpath : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) =>
      U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t) - U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) :=
    (U.continuous.comp hs).sub (U.continuous.comp hbaseC)
  have hscalar : Continuous (fun _ : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) => (h⁻¹ : ℝ)) :=
    continuous_const
  change Continuous (fun t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) =>
    h⁻¹ • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual J.toValue
      (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t) - U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))))
  exact hscalar.smul ((PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual J.toValue).continuous.comp hpath)

/-- Each fixed actual source path quotient has its conjugate-exponent Bochner
membership on the inner time interval.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.sourceHPathDifferenceQuotient_memLp
    (J : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb) (U : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hsmall : h < δ) :
    MemLp (PParabolic.FunctionSpaces.Internal.Evolution.sourceHPathDifferenceQuotient J U hδ hh hsmall)
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) := by
  let sc : Set.Icc (b+δ) (T-δ) → PParabolic.FunctionSpaces.Evolution.ClosedTime b T := fun t =>
    ⟨t.val+h, by constructor <;> linarith [t.property.1, t.property.2, hδ, hh, hsmall]⟩
  let bc : Set.Icc (b+δ) (T-δ) → PParabolic.FunctionSpaces.Evolution.ClosedTime b T := fun t =>
    ⟨t.val, by constructor <;> linarith [t.property.1, t.property.2, hδ]⟩
  have hsc : Continuous sc :=
    (continuous_subtype_val.add continuous_const).subtype_mk _
  have hbc : Continuous bc := continuous_subtype_val.subtype_mk _
  have hpath : Continuous (fun t : Set.Icc (b+δ) (T-δ) =>
      U (sc t)-U (bc t)) := (U.continuous.comp hsc).sub (U.continuous.comp hbc)
  have hscalar : Continuous (fun _ : Set.Icc (b+δ) (T-δ) => (h⁻¹ : ℝ)) :=
    continuous_const
  let G : C(Set.Icc (b+δ) (T-δ), PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) :=
    ⟨fun t => h⁻¹ • PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual J.toValue (U (sc t)-U (bc t)),
      hscalar.smul ((PParabolic.FunctionSpaces.Internal.Evolution.AbstractEnergy.hToDual J.toValue).continuous.comp hpath)⟩
  obtain ⟨C, hC⟩ := (isCompact_range G.continuous).isBounded.exists_norm_le
  apply MemLp.of_bound (Wiener.Evolution.sourceHPathDifferenceQuotient_continuous J U hδ hh hsmall).aestronglyMeasurable C
  filter_upwards [] with t
  let tc : Set.Icc (b+δ) (T-δ) := ⟨t.val, t.property.1.le, t.property.2.le⟩
  have heq : PParabolic.FunctionSpaces.Internal.Evolution.sourceHPathDifferenceQuotient J U hδ hh hsmall t = G tc := by
    rfl
  rw [heq]
  exact hC _ (mem_range_self tc)

private theorem source_integrable_test_mul {a c : ℝ} {f : PParabolic.FunctionSpaces.Evolution.Time a c → ℝ}
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure a c)) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Integrable (fun t => ψ t.val * f t) (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ.continuousOn
  exact hf.bdd_mul (hψ.comp continuous_subtype_val).aestronglyMeasurable
    (Eventually.of_forall fun t => hC t.val ⟨t.property.1.le, t.property.2.le⟩)

private theorem source_integrable_scalarEnergyQuotient
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) (c : PParabolic.FunctionSpaces.ValueLp D) {δ h : ℝ}
    (hδ : 0 < δ) (hh : 0 < h) (hsmall : h < δ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) => ψ t.val *
      ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t)) c -
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) c) / h))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) := by
  let sc : Set.Icc (b+δ) (T-δ) → PParabolic.FunctionSpaces.Evolution.ClosedTime b T := fun t =>
    ⟨t.val+h, by constructor <;> linarith [t.property.1, t.property.2, hδ, hh, hsmall]⟩
  let bc : Set.Icc (b+δ) (T-δ) → PParabolic.FunctionSpaces.Evolution.ClosedTime b T := fun t =>
    ⟨t.val, by constructor <;> linarith [t.property.1, t.property.2, hδ]⟩
  have hsc : Continuous sc :=
    (continuous_subtype_val.add continuous_const).subtype_mk _
  have hbc : Continuous bc := continuous_subtype_val.subtype_mk _
  let E : PParabolic.FunctionSpaces.Evolution.ClosedTime b T → ℝ := fun t => PParabolic.Analysis.Internal.Analysis.positivePartEnergy (U t) c
  have hE : Continuous E := PParabolic.FunctionSpaces.Internal.Evolution.continuous_positivePartEnergy_path U c
  let G : C(Set.Icc (b+δ) (T-δ), ℝ) :=
    ⟨fun t => ψ t.val * ((E (sc t)-E (bc t))/h),
      (hψ.comp continuous_subtype_val).mul
        (((hE.comp hsc).sub (hE.comp hbc)).div_const h)⟩
  let proj : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) → Set.Icc (b+δ) (T-δ) :=
    fun t => ⟨t.val, t.property.1.le, t.property.2.le⟩
  have hproj : Continuous proj := continuous_subtype_val.subtype_mk _
  have heq : (fun t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) => ψ t.val *
      ((E (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t) -
        E (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) / h)) = fun t => G (proj t) := by
    funext t
    have hs : sc (proj t) = PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t := by
      apply Subtype.ext
      rfl
    have hb : bc (proj t) = PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t) := by
      apply Subtype.ext
      rfl
    change ψ t.val * ((E (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ hh hsmall t) -
      E (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) / h) =
        ψ t.val * ((E (sc (proj t))-E (bc (proj t))) / h)
    rw [hs, hb]
  obtain ⟨C, hC⟩ := (isCompact_range G.continuous).isBounded.exists_norm_le
  have hcont := G.continuous.comp hproj
  rw [heq]
  exact (integrable_const C).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun t => hC _ (mem_range_self (proj t)))

/-- Both tested outer terms of the source convex squeeze converge to the same
original dual pairing, for every source exponent p>1.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.source_positivePartEnergy_outer_pairing_limits
    (hbt : b < T) (J : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    {w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) (J.toValue v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    {δ : ℝ} (hδ : 0 < δ) (hinner : b+δ ≤ T-δ)
    {h : ℕ → ℝ} (hh : ∀ j, 0 < h j) (hsmall : ∀ j, h j < δ)
    (ht : Tendsto h atTop (𝓝 0))
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Tendsto (fun j => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ), ψ t.val *
      PParabolic.FunctionSpaces.Internal.Evolution.sourceHPathDifferenceQuotient J U hδ (hh j) (hsmall j) t
        (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) atTop
      (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ), ψ t.val *
        PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ d t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ))) ∧
    Tendsto (fun j => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ), ψ t.val *
      PParabolic.FunctionSpaces.Internal.Evolution.sourceHPathDifferenceQuotient J U hδ (hh j) (hsmall j) t
        (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ (hh j) (hsmall j) w t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) atTop
      (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ), ψ t.val *
        PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ d t (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ))) := by
  let G : ℕ → PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb :=
    fun j => PParabolic.FunctionSpaces.Internal.Evolution.sourceHPathDifferenceQuotient J U hδ (hh j) (hsmall j)
  have hright : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hh⟩
  have hsource := PParabolic.FunctionSpaces.Internal.Evolution.source_dual_difference_limit_for_source_inclusion
    hbt J U hd hweak (by linarith) hinner (by linarith)
  have hGlimRaw := hsource.comp hright
  have hGlim : Tendsto (fun j => eLpNorm
      (fun t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) => G j t-PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ d t)
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ))) atTop (𝓝 0) := by
    convert hGlimRaw using 1
    funext j
    apply eLpNorm_congr_ae
    exact Eventually.of_forall fun t => by
      change PParabolic.FunctionSpaces.Internal.Evolution.sourceHPathDifferenceQuotient J U hδ (hh j) (hsmall j) t -
        PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ d t = _
      have hmem₁ : t.val+h j ∈ Ioo b T :=
        (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTime hδ (hh j) (hsmall j) t).property
      have hmem₀ : t.val ∈ Ioo b T := (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t).property
      rw [Wiener.Evolution.sourceHPathDifferenceQuotient_eq_zeroExtended]
      simp only [PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend]
      rw [dif_pos hmem₁, dif_pos hmem₀]
      rw [dif_pos hmem₀]
      simp only [PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile, PParabolic.FunctionSpaces.Evolution.HPath.interior]
      have htime : PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t = ⟨t.val, hmem₀⟩ := by
        apply Subtype.ext
        rfl
      rw [htime]
  have hdi := PParabolic.FunctionSpaces.Internal.Evolution.memLp_innerTimeProfile hδ hd
  have hwi := PParabolic.FunctionSpaces.Internal.Evolution.memLp_innerTimeProfile hδ hw
  have hGmem (j : ℕ) := PParabolic.FunctionSpaces.Internal.Evolution.sourceHPathDifferenceQuotient_memLp
    J U hδ (hh j) (hsmall j)
  have hWconst : Tendsto (fun _ : ℕ => eLpNorm
      (fun t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) => PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t-
        PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ))) atTop (𝓝 0) := by
    simpa only [sub_self, eLpNorm_zero'] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
  have hWshift := PParabolic.FunctionSpaces.Internal.Evolution.tendsto_eLpNorm_shiftedInnerTimeProfile_sub
    p hδ hw hh hsmall ht
  exact ⟨
    PParabolic.FunctionSpaces.Internal.Evolution.tendsto_integral_test_mul_dual_pairing_of_strong p hdi hwi
      (fun _ => hwi) hGmem hWconst hGlim hψ,
    PParabolic.FunctionSpaces.Internal.Evolution.tendsto_integral_test_mul_dual_pairing_of_strong p hdi hwi
      (fun j => PParabolic.FunctionSpaces.Internal.Evolution.memLp_shiftedInnerTimeProfile p hδ hw (hh j) (hsmall j))
      hGmem hWshift hGlim hψ⟩

end Wiener.Evolution
end
