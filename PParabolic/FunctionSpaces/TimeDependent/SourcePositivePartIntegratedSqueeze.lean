/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.FunctionSpaces.TimeDependent.SourcePositivePartConvexSqueeze
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Integrated convex squeeze for the exact source data. The positive test is
continuous; smoothness is only needed later for the scalar difference limit.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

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

/-- The complete tested source convex squeeze: its actual finite-difference
middle term lies between both dual pairings, and both bounds converge to the
same original pairing. It uses the source premise of a continuous V-to-H
inclusion, with no numerical Sobolev threshold.
-/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.source_positivePartEnergy_integrated_convex_squeeze
    (hbt : b < T) (J : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) (c : PParabolic.FunctionSpaces.ValueLp D)
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    {w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t) (J.toValue v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      J.toValue (w t) = Lp.posPart (PParabolic.FunctionSpaces.Evolution.HPath.interior U t-c))
    {δ : ℝ} (hδ : 0 < δ) (hinner : b+δ ≤ T-δ)
    {h : ℕ → ℝ} (hh : ∀ j, 0 < h j) (hsmall : ∀ j, h j < δ)
    (ht : Tendsto h atTop (𝓝 0))
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hψpos : ∀ x, 0 ≤ ψ x) :
    (∀ j,
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ), ψ t.val *
        PParabolic.FunctionSpaces.Internal.Evolution.sourceHPathDifferenceQuotient J U hδ (hh j) (hsmall j) t
          (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) ≤
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ), ψ t.val *
        ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
            (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hh j) (hsmall j) t)) c -
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy
            (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) c) / h j)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ) ∧
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ), ψ t.val *
        ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
            (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hh j) (hsmall j) t)) c -
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy
            (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) c) / h j)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) ≤
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ), ψ t.val *
        PParabolic.FunctionSpaces.Internal.Evolution.sourceHPathDifferenceQuotient J U hδ (hh j) (hsmall j) t
          (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ (hh j) (hsmall j) w t)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) ∧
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
  have houter := PParabolic.FunctionSpaces.Internal.Evolution.source_positivePartEnergy_outer_pairing_limits hbt J U hd hw
    hweak hδ hinner hh hsmall ht hψ
  have hwi := PParabolic.FunctionSpaces.Internal.Evolution.memLp_innerTimeProfile hδ hw
  have hGmem (j : ℕ) := PParabolic.FunctionSpaces.Internal.Evolution.sourceHPathDifferenceQuotient_memLp
    J U hδ (hh j) (hsmall j)
  have hAE (j : ℕ) := PParabolic.FunctionSpaces.Internal.Evolution.source_ae_positivePartEnergy_differenceQuotient_bounds
    J U c hshared hδ (hh j) (hsmall j)
  have hleft (j : ℕ) : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) =>
      ψ t.val * PParabolic.FunctionSpaces.Internal.Evolution.sourceHPathDifferenceQuotient J U hδ (hh j) (hsmall j) t
        (PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hδ w t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) :=
    Wiener.Evolution.source_integrable_test_mul
      (PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing (hGmem j) hwi) hψ
  have hrightI (j : ℕ) : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) =>
      ψ t.val * PParabolic.FunctionSpaces.Internal.Evolution.sourceHPathDifferenceQuotient J U hδ (hh j) (hsmall j) t
        (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hδ (hh j) (hsmall j) w t))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) :=
    Wiener.Evolution.source_integrable_test_mul
      (PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing (hGmem j)
        (PParabolic.FunctionSpaces.Internal.Evolution.memLp_shiftedInnerTimeProfile p hδ hw (hh j) (hsmall j))) hψ
  have hmid (j : ℕ) : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time (b+δ) (T-δ) => ψ t.val *
      ((PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (U (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hδ (hh j) (hsmall j) t)) c -
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hδ t))) c) / h j))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+δ) (T-δ)) :=
    Wiener.Evolution.source_integrable_scalarEnergyQuotient U c hδ (hh j) (hsmall j) hψ
  refine ⟨?_, houter.1, houter.2⟩
  intro j
  constructor
  · apply integral_mono_ae (hleft j) (hmid j)
    filter_upwards [hAE j] with t ht
    exact mul_le_mul_of_nonneg_left ht.1 (hψpos t.val)
  · apply integral_mono_ae (hmid j) (hrightI j)
    filter_upwards [hAE j] with t ht
    exact mul_le_mul_of_nonneg_left ht.2 (hψpos t.val)

end Wiener.Evolution
end
