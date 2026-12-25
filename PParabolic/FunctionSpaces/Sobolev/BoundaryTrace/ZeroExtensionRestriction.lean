/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses
public import PParabolic.FunctionSpaces.Sobolev.Restriction.SobolevRestriction
import PParabolic.FunctionSpaces.Sobolev.Restriction.ZeroExtension
namespace Wiener
end Wiener
namespace Wiener.BoundaryTrace
end Wiener.BoundaryTrace


/-! Prerequisites for the spatial trace theorem, without constructing a boundary trace. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.BoundaryTrace

/-- Zero extension of an approximation-defined zero-boundary class exists uniquely
in the full global Sobolev carrier, with both physical AE identities. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.existsUnique_zeroExtension {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (z : PParabolic.FunctionSpaces.ZeroTraceClass p hD) :
    ∃! w : PParabolic.Sobolev p (isOpen_univ : IsOpen (univ : Set (PParabolic.Space n))),
      (w.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume]
        D.indicator (z.val.fst : PParabolic.Space n → ℝ) ∧
      (w.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume]
        D.indicator (z.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) := by
  have hv : MemLp (D.indicator (z.val.fst : PParabolic.Space n → ℝ)) p.q volume :=
    (memLp_indicator_iff_restrict hD.measurableSet.nullMeasurableSet).2 (Lp.memLp z.val.fst)
  have hg : MemLp (D.indicator (z.val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) p.q volume :=
    (memLp_indicator_iff_restrict hD.measurableSet.nullMeasurableSet).2 (Lp.memLp z.val.snd)
  let pair : PParabolic.FunctionSpaces.SobolevLpPair p (univ : Set (PParabolic.Space n)) :=
    WithLp.toLp p.q
      (((hv.restrict univ).toLp _), ((hg.restrict univ).toLp _))
  have hpair : PParabolic.FunctionSpaces.Internal.IsZeroTracePair p univ pair := by
    obtain ⟨u, huv, hug⟩ := z.property
    let w := PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionWitness (hoU := hD) (subset_univ D) u
    refine ⟨w, ?_, ?_⟩
    · exact (hv.restrict univ).coeFn_toLp.trans
        (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_indicator_ae (hoU := hD) huv)
    · apply (hg.restrict univ).coeFn_toLp.trans
      filter_upwards [PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_indicator_ae
        (D := (univ : Set (PParabolic.Space n))) (hoU := hD) hug] with x hx
      change D.indicator (z.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) x = _ at hx ⊢
      rw [hx]
      by_cases hxD : x ∈ D
      · simp only [indicator_of_mem hxD, w, PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionWitness]
      · simp only [indicator_of_notMem hxD, w, PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionWitness]
        rfl
  let w : PParabolic.Sobolev p (isOpen_univ : IsOpen (univ : Set (PParabolic.Space n))) :=
    ⟨pair, PParabolic.FunctionSpaces.Internal.zeroTraceGraph_le_sobolevGraph p isOpen_univ hpair⟩
  have hwv : (w.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume]
      D.indicator (z.val.fst : PParabolic.Space n → ℝ) := by
    simpa only [Measure.restrict_univ] using! (hv.restrict univ).coeFn_toLp
  have hwg : (w.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume]
      D.indicator (z.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) := by
    simpa only [Measure.restrict_univ] using! (hg.restrict univ).coeFn_toLp
  refine ⟨w, ⟨hwv, hwg⟩, ?_⟩
  intro v hvw
  apply PParabolic.Sobolev.value_injective p isOpen_univ
  apply Lp.ext
  simpa only [Measure.restrict_univ] using hvw.1.trans hwv.symm

/-- The unique global Sobolev zero extension of an approximation-defined zero-boundary class. -/
def _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (z : PParabolic.FunctionSpaces.ZeroTraceClass p hD) :
    PParabolic.Sobolev p (isOpen_univ : IsOpen (univ : Set (PParabolic.Space n))) :=
  (PParabolic.FunctionSpaces.Internal.BoundaryTrace.existsUnique_zeroExtension p hD z).exists.choose

/-- The complete value/gradient characterization, including uniqueness. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension_eq_iff {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (z : PParabolic.FunctionSpaces.ZeroTraceClass p hD)
    (w : PParabolic.Sobolev p (isOpen_univ : IsOpen (univ : Set (PParabolic.Space n)))) :
    w = PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD z ↔
      (w.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume]
        D.indicator (z.val.fst : PParabolic.Space n → ℝ) ∧
      (w.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume]
        D.indicator (z.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) := by
  constructor
  · rintro rfl
    exact (PParabolic.FunctionSpaces.Internal.BoundaryTrace.existsUnique_zeroExtension p hD z).exists.choose_spec
  · intro hw
    apply PParabolic.Sobolev.value_injective p isOpen_univ
    apply Lp.ext
    simpa only [Measure.restrict_univ] using! hw.1.trans
      (PParabolic.FunctionSpaces.Internal.BoundaryTrace.existsUnique_zeroExtension p hD z).exists.choose_spec.1.symm

/-- Zero extension is isometric for the source value/Euclidean-gradient p-sum norm. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.norm_zeroExtension {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (z : PParabolic.FunctionSpaces.ZeroTraceClass p hD) :
    ‖PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD z‖ = ‖z‖ := by
  have hz := (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension_eq_iff p hD z (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD z)).1 rfl
  rw [PParabolic.Sobolev.norm_eq, PParabolic.FunctionSpaces.ZeroTraceClass.norm_eq,
    Lp.norm_def, Lp.norm_def, Lp.norm_def, Lp.norm_def]
  simp only [Measure.restrict_univ]
  rw [eLpNorm_congr_ae hz.1, eLpNorm_congr_ae hz.2,
    eLpNorm_indicator_eq_eLpNorm_restrict hD.measurableSet.nullMeasurableSet,
    eLpNorm_indicator_eq_eLpNorm_restrict hD.measurableSet.nullMeasurableSet]

/-- Restriction contracts the exact source Sobolev norm on arbitrary open subsets. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.norm_restrict_le {n : ℕ} (p : PParabolic.Exponent) {D U : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hU : IsOpen U) (hUD : U ⊆ D) (z : PParabolic.Sobolev p hD) :
    ‖PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hD hU hUD z‖ ≤ ‖z‖ := by
  have hv : ‖(PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hD hU hUD z).val.fst‖ ≤
      ‖z.val.fst‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top z.val.fst)
    rw [eLpNorm_congr_ae
      (PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev_value_ae p hD hU hUD z)]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hUD le_rfl)
  have hg : ‖(PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hD hU hUD z).val.snd‖ ≤
      ‖z.val.snd‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top z.val.snd)
    rw [eLpNorm_congr_ae
      (PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev_gradient_ae p hD hU hUD z)]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hUD le_rfl)
  rw [PParabolic.Sobolev.norm_eq, PParabolic.Sobolev.norm_eq]
  exact Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _))
    (add_le_add (Real.rpow_le_rpow (norm_nonneg _) hv p.pos.le)
      (Real.rpow_le_rpow (norm_nonneg _) hg p.pos.le)) (one_div_nonneg.mpr p.pos.le)

/-- Interior nonnegativity is preserved by the genuine restriction of AE classes.
This statement does not assert positivity of an unconstructed boundary trace. -/
private theorem restrict_nonneg {n : ℕ} (p : PParabolic.Exponent) {D U : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hU : IsOpen U) (hUD : U ⊆ D) (z : PParabolic.Sobolev p hD)
    (hz : ∀ᵐ x ∂volume.restrict D, 0 ≤ z.val.fst x) :
    ∀ᵐ x ∂volume.restrict U,
      0 ≤ (PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hD hU hUD z).val.fst x := by
  filter_upwards [hz.filter_mono (ae_mono (Measure.restrict_mono hUD le_rfl)),
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev_value_ae p hD hU hUD z] with x hx heq
  rw [heq]
  exact hx

end Wiener.BoundaryTrace
end
