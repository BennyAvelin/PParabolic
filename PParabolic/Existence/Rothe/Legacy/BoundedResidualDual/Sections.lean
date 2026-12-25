/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
public import PParabolic.Analysis.LpSections
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
namespace Wiener
end Wiener


/-! Source section and dual constructions. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

noncomputable section
namespace Wiener

private noncomputable def sourceA6TwoExponent : PParabolic.Exponent := ⟨2, by norm_num⟩

private theorem sourceA6_linf_ae_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : Lp ℝ ∞ μ) : ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖g‖ := by
  have htop : eLpNorm (g : α → ℝ) ∞ μ ≠ ∞ := (Lp.memLp g).eLpNorm_ne_top
  have heq : eLpNormEssSup (g : α → ℝ) μ = ENNReal.ofReal ‖g‖ := by
    calc
      eLpNormEssSup (g : α → ℝ) μ = eLpNorm (g : α → ℝ) ∞ μ :=
        (eLpNorm_exponent_top (Lp.aestronglyMeasurable g)).symm
      _ = ENNReal.ofReal ((eLpNorm (g : α → ℝ) ∞ μ).toReal) :=
        (ENNReal.ofReal_toReal htop).symm
      _ = ENNReal.ofReal ‖g‖ := by rw [Lp.norm_def]
  filter_upwards [enorm_ae_le_eLpNormEssSup (g : α → ℝ) μ] with x hx
  have h : ENNReal.ofReal ‖g x‖ ≤ ENNReal.ofReal ‖g‖ := by
    simpa only [Real.enorm_eq_ofReal_abs, Real.norm_eq_abs, heq] using hx
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp h

private noncomputable def sourceA6LpReindex {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q = 2) :
    Lp ℝ q μ ≃ₗᵢ[ℝ] Lp ℝ 2 μ := by
  cases hq
  exact LinearIsometryEquiv.refl ℝ (Lp ℝ 2 μ)

private theorem sourceA6LpReindex_coe {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q = 2)
    (f : Lp ℝ q μ) :
    (sourceA6LpReindex hq f : α → ℝ) =ᵐ[μ] (f : α → ℝ) := by
  cases hq
  rfl

private theorem sourceA6_memLpReindex {β E : Type*} [MeasurableSpace β]
    [NormedAddCommGroup E] {ν : Measure β} {q : ℝ≥0∞} (hq : q = 2)
    {F : β → E} (hF : MemLp F q ν) : MemLp F 2 ν := by
  cases hq
  exact hF

/-- A bounded space-time scalar has strongly measurable spatial L² sections,
with the source uniform L² bound. -/
theorem _root_.PParabolic.Existence.Internal.source_A6_spatial_sections {n : ℕ} (_hn : 1 ≤ n) (_p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (_hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDpos : 0 < volume D) (T : ℝ) (_hT : 0 < T)
    (g : Lp ℝ ∞ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.timeMeasure T))) :
    ∃ F : ℝ → PParabolic.FunctionSpaces.ValueLp D,
      AEStronglyMeasurable F (PParabolic.FunctionSpaces.timeMeasure T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T,
        (F t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => g (x, t)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T,
        ‖F t‖ ≤ (volume D).toReal ^ (1 / (2 : ℝ)) * ‖g‖) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let ν := PParabolic.FunctionSpaces.timeMeasure T
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (hDb.measure_lt_top (μ := volume)).ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (μ.prod ν) := inferInstance
  have hgBound : ∀ᵐ z ∂(μ.prod ν), ‖g z‖ ≤ ‖g‖ := Wiener.sourceA6_linf_ae_bound g
  have hg2 : MemLp (fun z : PParabolic.Space n × ℝ => g z)
      (PParabolic.Exponent.q Wiener.sourceA6TwoExponent) (μ.prod ν) :=
    MemLp.of_bound (Lp.aestronglyMeasurable g) ‖g‖ hgBound
  obtain ⟨F, hF, hFae⟩ :=
    PParabolic.Analysis.Internal.exists_lp_sections Wiener.sourceA6TwoExponent (g : PParabolic.Space n × ℝ → ℝ) hg2
  have hq : PParabolic.Exponent.q Wiener.sourceA6TwoExponent = 2 := by
    norm_num [Wiener.sourceA6TwoExponent, PParabolic.Exponent.q]
  let E : Lp ℝ (PParabolic.Exponent.q Wiener.sourceA6TwoExponent) μ ≃ₗᵢ[ℝ] PParabolic.FunctionSpaces.ValueLp D :=
    Wiener.sourceA6LpReindex (α := PParabolic.Space n) (μ := μ) hq
  let F' : ℝ → PParabolic.FunctionSpaces.ValueLp D := fun t => E (F t)
  have hF' : MemLp F' 2 ν := by
    have hFm : MemLp F' (PParabolic.Exponent.q Wiener.sourceA6TwoExponent) ν := by
      change MemLp (fun t => E (F t)) (PParabolic.Exponent.q Wiener.sourceA6TwoExponent) ν
      exact E.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' hF
    exact Wiener.sourceA6_memLpReindex hq hFm
  have hFae' : ∀ᵐ t ∂ν, (F' t : PParabolic.Space n → ℝ) =ᵐ[μ] fun x => g (x, t) := by
    filter_upwards [hFae] with t hFt
    have hE : (F' t : PParabolic.Space n → ℝ) =ᵐ[μ] (F t : PParabolic.Space n → ℝ) :=
      Wiener.sourceA6LpReindex_coe hq (F t)
    exact hE.trans hFt
  refine ⟨F', hF'.aestronglyMeasurable, ?_, ?_⟩
  · simpa only [ν] using hFae'
  · have hgBoundSections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, ‖g (x, t)‖ ≤ ‖g‖ := by
      exact Measure.ae_ae_of_ae_prod
        ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hgBound)
    filter_upwards [hFae', hgBoundSections] with t hFt hbound
    have hsection : (F' t : PParabolic.Space n → ℝ) =ᵐ[μ] fun x => g (x, t) := hFt
    have hnorm : ‖F' t‖ = (eLpNorm (fun x => g (x, t)) 2 μ).toReal := by
      rw [Lp.norm_def, eLpNorm_congr_ae hsection]
    rw [hnorm]
    have hsectionBound : ∀ᵐ x ∂μ, ‖g (x, t)‖ ≤ ‖g‖ := hbound
    have hle : eLpNorm (fun x => g (x, t)) 2 μ ≤
        ENNReal.ofReal ‖g‖ * eLpNorm (fun _ : PParabolic.Space n => (1 : ℝ)) 2 μ :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        ((Lp.aestronglyMeasurable (F' t)).congr hsection) (hsectionBound.mono fun x hx => by simpa using hx) 2
    have hμne : μ ≠ 0 := by
      intro hzero
      have hmeasure : volume D = 0 := by
        simpa [μ, PParabolic.FunctionSpaces.spatialMeasure] using congrArg
          (fun m : Measure (PParabolic.Space n) => m Set.univ) hzero
      exact (ne_of_gt hDpos) hmeasure
    have hconst : eLpNorm (fun _ : PParabolic.Space n => (1 : ℝ)) 2 μ =
        (μ Set.univ) ^ (1 / (2 : ℝ)) := by
      rw [eLpNorm_const (p := (2 : ℝ≥0∞)) (1 : ℝ) (by norm_num) hμne]
      norm_num
    have hconstMem : MemLp (fun _ : PParabolic.Space n => (1 : ℝ)) 2 μ :=
      MemLp.of_bound aestronglyMeasurable_const 1
        (Eventually.of_forall fun _ => by norm_num)
    have hright :
        ENNReal.ofReal ‖g‖ * eLpNorm (fun _ : PParabolic.Space n => (1 : ℝ)) 2 μ ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hconstMem.eLpNorm_ne_top
    have hmuniv : μ Set.univ = volume D := by simp [μ, PParabolic.FunctionSpaces.spatialMeasure]
    have hpow : (μ Set.univ).toReal = (volume D).toReal := by rw [hmuniv]
    have hsectionMem : MemLp (fun x => g (x, t)) 2 μ :=
      (memLp_congr_ae hsection).mp (Lp.memLp (F' t))
    have hfin : eLpNorm (fun x => g (x, t)) 2 μ ≠ ∞ := hsectionMem.eLpNorm_ne_top
    have hReal := ENNReal.toReal_mono hright hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _), hconst] at hReal
    rw [← ENNReal.toReal_rpow, hpow] at hReal
    simpa [mul_comm] using hReal

end Wiener
end
