/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Actual time-cell averages of the original evolution reaction. -/
module
import Mathlib.MeasureTheory.Integral.Prod
public import PParabolic.Equation.Evolution.Equation
import Mathlib.Topology.Instances.Real.Lemmas
public import PParabolic.FunctionSpaces.TimeDependent.TimeSliceMeasure
import PParabolic.Equation.Operator.Reaction.ScalarPrimitive


/-! The time-cell average records the reaction term on each interval of a partition.-/

@[expose] public section
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Evolution

/-- Literal source cell average; no modification of the reaction is selected. -/
def _root_.PParabolic.Equation.Internal.Evolution.cellReaction {n : ℕ} {b T : ℝ} (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T)
    (g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ) (x : PParabolic.Space n) (z : ℝ) : ℝ :=
  (∫ τ, g x τ z ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) / (t.val - s.val)

/-- Countable section measurability plus pointwise continuity gives every section,
on the same time full-measure set.-/
theorem _root_.PParabolic.Equation.Internal.Evolution.aestronglyMeasurable_all_scalar_of_rat {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ → ℝ)
    (hm : ∀ q : ℚ, AEStronglyMeasurable (fun a => f a q) μ)
    (hc : ∀ᵐ a ∂μ, Continuous (f a)) :
    ∀ z : ℝ, AEStronglyMeasurable (fun a => f a z) μ := by
  intro z
  obtain ⟨q, _, _, hq⟩ := Real.exists_seq_rat_strictMono_tendsto z
  apply aestronglyMeasurable_of_tendsto_ae atTop (fun k => hm (q k))
  filter_upwards [hc] with a ha
  exact ha.continuousAt.tendsto.comp hq

/-- Local averaging preserves the scalar conditions. Measurability is required
only on rational sections and is derived for every real section in the proof.-/
theorem _root_.PParabolic.Equation.Internal.Evolution.integral_div_scalar_conditions {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (h : ℝ) (hh : 0 < h)
    (hμ : μ.real univ = h) (M : ℝ) (f : α → ℝ → ℝ)
    (hm : ∀ q : ℚ, AEStronglyMeasurable (fun a => f a q) μ)
    (hc : ∀ᵐ a ∂μ, Continuous (f a) ∧ (∀ z : ℝ, |f a z| ≤ M) ∧ Antitone (f a)) :
    Continuous (fun z => (∫ a, f a z ∂μ) / h) ∧
      (∀ z : ℝ, |(∫ a, f a z ∂μ) / h| ≤ M) ∧
      Antitone (fun z => (∫ a, f a z ∂μ) / h) := by
  have hm' := PParabolic.Equation.Internal.Evolution.aestronglyMeasurable_all_scalar_of_rat μ f hm (hc.mono fun _ ha => ha.1)
  have hb (z : ℝ) : ∀ᵐ a ∂μ, ‖f a z‖ ≤ M :=
    hc.mono fun _ ha => by simpa only [Real.norm_eq_abs] using ha.2.1 z
  have hi (z : ℝ) : Integrable (fun a => f a z) μ :=
    (integrable_const M).mono' (hm' z) (hb z)
  refine ⟨?_, ?_, ?_⟩
  · exact (continuous_of_dominated hm' hb (integrable_const M)
      (hc.mono fun _ ha => ha.1)).div_const h
  · intro z
    rw [abs_div, abs_of_pos hh]
    apply (div_le_iff₀ hh).mpr
    simpa only [Real.norm_eq_abs, hμ] using norm_integral_le_of_norm_le_const (hb z)
  · intro z w hzw
    apply div_le_div_of_nonneg_right _ hh.le
    exact integral_mono_ae (hi w) (hi z) (hc.mono fun _ ha => ha.2.2 hzw)

/-- A positive source cell has positive finite measure. -/
private theorem timeSliceMeasure_univ_pos {b T : ℝ} (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T)
    (hst : s.val < t.val) :
    0 < PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t univ ∧ PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t univ < ⊤ := by
  rw [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure, Measure.restrict_apply_univ, PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_timeSlice]
  exact ⟨ENNReal.ofReal_pos.mpr (sub_pos.mpr hst), ENNReal.ofReal_lt_top⟩

/-- The actual cell integral has completed-measurable spatial scalar sections. -/
private theorem cellReaction_nullMeasurable {n : ℕ} {D : Set (PParabolic.Space n)} {b T M : ℝ}
    {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ}
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g)
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (z : ℝ) :
    NullMeasurable (fun x => PParabolic.Equation.Internal.Evolution.cellReaction s t g x z) (PParabolic.FunctionSpaces.spatialMeasure D) := by
  have : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
    dsimp [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]; infer_instance
  have hle : (PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ≤
      PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T :=
    Measure.prod_mono le_rfl Measure.restrict_le_self
  have hm := (hg.1.aestronglyMeasurable_section z).mono_measure hle
  exact (hm.integral_prod_right'.aemeasurable.div_const (t.val - s.val)).nullMeasurable

/-- Properties of the original reaction average on a positive-length source cell.
All scalar properties hold on one common spatial full-measure set; neither
integrability nor a modified measurable reaction is an input.-/
theorem _root_.PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.cellReaction {n : ℕ} {D : Set (PParabolic.Space n)}
    {b T M : ℝ} {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ}
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g)
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val) :
    PParabolic.Equation.IsBoundedNonincreasingReaction D M (PParabolic.Equation.Internal.Evolution.cellReaction s t g) := by
  let μ := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t
  have : IsFiniteMeasure μ := by dsimp [μ, PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]; infer_instance
  have hle : (PParabolic.FunctionSpaces.spatialMeasure D).prod μ ≤ PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T :=
    Measure.prod_mono le_rfl Measure.restrict_le_self
  have hc : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ∀ᵐ τ ∂μ,
      Continuous (g x τ) ∧ (∀ z : ℝ, |g x τ z| ≤ M) ∧ Antitone (g x τ) :=
    ae_ae_of_ae_prod ((PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.ae_scalar_conditions (hg := hg)).filter_mono (ae_mono hle))
  have hm : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ∀ q : ℚ,
      AEStronglyMeasurable (fun τ => g x τ q) μ := by
    apply ae_all_iff.mpr
    intro q
    exact ((hg.1.aestronglyMeasurable_section (q : ℝ)).mono_measure hle).prodMk_left
  have hall : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      Continuous (PParabolic.Equation.Internal.Evolution.cellReaction s t g x) ∧
      (∀ z : ℝ, |PParabolic.Equation.Internal.Evolution.cellReaction s t g x z| ≤ M) ∧
      Antitone (PParabolic.Equation.Internal.Evolution.cellReaction s t g x) := by
    filter_upwards [hc, hm] with x hx hmx
    exact PParabolic.Equation.Internal.Evolution.integral_div_scalar_conditions μ (t.val - s.val) (sub_pos.mpr hst)
      (PParabolic.FunctionSpaces.Internal.Evolution.timeSliceMeasure_real_univ s t hst.le) M (g x) hmx hx
  exact ⟨⟨Wiener.Evolution.cellReaction_nullMeasurable hg s t, hall.mono fun _ hx => hx.1⟩,
    hall.mono fun _ hx => hx.2⟩

end Wiener.Evolution
end


set_option linter.style.haveILetI false
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PParabolic.Equation.Internal.Evolution
open PParabolic.FunctionSpaces.Evolution

/-- (manuscript, `supp:lem:cell-averages`): Choose one measurable spatial full set
whose time sections work simultaneously for every scalar, using the supplied
product-measurable full set and its reaction agreement.
-/
theorem exists_ae_reaction_sections_of_prod_full
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {b T : ℝ}
    (g gtilde : X × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ)
    (M : ℝ) (E : Set (X × PParabolic.FunctionSpaces.Evolution.Time b T))
    (hE : MeasurableSet E)
    (hnull : (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) Eᶜ = 0)
    (heq : ∀ y ∈ E, ∀ r, gtilde y r = g y r ∧ |g y r| ≤ M) :
    ∃ D0 : Set X, MeasurableSet D0 ∧ μ D0ᶜ = 0 ∧
      ∀ x ∈ D0,
        PParabolic.FunctionSpaces.Evolution.timeMeasure b T
            {t | (x, t) ∉ E} = 0 ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          ∀ r, gtilde (x, t) r = g (x, t) r := by
  let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let sectionMass : X → ℝ≥0∞ := fun x => ν {t | (x, t) ∉ E}
  let D0 : Set X := sectionMass ⁻¹' {0}
  have hsectionMassMeas : Measurable sectionMass := by
    change Measurable (fun x => ν (Prod.mk x ⁻¹' Eᶜ))
    exact measurable_measure_prodMk_left (ν := ν) hE.compl
  have hD0meas : MeasurableSet D0 := by
    change MeasurableSet (sectionMass ⁻¹' ({0} : Set ℝ≥0∞))
    exact hsectionMassMeas (measurableSet_singleton 0)
  have hsections : sectionMass =ᵐ[μ] 0 := by
    change (fun x => ν (Prod.mk x ⁻¹' Eᶜ)) =ᵐ[μ] 0
    exact (Measure.measure_prod_null hE.compl).mp hnull
  have hD0full : μ D0ᶜ = 0 := by
    have hD0ae : ∀ᵐ x ∂μ, x ∈ D0 := by
      filter_upwards [hsections] with x hx
      exact hx
    change μ {x | x ∉ D0} = 0
    exact ae_iff.mp hD0ae
  refine ⟨D0, hD0meas, hD0full, ?_⟩
  intro x hx
  have hbad : ν {t | (x, t) ∉ E} = 0 := by
    change sectionMass x = 0
    exact hx
  constructor
  · exact hbad
  · have htime : ∀ᵐ t ∂ν, (x, t) ∈ E := by
      exact ae_iff.mpr hbad
    filter_upwards [htime] with t ht
    intro r
    exact (heq (x, t) ht r).1

/-- (manuscript, `supp:lem:cell-averages`): On every positive cell, the repaired
reaction average is jointly measurable, continuous and antitone, with the global
repaired bound and the sharper bound on the common set.
-/
theorem measurable_antitone_cellAverage
    {X : Type*} [MeasurableSpace X]
    {b T : ℝ}
    (g gtilde : X × Time b T → ℝ → ℝ) (M : ℝ) (E : Set (X × Time b T))
    (heq : ∀ y ∈ E, ∀ r, gtilde y r = g y r ∧ |g y r| ≤ M)
    (hjoint : Measurable (fun yr : (X × Time b T) × ℝ => gtilde yr.1 yr.2))
    (hscalar : ∀ y, Continuous (gtilde y) ∧ Antitone (gtilde y) ∧
      ∀ r, |gtilde y r| ≤ max M 0)
    (D0 : Set X)
    (hD0 : ∀ x ∈ D0,
      timeMeasure b T {t | (x, t) ∉ E} = 0 ∧
      (∀ᵐ t ∂timeMeasure b T, ∀ r, gtilde (x, t) r = g (x, t) r)) :
    ∀ s t : ClosedTime b T, s.val < t.val →
      let avg := fun x r =>
        (∫ τ, gtilde (x, τ) r ∂timeSliceMeasure s t) / (t.val - s.val)
      Measurable (fun xr : X × ℝ => avg xr.1 xr.2) ∧
      (∀ x, Continuous (avg x) ∧ Antitone (avg x) ∧
        ∀ r, |avg x r| ≤ max M 0) ∧
      (∀ x ∈ D0, ∀ r, |avg x r| ≤ M) := by
  intro s t hst
  dsimp only
  let ν : Measure (Time b T) := timeSliceMeasure s t
  let length : ℝ := t.val - s.val
  have hlength : 0 < length := sub_pos.mpr hst
  have hνreal : ν.real Set.univ = length := by
    dsimp [ν, length]
    exact PParabolic.FunctionSpaces.Internal.Evolution.timeSliceMeasure_real_univ s t hst.le
  --The cell measure is a restriction of the finite source-time measure.
  letI : IsFiniteMeasure ν := by
    dsimp [ν, PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]
    infer_instance
  have hνle : ν ≤ timeMeasure b T := by
    dsimp [ν, PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]
    exact Measure.restrict_le_self

  let avg : X → ℝ → ℝ := fun x r =>
    (∫ τ, gtilde (x, τ) r ∂ν) / length

  have hcoord : Measurable
      (fun z : (X × ℝ) × Time b T => ((z.1.1, z.2), z.1.2)) := by
    exact ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)
  have hprodMeas : Measurable
      (fun z : (X × ℝ) × Time b T => gtilde (z.1.1, z.2) z.1.2) :=
    hjoint.comp hcoord
  have havgMeas : Measurable (fun xr : X × ℝ => avg xr.1 xr.2) := by
    dsimp [avg]
    exact (hprodMeas.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable.div_const length

  have hmeasSection (x : X) (q : ℚ) :
      AEStronglyMeasurable (fun τ : Time b T => gtilde (x, τ) q) ν := by
    have hcoord : Measurable (fun τ : Time b T => ((x, τ), (q : ℝ))) := by
      exact (measurable_const.prodMk measurable_id).prodMk measurable_const
    exact (hjoint.comp hcoord).aestronglyMeasurable

  have hglobal (x : X) :
      Continuous (avg x) ∧ (∀ r, |avg x r| ≤ max M 0) ∧ Antitone (avg x) := by
    dsimp [avg]
    apply PParabolic.Equation.Internal.Evolution.integral_div_scalar_conditions
      ν length hlength hνreal (max M 0) (fun τ r => gtilde (x, τ) r)
    · exact hmeasSection x
    · filter_upwards with τ
      exact ⟨(hscalar (x, τ)).1,
        (fun r => (hscalar (x, τ)).2.2 r), (hscalar (x, τ)).2.1⟩

  have hsharpBound (x : X) (hx : x ∈ D0) :
      ∀ᵐ τ ∂ν, ∀ r, |gtilde (x, τ) r| ≤ M := by
    have hsection := hD0 x hx
    have hgood : ∀ᵐ τ ∂timeMeasure b T, (x, τ) ∈ E :=
      ae_iff.mpr hsection.1
    have hbound : ∀ᵐ τ ∂timeMeasure b T, ∀ r, |gtilde (x, τ) r| ≤ M := by
      filter_upwards [hgood, hsection.2] with τ hτ hτeq
      intro r
      rw [hτeq r]
      exact (heq (x, τ) hτ r).2
    exact hbound.filter_mono (ae_mono hνle)

  have hsharp (x : X) (hx : x ∈ D0) : ∀ r, |avg x r| ≤ M := by
    dsimp [avg]
    have hc : ∀ᵐ τ ∂ν,
        Continuous (gtilde (x, τ)) ∧
          (∀ r, |gtilde (x, τ) r| ≤ M) ∧ Antitone (gtilde (x, τ)) := by
      filter_upwards [hsharpBound x hx] with τ hτ
      exact ⟨(hscalar (x, τ)).1, hτ, (hscalar (x, τ)).2.1⟩
    have hconditions :=
      PParabolic.Equation.Internal.Evolution.integral_div_scalar_conditions
        ν length hlength hνreal M (fun τ r => gtilde (x, τ) r)
        (hmeasSection x) hc
    exact hconditions.2.1

  refine ⟨havgMeas, ?_, ?_⟩
  · intro x
    exact ⟨(hglobal x).1, (hglobal x).2.2, (hglobal x).2.1⟩
  · intro x hx r
    exact hsharp x hx r

/-- (manuscript, `supp:lem:cell-averages`): Signed Fubini for the repaired time-cell
average identifies it with the original primitive on the single supplied full
spatial set.
-/
theorem scalarPrimitive_cellAverage_eq
    {X : Type*} [MeasurableSpace X]
    {b T : ℝ}
    (g gtilde : X × Time b T → ℝ → ℝ) (M : ℝ) (E : Set (X × Time b T))
    (heq : ∀ y ∈ E, ∀ r, gtilde y r = g y r ∧ |g y r| ≤ M)
    (hjoint : Measurable (fun yr : (X × Time b T) × ℝ => gtilde yr.1 yr.2))
    (hscalar : ∀ y, Continuous (gtilde y) ∧ Antitone (gtilde y) ∧
      ∀ r, |gtilde y r| ≤ max M 0)
    (D0 : Set X)
    (hD0 : ∀ x ∈ D0,
      timeMeasure b T {t | (x, t) ∉ E} = 0 ∧
      (∀ᵐ t ∂timeMeasure b T, ∀ r, gtilde (x, t) r = g (x, t) r)) :
    ∀ s t : ClosedTime b T, s.val < t.val →
      let avg := fun x r =>
        (∫ τ, gtilde (x, τ) r ∂timeSliceMeasure s t) / (t.val - s.val)
      (∀ x q, (∫ r in (0 : ℝ)..q, avg x r) =
        (∫ τ, (∫ r in (0 : ℝ)..q, gtilde (x, τ) r) ∂timeSliceMeasure s t) /
          (t.val - s.val)) ∧
      (∀ x ∈ D0, ∀ q, (∫ r in (0 : ℝ)..q, avg x r) =
        (∫ τ, (∫ r in (0 : ℝ)..q, g (x, τ) r) ∂timeSliceMeasure s t) /
          (t.val - s.val)) := by
  intro s t hst
  dsimp only
  let ν : Measure (Time b T) := timeSliceMeasure s t
  let length : ℝ := t.val - s.val
  let avg : X → ℝ → ℝ := fun x r =>
    (∫ τ, gtilde (x, τ) r ∂ν) / length
  have hlength : 0 < length := sub_pos.mpr hst
  have hνfinite : IsFiniteMeasure ν := by
    dsimp [ν, PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]
    infer_instance
  let unitMeasure : Measure ℝ := volume.restrict (Set.uIoc (0 : ℝ) 1)
  letI : IsFiniteMeasure unitMeasure := by
    dsimp [unitMeasure]
    apply isFiniteMeasure_restrict.mpr
    exact (measure_mono uIoc_subset_uIcc).trans_lt isCompact_uIcc.measure_lt_top |>.ne
  letI : IsFiniteMeasure ν := hνfinite
  have hνle : ν ≤ timeMeasure b T := by
    dsimp [ν, PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]
    exact Measure.restrict_le_self
  have hscalarAverage :=
    PParabolic.Equation.Internal.Evolution.measurable_antitone_cellAverage g gtilde M E heq hjoint hscalar D0 hD0 s t hst
  have haverageContinuous (x : X) : Continuous (avg x) := by
    simpa [avg, length, ν] using (hscalarAverage.2.1 x).1

  have hprimitiveAverage (x : X) (q : ℝ) :
      (∫ r in (0 : ℝ)..q, avg x r) =
        (∫ τ, (∫ r in (0 : ℝ)..q, gtilde (x, τ) r) ∂ν) / length := by
    let G : ℝ → ℝ := fun θ => ∫ τ, gtilde (x, τ) (θ * q) ∂ν
    have hGavg (θ : ℝ) : G θ = length * avg x (θ * q) := by
      change (∫ τ, gtilde (x, τ) (θ * q) ∂ν) =
        length * ((∫ τ, gtilde (x, τ) (θ * q) ∂ν) / length)
      calc
        (∫ τ, gtilde (x, τ) (θ * q) ∂ν) =
            ((∫ τ, gtilde (x, τ) (θ * q) ∂ν) / length) * length :=
          (div_mul_cancel₀ _ (ne_of_gt hlength)).symm
        _ = length * ((∫ τ, gtilde (x, τ) (θ * q) ∂ν) / length) := by ring
    have hGcontinuous : Continuous G := by
      have hcomp : Continuous (fun θ : ℝ => avg x (θ * q)) :=
        (haverageContinuous x).comp (continuous_id.mul_const q)
      have hGfun : G = fun θ : ℝ => length * avg x (θ * q) := funext hGavg
      rw [hGfun]
      exact continuous_const.mul hcomp
    have hGinterval : IntervalIntegrable G volume 0 1 := hGcontinuous.intervalIntegrable 0 1
    have hunitAverage :
        (∫ θ in (0 : ℝ)..1, avg x (θ * q)) =
          (∫ τ, (∫ θ in (0 : ℝ)..1, gtilde (x, τ) (θ * q)) ∂ν) / length := by
      calc
        (∫ θ in (0 : ℝ)..1, avg x (θ * q)) =
            ∫ θ in (0 : ℝ)..1, G θ / length := by
          rfl
        _ = (∫ θ in (0 : ℝ)..1, G θ) / length := by
          calc
            (∫ θ in (0 : ℝ)..1, G θ / length) =
                ∫ θ in (0 : ℝ)..1, length⁻¹ • G θ := by
              congr 1
              funext θ
              simp [div_eq_mul_inv, smul_eq_mul, mul_comm]
            _ = length⁻¹ • (∫ θ in (0 : ℝ)..1, G θ) := hGinterval.integral_smul _
            _ = (∫ θ in (0 : ℝ)..1, G θ) / length := by
              simp [div_eq_mul_inv, smul_eq_mul, mul_comm]
        _ = (∫ τ, (∫ θ in (0 : ℝ)..1, gtilde (x, τ) (θ * q)) ∂ν) / length := by
          congr 1
          let f : ℝ → Time b T → ℝ := fun θ τ => gtilde (x, τ) (θ * q)
          have hcoord : Measurable (fun z : ℝ × Time b T => ((x, z.2), z.1 * q)) := by
            exact (measurable_const.prodMk measurable_snd).prodMk (measurable_fst.mul_const q)
          have hfmeas : Measurable (fun z : ℝ × Time b T => gtilde (x, z.2) (z.1 * q)) :=
            hjoint.comp hcoord
          have hfbdd : ∀ z : ℝ × Time b T,
            ‖Function.uncurry f z‖ ≤ max M 0 := by
            intro z
            change ‖gtilde (x, z.2) (z.1 * q)‖ ≤ max M 0
            simpa only [Real.norm_eq_abs] using
              (hscalar (x, z.2)).2.2 (z.1 * q)
          have hfint : Integrable (Function.uncurry f) (unitMeasure.prod ν) := by
            apply (integrable_const (max M 0)).mono'
            · exact hfmeas.aestronglyMeasurable
            · filter_upwards with z
              simpa only [Function.uncurry, f, Real.norm_eq_abs,
                abs_of_nonneg (le_max_right M 0)] using hfbdd z
          have hswap := intervalIntegral_integral_swap hfint
          simpa only [f, G] using hswap

    calc
      (∫ r in (0 : ℝ)..q, avg x r) =
          q * (∫ θ in (0 : ℝ)..1, avg x (θ * q)) := by
        simpa only [PParabolic.Equation.Internal.scalarPrimitive] using
          (PParabolic.Equation.Internal.scalarPrimitive_eq_mul_integral_unit (avg x) q)
      _ = q * ((∫ τ, (∫ θ in (0 : ℝ)..1, gtilde (x, τ) (θ * q)) ∂ν) / length) :=
        congrArg (fun z : ℝ => q * z) hunitAverage
      _ = (∫ τ, q * (∫ θ in (0 : ℝ)..1, gtilde (x, τ) (θ * q)) ∂ν) / length := by
        rw [integral_const_mul]
        ring
      _ = (∫ τ, (∫ r in (0 : ℝ)..q, gtilde (x, τ) r) ∂ν) / length := by
        congr 1
        apply MeasureTheory.integral_congr_ae
        filter_upwards with τ
        have hprimitive :=
          PParabolic.Equation.Internal.scalarPrimitive_eq_mul_integral_unit
            (fun r => gtilde (x, τ) r) q
        simpa only [PParabolic.Equation.Internal.scalarPrimitive] using hprimitive.symm

  constructor
  · intro x' q'
    simpa [avg, length, ν] using hprimitiveAverage (x := x') (q := q')
  · intro x' hx q'
    have hsection := hD0 x' hx
    have hprimitiveAE : ∀ᵐ τ ∂ν,
        (∫ r in (0 : ℝ)..q', gtilde (x', τ) r) =
          (∫ r in (0 : ℝ)..q', g (x', τ) r) := by
      have hEq : ∀ᵐ τ ∂ν, ∀ r, gtilde (x', τ) r = g (x', τ) r :=
        hsection.2.filter_mono (ae_mono hνle)
      filter_upwards [hEq] with τ hτ
      have hfun : (fun r : ℝ => gtilde (x', τ) r) = fun r => g (x', τ) r := funext hτ
      rw [hfun]
    calc
      (∫ r in (0 : ℝ)..q', avg x' r) =
          (∫ τ, (∫ r in (0 : ℝ)..q', gtilde (x', τ) r) ∂ν) / length := by
        simpa [avg, length, ν] using hprimitiveAverage (x := x') (q := q')
      _ = (∫ τ, (∫ r in (0 : ℝ)..q', g (x', τ) r) ∂ν) / length := by
        congr 1
        exact MeasureTheory.integral_congr_ae hprimitiveAE

end PParabolic.Equation.Internal.Evolution
end
