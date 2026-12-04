/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Analysis.Exponent
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.FunctionSpaces.ParabolicSobolev.Graph
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Defs.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.Algebra.Support
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.SetNotationForOrder
import Mathlib.Tactic
import PParabolic.Obstacle.Shifted.MovingEndpointTruncation.LowerHelpers
import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletFiniteProjections
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle

private theorem c20RN188f_sourceTime_ae_to_evolution
    {T : ℝ} {E : Type*} [MeasurableSpace E] [MeasurableEq E]
    {f g : ℝ → E} (hf : Measurable f) (hg : Measurable g)
    (h : f =ᵐ[PParabolic.FunctionSpaces.timeMeasure T] g) :
    (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f t.val) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T]
      (fun t => g t.val) := by
  have hreal : ∀ᵐ x ∂(volume : Measure ℝ),
      x ∈ Set.Ioo (0 : ℝ) T → f x = g x := by
    exact (ae_restrict_iff' measurableSet_Ioo).mp h
  have hnull : volume {x : ℝ | ¬ (x ∈ Set.Ioo (0 : ℝ) T → f x = g x)} = 0 :=
    ae_iff.mp hreal
  have hbad : MeasurableSet {t : PParabolic.FunctionSpaces.Evolution.Time 0 T | f t.val ≠ g t.val} := by
    exact (measurableSet_eq_fun (hf.comp measurable_subtype_coe)
      (hg.comp measurable_subtype_coe)).compl
  have hsubset :
      Subtype.val '' {t : PParabolic.FunctionSpaces.Evolution.Time 0 T | f t.val ≠ g t.val} ⊆
        {x : ℝ | ¬ (x ∈ Set.Ioo (0 : ℝ) T → f x = g x)} := by
    rintro x ⟨t, ht, rfl⟩
    change ¬ (t.val ∈ Set.Ioo (0 : ℝ) T → f t.val = g t.val)
    intro hEq
    exact ht (hEq t.property)
  apply ae_iff.mpr
  rw [PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_apply 0 T _ hbad]
  exact measure_mono_null hsubset hnull


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_source_path_to_evolution {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {T : ℝ} (hT : 0 < T)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) (U : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    (hPath : (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T u : ℝ → PParabolic.FunctionSpaces.ValueLp D) =ᵐ[
        PParabolic.FunctionSpaces.timeMeasure T] fun r =>
          if hr : r ∈ Set.Ioo 0 T then
            U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨r, hr⟩) else 0) :
    (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] fun t => U.interior t := by
  let _ : MeasurableSpace (PParabolic.FunctionSpaces.ValueLp D) := borel _
  let _ : BorelSpace (PParabolic.FunctionSpaces.ValueLp D) := ⟨rfl⟩
  let _ : TopologicalSpace.SeparableSpace (PParabolic.FunctionSpaces.ValueLp D) :=
    PParabolic.FunctionSpaces.Internal.separableSpace_valueLp D
  let κ : ℝ → PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T := fun r =>
    ⟨min T (max 0 r), le_min hT.le (le_max_left 0 r), min_le_left _ _⟩
  have hκcontinuous : Continuous κ :=
    (continuous_const.min (continuous_const.max continuous_id)).subtype_mk
      (fun r => ⟨le_min hT.le (le_max_left 0 r), min_le_left _ _⟩)
  let g : ℝ → PParabolic.FunctionSpaces.ValueLp D := fun r =>
    if hr : r ∈ Set.Ioo 0 T then U (κ r) else 0
  have hg : Measurable g := by
    exact Measurable.ite measurableSet_Ioo
      (U.continuous.comp hκcontinuous).measurable measurable_const
  have hκtime (t : PParabolic.FunctionSpaces.Evolution.Time 0 T) : κ t.val = PParabolic.FunctionSpaces.Evolution.Time.toClosed t := by
    apply Subtype.ext
    change min T (max 0 t.val) = t.val
    rw [max_eq_right t.property.1.le, min_eq_right t.property.2.le]
  have hsource : (fun r : ℝ => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 r)) =ᵐ[
      PParabolic.FunctionSpaces.timeMeasure T] g := by
    filter_upwards [PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_ae p hD T u, hPath] with r hinc hpath
    by_cases hr : r ∈ Set.Ioo 0 T
    · have hpath' : (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T u : ℝ → PParabolic.FunctionSpaces.ValueLp D) r =
          U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨r, hr⟩) := by
        simpa only [dif_pos hr] using hpath
      have hκr : κ r = PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨r, hr⟩ := by
        apply Subtype.ext
        change min T (max 0 r) = r
        rw [max_eq_right hr.1.le, min_eq_right hr.2.le]
      calc
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 r) =
            (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T u : ℝ → PParabolic.FunctionSpaces.ValueLp D) r := hinc.symm
        _ = U (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨r, hr⟩) := hpath'
        _ = g r := by simp only [g, dif_pos hr, hκr]
    · have hpath' : (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T u : ℝ → PParabolic.FunctionSpaces.ValueLp D) r = 0 := by
        simpa only [dif_neg hr] using hpath
      calc
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 r) =
            (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T u : ℝ → PParabolic.FunctionSpaces.ValueLp D) r := hinc.symm
        _ = 0 := hpath'
        _ = g r := by simp only [g, dif_neg hr]
  have hfm : Measurable (fun r : ℝ =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 r)) := by
    exact ((PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD).continuous.comp_stronglyMeasurable
      (Lp.stronglyMeasurable u)).measurable
  have hevolution := Wiener.Resolutivity.Obstacle.c20RN188f_sourceTime_ae_to_evolution hfm hg hsource
  filter_upwards [hevolution] with t ht
  have hgtime : g t.val = U.interior t := by
    change (if ht : t.val ∈ Set.Ioo 0 T then U (κ t.val) else 0) = _
    rw [dif_pos t.property, hκtime t]
    rfl
  exact ht.trans hgtime


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C20_source_weak_to_evolution {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {T : ℝ}
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) (G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T)
    (hweakSource : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 T →
      (∫ r : ℝ, G.1 r v * φ r ∂PParabolic.FunctionSpaces.timeMeasure T) =
        -(∫ r : ℝ,
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T u r)
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ r ∂PParabolic.FunctionSpaces.timeMeasure T)) :
    ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, G.1 t.val v * φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
  intro v φ hφ hφc hφs
  have hpair : (fun r : ℝ =>
      inner ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T u r)
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ r) =ᵐ[PParabolic.FunctionSpaces.timeMeasure T]
      fun r => inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 r))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ r := by
    filter_upwards [PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_ae p hD T u] with r hr
    exact congrArg (fun z : PParabolic.FunctionSpaces.ValueLp D =>
      inner ℝ z (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ r) hr
  have hsource := hweakSource v φ hφ hφc hφs
  have hsource' : (∫ r : ℝ, G.1 r v * φ r ∂PParabolic.FunctionSpaces.timeMeasure T) =
      -(∫ r : ℝ, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 r))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ r ∂PParabolic.FunctionSpaces.timeMeasure T) := by
    have hpairInt :
        (∫ r : ℝ, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD T u r)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ r ∂PParabolic.FunctionSpaces.timeMeasure T) =
        (∫ r : ℝ, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 r))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ r ∂PParabolic.FunctionSpaces.timeMeasure T) :=
      integral_congr_ae hpair
    exact hsource.trans (congrArg Neg.neg hpairInt)
  calc
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, G.1 t.val v * φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
      ∫ r : ℝ, G.1 r v * φ r ∂PParabolic.FunctionSpaces.timeMeasure T := by
        symm
        calc
          ∫ r : ℝ, G.1 r v * φ r ∂PParabolic.FunctionSpaces.timeMeasure T =
            ∫ r in Set.Ioo (0 : ℝ) T, G.1 r v * φ r := rfl
          _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, G.1 t.val v * φ t.val
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
                symm
                exact integral_subtype_comap measurableSet_Ioo
                  (fun r : ℝ => G.1 r v * φ r)
    _ = -(∫ r : ℝ, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 r))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ r ∂PParabolic.FunctionSpaces.timeMeasure T) := hsource'
    _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
          congr 1
          calc
            (∫ r : ℝ, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 r))
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ r ∂PParabolic.FunctionSpaces.timeMeasure T) =
                ∫ r in Set.Ioo (0 : ℝ) T,
                  inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 r))
                    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ r := rfl
            _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
                inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val))
                  (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
                ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
                  symm
                  exact integral_subtype_comap measurableSet_Ioo
                    (fun r : ℝ => inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 r))
                      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ r)


end Wiener.Resolutivity.Obstacle
end
