/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- The endpoint-energy estimate applies the moving-truncation energy result to
the original source path and its specified continuous representative. -/
module
public import PParabolic.Obstacle.Shifted.MovingTruncationSpatial
public import PParabolic.Regularity.LocalEnergy.Nonlinear.Spatial.LocalizedChainRuleWeights

import PParabolic.Obstacle.Shifted.MovingTruncationEnergy
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny

import PParabolic.Analysis.Euclidean
import PParabolic.Analysis.Exponent
import PParabolic.FunctionSpaces.Sobolev.Energy.Space
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.FunctionSpaces.ParabolicSobolev.SourceGraph
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


/-! Time-dependent boundary truncation. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace Wiener.Resolutivity.Obstacle


private theorem c191_weakW_source
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) {T : ℝ}
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) (G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T)
    (hweakW : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, G.1 t.val v * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) :
    ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 T →
      (∫ t : ℝ, G.1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure T) =
        -(∫ t : ℝ, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure T) := by
  intro v φ hφ hφcompact hφsupport
  have htime := hweakW v φ hφ hφcompact hφsupport
  calc
    (∫ t : ℝ, G.1 t v * φ t ∂PParabolic.FunctionSpaces.timeMeasure T) =
        ∫ t in Ioo (0 : ℝ) T, G.1 t v * φ t := rfl
    _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, G.1 t.val v * φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
          symm
          exact integral_subtype_comap measurableSet_Ioo
            (fun t : ℝ => G.1 t v * φ t)
    _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := htime
    _ = -(∫ t : ℝ,
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t
            ∂PParabolic.FunctionSpaces.timeMeasure T) := by
          congr 1
          exact integral_subtype_comap measurableSet_Ioo
            (fun t : ℝ => inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t))
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t)

private theorem c191_weakC
    {T : ℝ} (ρ : PParabolic.Regularity.Internal.Evolution.IntervalW1Infinity 0 T) :
    ∀ (v : ℝ) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        ((ρ.weakDeriv t) • (ContinuousLinearMap.id ℝ ℝ)) v * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          inner ℝ (ρ.toFun t) v * deriv φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
  intro v φ hφ hφcompact hφsupport
  have hρ := ρ.weak_identity φ hφ hφcompact hφsupport
  have hρ' : (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, ρ.weakDeriv t * φ t.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        ρ.toFun t * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
    linarith
  calc
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        ((ρ.weakDeriv t) • (ContinuousLinearMap.id ℝ ℝ)) v * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          (ρ.weakDeriv t * φ t.val) * v ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
            apply integral_congr_ae
            filter_upwards [] with t
            change (ρ.weakDeriv t * v) * φ t.val =
              (ρ.weakDeriv t * φ t.val) * v
            ring
    _ = (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          ρ.weakDeriv t * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) * v := by
            rw [integral_mul_const]
    _ = -((∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          ρ.toFun t * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) * v) := by
            rw [hρ']
            ring
    _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          (ρ.toFun t * deriv φ t.val) * v ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
            congr 1
            symm
            rw [integral_mul_const]
    _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          inner ℝ (ρ.toFun t) v * deriv φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
            congr 1
            apply integral_congr_ae
            filter_upwards [] with t
            rw [Real.inner_apply]
            ring

private theorem c191_continuousPath_eq
    {n : ℕ} {D : Set (PParabolic.Space n)} {T : ℝ} (hT : 0 < T)
    (Uprod U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, PParabolic.FunctionSpaces.ValueLp D))
    (hUae : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => Uprod (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, Uprod t = U t := by
  let κ : ℝ → PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T := fun x =>
    ⟨min T (max 0 x), le_min hT.le (le_max_left 0 x), min_le_left _ _⟩
  have hκcontinuous : Continuous κ :=
    (continuous_const.min (continuous_const.max continuous_id)).subtype_mk
      (fun x => ⟨le_min hT.le (le_max_left 0 x), min_le_left _ _⟩)
  have hκtime (t : PParabolic.FunctionSpaces.Evolution.Time 0 T) : κ t.val = PParabolic.FunctionSpaces.Evolution.Time.toClosed t := by
    apply Subtype.ext
    simp [κ, min_eq_right t.property.2.le, max_eq_right t.property.1.le]
  let f : ℝ → PParabolic.FunctionSpaces.ValueLp D := fun x => Uprod (κ x)
  let g : ℝ → PParabolic.FunctionSpaces.ValueLp D := fun x => U (κ x)
  have hf : Continuous f := Uprod.continuous.comp hκcontinuous
  have hg : Continuous g := U.continuous.comp hκcontinuous
  have hEqMeasurable : MeasurableSet {x : ℝ | f x = g x} :=
    (isClosed_eq hf hg).measurableSet
  have hmap : Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) = PParabolic.FunctionSpaces.timeMeasure T := by
    change Measure.map (Subtype.val : Set.Ioo (0 : ℝ) T → ℝ)
      (volume.comap (Subtype.val : Set.Ioo (0 : ℝ) T → ℝ)) =
        volume.restrict (Ioo 0 T)
    exact map_comap_subtype_coe measurableSet_Ioo volume
  have hmapAE : (∀ᵐ x ∂Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T), f x = g x) := by
    rw [MeasureTheory.ae_map_iff measurable_subtype_coe.aemeasurable hEqMeasurable]
    filter_upwards [hUae] with t ht
    simpa [f, g, hκtime t] using ht
  have hUaeReal : f =ᵐ[PParabolic.FunctionSpaces.timeMeasure T] g := by
    rw [← hmap]
    exact hmapAE
  have hEqOn : EqOn f g (Ioo 0 T) :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq hUaeReal isOpen_Ioo
      hf.continuousOn hg.continuousOn
  have hEqOnClosed : EqOn f g (Icc 0 T) :=
    hEqOn.of_subset_closure
      (hf.continuousOn.mono (subset_univ _))
      (hg.continuousOn.mono (subset_univ _))
      Ioo_subset_Icc_self
      (by rw [closure_Ioo (a := (0 : ℝ)) (b := T) (by linarith)])
  intro t
  have ht : f t.val = g t.val := hEqOnClosed t.property
  have hκt : κ t.val = t := by
    apply Subtype.ext
    simp [κ, min_eq_right t.property.2, max_eq_right t.property.1]
  simpa [f, g, hκt] using ht

private theorem c191_energyData
    {n : ℕ} {p : PParabolic.Exponent} (hn : 1 ≤ n) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {T : ℝ} (hT : 0 < T)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) (G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T)
    (hweakW : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, G.1 t.val v * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (ρ : PParabolic.Regularity.Internal.Evolution.IntervalW1Infinity 0 T)
    (C : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ℝ))
    (hCAE : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => ρ.toFun t) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] fun t => C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (hCnonneg : ∀ t, 0 ≤ C t) :
    ∃ one : PParabolic.FunctionSpaces.ValueLp D,
      ((one : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => (1 : ℝ))) ∧
    ∃ Uprod : PParabolic.FunctionSpaces.Evolution.HPath D 0 T,
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] (fun t => Uprod (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
    ∃ zprod : ℝ → PParabolic.MixedGraph p hD,
      zprod = PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u ∧
    ∃ E : ℝ → ℝ,
      AbsolutelyContinuousOnInterval E 0 T ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T,
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy (-C t • one - Uprod t) 0 = E t.val) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
        E t.val - E s.val =
          ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 T,
            (-G.1 τ.val - ρ.weakDeriv τ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD one)
              (zprod τ.val) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
  have hprovider := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceMovingTruncationEnergy_node_from_source hn hD hDb hT u G
    (c191_weakW_source p hD u G hweakW)
    (ρ.memLp_value.mono_exponent le_top)
    (ρ.memLp_weakDeriv.mono_exponent le_top)
    (c191_weakC ρ) hCAE hCnonneg
  rcases hprovider with ⟨hcore, _, _, _⟩
  rcases hcore with ⟨one, hone, hrest⟩
  rcases hrest with ⟨Uprod, hUprod, hrest⟩
  rcases hrest with ⟨_, _, hrest⟩
  rcases hrest with ⟨zprod, hzprod, hrest⟩
  rcases hrest with ⟨_, _, _, htail⟩
  rcases htail with ⟨_, _, _, _, E, hEac, hEeq, hEendpoint, _, _, _⟩
  exact ⟨one, hone, Uprod, hUprod, zprod, hzprod,
    E, hEac, hEeq, hEendpoint⟩

/-- The literal constant-one element of the source Hilbert space. -/
public def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One {n : ℕ} {D : Set (PParabolic.Space n)}
    (hDb : Bornology.IsBounded D) : PParabolic.FunctionSpaces.ValueLp D := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  exact Lp.const 2 (PParabolic.FunctionSpaces.spatialMeasure D) (1 : ℝ)

private theorem c191_providerEndpointEnergy
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {hD : IsOpen D} {T : ℝ}
    (one : PParabolic.FunctionSpaces.ValueLp D) (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, PParabolic.FunctionSpaces.ValueLp D))
    (z : ℝ → PParabolic.MixedGraph p hD)
    (E : ℝ → ℝ)
    (C : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ℝ))
    (G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T)
    (ρ : PParabolic.Regularity.Internal.Evolution.IntervalW1Infinity 0 T)
    (hEeq : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T,
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy (-C t • one - U t) 0 = E t.val)
    (hEendpoint : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
      E t.val - E s.val =
        ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          (-G.1 τ.val - ρ.weakDeriv τ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD one)
            (z τ.val) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) :
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy (-C t • one - U t) 0 -
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy (-C s • one - U s) 0 =
      ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        (-G.1 τ.val - ρ.weakDeriv τ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD one)
          (z τ.val) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  intro s t hst
  calc
    _ = E t.val - E s.val := by rw [hEeq t, hEeq s]
    _ = _ := hEendpoint s t hst

private theorem c191_pinProviderEndpointEnergy
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {T : ℝ} (hT : 0 < T) (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T)
    (C : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ℝ)) (hCnonneg : ∀ t, 0 ≤ C t)
    (G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T) (ρ : PParabolic.Regularity.Internal.Evolution.IntervalW1Infinity 0 T)
    (one : PParabolic.FunctionSpaces.ValueLp D) (hone : one = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb)
    (Uprod U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, PParabolic.FunctionSpaces.ValueLp D))
    (hUeq : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, Uprod t = U t)
    (zprod : ℝ → PParabolic.MixedGraph p hD)
    (hzprod : zprod =
      PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u)
    (hFormula : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy (-C t • one - Uprod t) 0 -
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy (-C s • one - Uprod s) 0 =
      ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        (-G.1 τ.val - ρ.weakDeriv τ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD one)
          (zprod τ.val) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) :
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
      (1 / 2 : ℝ) * ‖Lp.posPart (-(C t • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb) - U t)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖Lp.posPart (-(C s • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb) - U s)‖ ^ 2 =
      ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        (-G.1 τ.val - ρ.weakDeriv τ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb))
          (PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u τ.val)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  intro s t hst
  have htop : (-C t • one - Uprod t) =
      (-(C t • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb) - U t) := by
    rw [hone, hUeq t]
    simp only [neg_smul]
  have hbottom : (-C s • one - Uprod s) =
      (-(C s • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb) - U s) := by
    rw [hone, hUeq s]
    simp only [neg_smul]
  have htopEnergy := congrArg
    (fun v : PParabolic.FunctionSpaces.ValueLp D => PParabolic.Analysis.Internal.Analysis.positivePartEnergy v 0) htop
  have hbottomEnergy := congrArg
    (fun v : PParabolic.FunctionSpaces.ValueLp D => PParabolic.Analysis.Internal.Analysis.positivePartEnergy v 0) hbottom
  have hProvider := hFormula s t hst
  have hIntegrand : ∀ τ : PParabolic.FunctionSpaces.Evolution.Time 0 T,
      (-G.1 τ.val - ρ.weakDeriv τ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD one)
          (zprod τ.val) =
        (-G.1 τ.val - ρ.weakDeriv τ •
          PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb))
          (PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u τ.val) := by
    intro τ
    rw [hone, hzprod]
  have hIntegrandAE :
      (fun τ : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
        (-G.1 τ.val - ρ.weakDeriv τ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD one)
          (zprod τ.val)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t]
      fun τ => (-G.1 τ.val - ρ.weakDeriv τ •
        PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb))
          (PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u τ.val) :=
    Filter.Eventually.of_forall hIntegrand
  calc
    (1 / 2 : ℝ) * ‖Lp.posPart (-(C t • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb) - U t)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖Lp.posPart (-(C s • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb) - U s)‖ ^ 2 =
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (-(C t • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb) - U t) 0 -
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy
          (-(C s • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb) - U s) 0 := by
            simp only [PParabolic.Analysis.Internal.Analysis.positivePartEnergy, sub_zero]
    _ = PParabolic.Analysis.Internal.Analysis.positivePartEnergy (-C t • one - Uprod t) 0 -
          PParabolic.Analysis.Internal.Analysis.positivePartEnergy (-C s • one - Uprod s) 0 := by
            rw [← htopEnergy, ← hbottomEnergy]
    _ = ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          (-G.1 τ.val - ρ.weakDeriv τ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD one)
            (zprod τ.val) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := hProvider
    _ = ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          (-G.1 τ.val - ρ.weakDeriv τ •
            PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb))
            (PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u τ.val)
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
          exact integral_congr_ae hIntegrandAE

private theorem c191_finishEndpointEnergy
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {T : ℝ} (hT : 0 < T)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) (G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T)
    (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, PParabolic.FunctionSpaces.ValueLp D))
    (hU : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T]
          fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (ρ : PParabolic.Regularity.Internal.Evolution.IntervalW1Infinity 0 T)
    (C : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ℝ))
    (hCnonneg : ∀ t, 0 ≤ C t)
    (hData : ∃ one : PParabolic.FunctionSpaces.ValueLp D,
      ((one : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => (1 : ℝ))) ∧
    ∃ Uprod : PParabolic.FunctionSpaces.Evolution.HPath D 0 T,
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] (fun t => Uprod (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
    ∃ zprod : ℝ → PParabolic.MixedGraph p hD,
      zprod = PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u ∧
    ∃ E : ℝ → ℝ,
      AbsolutelyContinuousOnInterval E 0 T ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T,
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy (-C t • one - Uprod t) 0 = E t.val) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
        E t.val - E s.val =
          ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 T,
            (-G.1 τ.val - ρ.weakDeriv τ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD one)
              (zprod τ.val) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)) :
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
      (1 / 2 : ℝ) * ‖Lp.posPart (-(C t • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb) - U t)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖Lp.posPart (-(C s • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb) - U s)‖ ^ 2 =
      ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        (-G.1 τ.val - ρ.weakDeriv τ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb))
          (PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u τ.val)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  rcases hData with
    ⟨one, hone, Uprod, hUprod, zprod, hzprod, E, hEac, hEeq, hEendpoint⟩
  have hOneConst : (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun _ => (1 : ℝ) := by
    change (Lp.const 2 (PParabolic.FunctionSpaces.spatialMeasure D) (1 : ℝ) : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D] fun _ => (1 : ℝ)
    exact Lp.coeFn_const (2 : ℝ≥0∞) (PParabolic.FunctionSpaces.spatialMeasure D) (1 : ℝ)
  have honeEq : one = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb := by
    apply Lp.ext
    exact hone.trans hOneConst.symm
  have hUae : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
      Uprod (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T]
        fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := hUprod.symm.trans hU
  have hUeq := c191_continuousPath_eq hT Uprod U hUae
  have hProviderEndpoint := c191_providerEndpointEnergy one Uprod zprod E C G ρ
    hEeq hEendpoint
  exact c191_pinProviderEndpointEnergy hn p hD hDb hT u C hCnonneg G ρ
    one honeEq Uprod U hUeq zprod hzprod hProviderEndpoint

private theorem c191_deriveEndpointEnergy
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {T : ℝ} (hT : 0 < T)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) (G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T)
    (hweakW : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, G.1 t.val v * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, PParabolic.FunctionSpaces.ValueLp D))
    (hU : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T]
          fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (ρ : PParabolic.Regularity.Internal.Evolution.IntervalW1Infinity 0 T)
    (C : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ℝ))
    (hCAE : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => ρ.toFun t) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] fun t => C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (hCnonneg : ∀ t, 0 ≤ C t) :
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
      (1 / 2 : ℝ) * ‖Lp.posPart (-(C t • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb) - U t)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖Lp.posPart (-(C s • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb) - U s)‖ ^ 2 =
      ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        (-G.1 τ.val - ρ.weakDeriv τ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb))
          (PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u τ.val)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have hdata := c191_energyData hn hD hDb hT u G hweakW ρ C hCAE hCnonneg
  exact c191_finishEndpointEnergy hn p hD hDb hT u G U hU ρ C hCnonneg hdata

private theorem c191_truncationData
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {T : ℝ} (hT : 0 < T)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T)
    (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, PParabolic.FunctionSpaces.ValueLp D))
    (hU : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T]
          fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (C : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ℝ))
    (hCnonneg : ∀ t, 0 ≤ C t) :
    ∃ z : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T,
      ((z : ℝ → PParabolic.MixedGraph p hD) =ᵐ[PParabolic.FunctionSpaces.timeMeasure T]
        PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u) ∧
      (∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time 0 T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
            (PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u t.val) =
          Lp.posPart (-(C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb) -
            U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T,
        (z t).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => if (u t).val.snd x <
              -(PParabolic.Obstacle.Internal.sourceTimeMovingLevel hT C hCnonneg t).val then
            -(u t).val.fst.val.snd x else 0)) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have htime := PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart_memLp hn p hD hDb T hT
    C C.continuous hCnonneg u
  let z : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T := htime.2.toLp
    (PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u)
  have hz : (z : ℝ → PParabolic.MixedGraph p hD) =ᵐ[PParabolic.FunctionSpaces.timeMeasure T]
      PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u :=
    htime.2.coeFn_toLp
  have hgrad := PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart_gradient_ae hn p hD T hT
    C hCnonneg u z hz
  have hshared : ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time 0 T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
          (PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u t.val) =
        Lp.posPart (-(C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb) -
          U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
    filter_upwards [hU] with t ht
    apply Lp.ext
    have hone0 := Lp.coeFn_const (2 : ℝ≥0∞) (PParabolic.FunctionSpaces.spatialMeasure D) (1 : ℝ)
    have hconst : (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun _ => (1 : ℝ) := by
      change (Lp.const 2 (PParabolic.FunctionSpaces.spatialMeasure D) (1 : ℝ) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun _ => (1 : ℝ)
      exact hone0
    have hspec := PParabolic.Obstacle.Internal.sourceMixedNegativeLevelPart_spec hn p hD
      (PParabolic.Obstacle.Internal.sourceTimeMovingLevel hT C hCnonneg t.val)
      (u.1 t.val)
    have hpos := Lp.coeFn_posPart
      (-(C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb) -
        U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    have hsub := Lp.coeFn_sub
      (-(C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb))
      (U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    have hneg := Lp.coeFn_neg
      (C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb)
    have hmul := Lp.coeFn_smul (C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb)
    filter_upwards [hspec.1, hpos, hconst, hsub, hneg, hmul]
      with x hzv hp hone hsubx hnegx hmulx
    have hUx : U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x = (u.1 t.val).val.snd x := by
      have heq := congrArg (fun q : PParabolic.FunctionSpaces.ValueLp D => q x) ht
      have hinc : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val) x =
          (u.1 t.val).val.snd x := rfl
      exact heq.symm.trans hinc
    have hmulx' : (C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb) x =
        C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb x := by
      calc
        _ = C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb x := hmulx
        _ = C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb x := rfl
    have hbar : (-(C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb) -
        U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) x =
          -C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) - (u.1 t.val).val.snd x := by
      calc
        (-(C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb) -
            U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) x =
            (-(C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb)) x -
              U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x := hsubx
        _ = -((C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb) x) -
              U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x :=
                congrArg (fun q : ℝ => q - U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x) hnegx
        _ = -(C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb x) -
              U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x := by rw [hmulx']
        _ = -C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) - (u.1 t.val).val.snd x := by
              calc
                _ = -(C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb x) -
                    (u.1 t.val).val.snd x :=
                      congrArg (fun r : ℝ =>
                        -(C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb x) - r) hUx
                _ = -C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) -
                    (u.1 t.val).val.snd x := by
                      have hmulOne : C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) *
                          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb x = C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
                        calc
                          _ = C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * 1 :=
                            congrArg (fun r : ℝ => C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * r) hone
                          _ = C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by ring
                      exact congrArg (fun r : ℝ =>
                        r - (u.1 t.val).val.snd x) (congrArg Neg.neg hmulOne)
    have hlevel : (PParabolic.Obstacle.Internal.sourceTimeMovingLevel hT C hCnonneg t.val).val =
        C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
      simpa only [PParabolic.FunctionSpaces.Evolution.Time.toClosed] using
        PParabolic.Obstacle.Internal.sourceTimeMovingLevel_agreesOn hT C hCnonneg t.property
    have hp' := hp.trans (congrArg (fun r : ℝ => max r 0) hbar)
    have hchange : max (-C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) - (u.1 t.val).val.snd x) 0 =
        max (-(PParabolic.Obstacle.Internal.sourceTimeMovingLevel hT C hCnonneg t.val).val -
          (u.1 t.val).val.snd x) 0 := by
      exact congrArg (fun r : ℝ => max r 0)
        (congrArg (fun a : ℝ => -a - (u.1 t.val).val.snd x) hlevel.symm)
    have hp'' := hp'.trans hchange
    exact hzv.trans hp''.symm
  exact ⟨z, hz, hshared, hgrad⟩

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191_timeDependentBoundaryTruncation
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {T : ℝ} (hT : 0 < T)
    (u : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T) (G : PParabolic.FunctionSpaces.Internal.sourceTimeDual p hD T)
    (hweakW : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, G.1 t.val v * φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, PParabolic.FunctionSpaces.ValueLp D))
    (hU : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T =>
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.1 t.val)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T]
          fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (ρ : PParabolic.Regularity.Internal.Evolution.IntervalW1Infinity 0 T)
    (C : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ℝ))
    (hCAE : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => ρ.toFun t) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] fun t => C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
    (hCnonneg : ∀ t, 0 ≤ C t)
    :
    ∃ z : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T,
      ((z : ℝ → PParabolic.MixedGraph p hD) =ᵐ[PParabolic.FunctionSpaces.timeMeasure T]
        PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u) ∧
      (∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time 0 T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
            (PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u t.val) =
          Lp.posPart (-(C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb) -
            U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T,
        (z t).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => if (u t).val.snd x <
              -(PParabolic.Obstacle.Internal.sourceTimeMovingLevel hT C hCnonneg t).val then
            -(u t).val.fst.val.snd x else 0)) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
        (1 / 2 : ℝ) * ‖Lp.posPart
            (-(C t • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb) - U t)‖ ^ 2 -
          (1 / 2 : ℝ) * ‖Lp.posPart
            (-(C s • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb) - U s)‖ ^ 2 =
        ∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 T,
          (-G.1 τ.val - ρ.weakDeriv τ •
              PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb))
            (PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u τ.val)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) := by
  have htrunc :
      ∃ z : PParabolic.FunctionSpaces.Internal.sourceTimeV p hD T,
        ((z : ℝ → PParabolic.MixedGraph p hD) =ᵐ[PParabolic.FunctionSpaces.timeMeasure T]
          PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u) ∧
        (∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time 0 T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
              (PParabolic.Obstacle.Internal.sourceTimeMovingNegativeLevelPart hn p hD T hT C hCnonneg u t.val) =
            Lp.posPart (-(C (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) • PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceC191One hDb) -
              U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T,
          (z t).val.fst.val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (fun x => if (u t).val.snd x <
                -(PParabolic.Obstacle.Internal.sourceTimeMovingLevel hT C hCnonneg t).val then
              -(u t).val.fst.val.snd x else 0)) :=
    Wiener.Resolutivity.Obstacle.c191_truncationData hn p hD hDb hT u U hU C hCnonneg
  rcases htrunc with ⟨z, hz, hshared, hgrad⟩
  have hEnergy := Wiener.Resolutivity.Obstacle.c191_deriveEndpointEnergy hn p hD hDb hT u G hweakW
    U hU ρ C hCAE hCnonneg
  exact ⟨z, hz, hshared, hgrad, hEnergy⟩

end Wiener.Resolutivity.Obstacle
