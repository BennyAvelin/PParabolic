/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Auxiliary estimates for the limit passage in the tested penalized equations. -/
module
import PParabolic.Obstacle.Shifted.PenaltyProductEnergy
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.Analysis.Exponent
import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.FunctionSpaces.ParabolicSobolev.Gelfand
import PParabolic.Analysis.LpDuality.Representation
import PParabolic.FunctionSpaces.GelfandTriple.Source.LionsMagenesEnergyPath
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Data.ENNReal.Holder
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.InnerProductSpace.Dual
import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
import PParabolic.Equation.Evolution.CellReaction
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s2XAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.X :=
  @Lp.instNormedAddCommGroup ℝ d.V (inferInstance : MeasurableSpace ℝ) p.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s2XSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.X :=
  @Lp.instNormedSpace ℝ d.V (inferInstance : MeasurableSpace ℝ) p.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ℝ (inferInstance : NormedField ℝ)
    (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s2XTopology {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    TopologicalSpace d.X :=
  @UniformSpace.toTopologicalSpace d.X
    (@PseudoMetricSpace.toUniformSpace d.X
      (@MetricSpace.toPseudoMetricSpace d.X
        (@NormedAddCommGroup.toMetricSpace d.X (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s2XAdd d))))

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s2Module {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s2XAdd d).toSeminormedAddCommGroup (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s2XSpace d)

local instance (priority := 3000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s2XStarAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) (inferInstance : MeasurableSpace ℝ)
    p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T) inferInstance
    ⟨p.dual.q_one_lt.le⟩

local instance (priority := 3000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s2XStarSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) (inferInstance : MeasurableSpace ℝ)
    p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T) inferInstance ℝ
    (inferInstance : NormedField ℝ) inferInstance
    ⟨p.dual.q_one_lt.le⟩

local instance (priority := 3000) _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s2XStarModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)) :=
  @NormedSpace.toModule ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T))
    (inferInstance : NormedField ℝ)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s2XStarAdd d).toSeminormedAddCommGroup (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN158s2XStarSpace d)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step2_derivative_pairing_tendsto
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : PParabolic.Exponent) (T : ℝ)
    (uLim : Lp V p.q (PParabolic.FunctionSpaces.timeMeasure T))
    (duLim : Lp (StrongDual ℝ V) p.dual.q (PParabolic.FunctionSpaces.timeMeasure T))
    (u : ℕ → Lp V p.q (PParabolic.FunctionSpaces.timeMeasure T))
    (hweak : ∀ L : StrongDual ℝ (Lp V p.q (PParabolic.FunctionSpaces.timeMeasure T)),
      Tendsto (fun k => L (u k)) atTop (𝓝 (L uLim))) :
    Tendsto (fun k => ∫ t, duLim.val t ((u k - uLim).val t)
      ∂PParabolic.FunctionSpaces.timeMeasure T) atTop (𝓝 0) := by
  let _ : Fact (1 ≤ p.dual.q) := ⟨le_of_lt p.dual.q_one_lt⟩
  let _ : Fact (1 ≤ p.q) := ⟨le_of_lt p.q_one_lt⟩
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let I : Lp V p.q (PParabolic.FunctionSpaces.timeMeasure T) →L[ℝ] ℝ :=
    ((ContinuousLinearMap.apply ℝ ℝ).flip.lpPairing
      (PParabolic.FunctionSpaces.timeMeasure T) p.dual.q p.q) duLim
  have hweakI : Tendsto (fun k => I (u k)) atTop (𝓝 (I uLim)) :=
    hweak I
  have hsub : Tendsto (fun k => I (u k - uLim)) atTop (𝓝 0) := by
    have h := hweakI.sub_const (I uLim)
    simpa only [map_sub, sub_self] using h
  have hpair (k : ℕ) : I (u k - uLim) =
      ∫ t, duLim.val t ((u k - uLim).val t) ∂PParabolic.FunctionSpaces.timeMeasure T := by
    change ((ContinuousLinearMap.apply ℝ ℝ).flip.lpPairing
      (PParabolic.FunctionSpaces.timeMeasure T) p.dual.q p.q duLim (u k - uLim)) = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    rfl
  exact hsub.congr' (Eventually.of_forall hpair)

private theorem cData_C12_step2_q_pairing_tendsto
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {α : Type*} [MeasurableSpace α] (p : PParabolic.Exponent) (μ : Measure α)
    (P : X →L[ℝ] Lp ℝ p.q μ)
    (qLp : Lp ℝ p.dual.q μ)
    (uLim : X) (u : ℕ → X)
    (hweak : ∀ L : StrongDual ℝ X,
      Tendsto (fun k => L (u k)) atTop (𝓝 (L uLim))) :
    Tendsto (fun k => ∫ y, qLp y * P (u k - uLim) y
      ∂μ) atTop (𝓝 0) := by
  let _ : Fact (1 ≤ p.q) := ⟨le_of_lt p.q_one_lt⟩
  let _ : Fact (1 ≤ p.dual.q) := ⟨le_of_lt p.dual.q_one_lt⟩
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let Lq : X →L[ℝ] ℝ := (PParabolic.Analysis.Internal.LpDuality.integralPairing p qLp).comp P
  have hweakQ : Tendsto (fun k => Lq (u k)) atTop (𝓝 (Lq uLim)) := hweak Lq
  have hsub : Tendsto (fun k => Lq (u k - uLim)) atTop (𝓝 0) := by
    have h := hweakQ.sub_const (Lq uLim)
    simpa only [map_sub, sub_self] using h
  have hpair (k : ℕ) : Lq (u k - uLim) =
      ∫ y, qLp y * P (u k - uLim) y ∂μ := by
    simp only [Lq, ContinuousLinearMap.comp_apply]
    exact PParabolic.Analysis.Internal.LpDuality.integralPairing_apply p qLp (P (u k - uLim))
  exact hsub.congr' (Eventually.of_forall hpair)

private theorem cData_C12_step2_dual_pairing_sub
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {α : Type*} [MeasurableSpace α] (p : PParabolic.Exponent) (μ : Measure α)
    (u : Lp V p.q μ)
    (f g : Lp (StrongDual ℝ V) p.dual.q μ) :
    (∫ t, f t (u t) ∂μ) =
      (∫ t, (f-g) t (u t) ∂μ) + (∫ t, g t (u t) ∂μ) := by
  let _ : Fact (1 ≤ p.q) := ⟨le_of_lt p.q_one_lt⟩
  let _ : Fact (1 ≤ p.dual.q) := ⟨le_of_lt p.dual.q_one_lt⟩
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let B : Lp (StrongDual ℝ V) p.dual.q μ →L[ℝ]
      Lp V p.q μ →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ).flip.lpPairing μ p.dual.q p.q
  have hpair (v : Lp (StrongDual ℝ V) p.dual.q μ) :
      B v u = ∫ t, v t (u t) ∂μ := by
    change ((ContinuousLinearMap.apply ℝ ℝ).flip.lpPairing
      μ p.dual.q p.q v u) = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    rfl
  have hlin : B f u = B (f-g) u + B g u := by
    simp only [map_sub, sub_apply, sub_add_cancel]
  calc
    (∫ t, f t (u t) ∂μ) = B f u := (hpair f).symm
    _ = B (f-g) u + B g u := hlin
    _ = (∫ t, (f-g) t (u t) ∂μ) + (∫ t, g t (u t) ∂μ) := by
      rw [hpair, hpair]

private abbrev cDataC12_WeakTimeIdentity {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (u : d.X) (du : d.XStar) : Prop :=
  ∀ (w : d.V) (φ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    tsupport φ ⊆ Set.Ioo 0 d.T →
    (∫ t, du.val t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      -(∫ t, inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
        deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)

private theorem cData_C12_step2_integrable_lp_test
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {q : ℝ≥0∞} (L : E →L[ℝ] ℝ)
    (f : Lp E q (PParabolic.FunctionSpaces.timeMeasure T)) (g : ℝ → ℝ)
    (hg : Continuous g) (hq : Fact (1 ≤ q)) :
    Integrable (fun t => L (f t) * g t) (PParabolic.FunctionSpaces.timeMeasure T) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : Fact (1 ≤ q) := hq
  have hmem0 : MemLp (L.compLpL q (PParabolic.FunctionSpaces.timeMeasure T) f) q
      (PParabolic.FunctionSpaces.timeMeasure T) :=
    Lp.memLp (L.compLpL q (PParabolic.FunctionSpaces.timeMeasure T) f)
  have hco :
      (L.compLpL q (PParabolic.FunctionSpaces.timeMeasure T) f : ℝ → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.timeMeasure T] fun t => L (f t) := L.coeFn_compLpL f
  have hmem : MemLp (fun t => L (f t)) q (PParabolic.FunctionSpaces.timeMeasure T) :=
    (memLp_congr_ae hco).mp hmem0
  have hbase : Integrable (fun t => L (f t)) (PParabolic.FunctionSpaces.timeMeasure T) :=
    hmem.integrable hq.out
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  have hbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T, ‖g t‖ ≤ C := by
    have htime : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T, t ∈ Set.Ioo (0 : ℝ) T :=
      self_mem_ae_restrict measurableSet_Ioo
    filter_upwards [htime] with t ht
    exact hC t ⟨ht.1.le, ht.2.le⟩
  simpa only [mul_comm] using hbase.bdd_mul hg.aestronglyMeasurable hbound

private theorem cData_C12_step2_test_integral_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {q : ℝ≥0∞} (L : E →L[ℝ] ℝ)
    (f g : Lp E q (PParabolic.FunctionSpaces.timeMeasure T)) (z : ℝ → ℝ)
    (hz : Continuous z) (hq : Fact (1 ≤ q)) :
    (∫ t, L ((f-g).val t) * z t ∂PParabolic.FunctionSpaces.timeMeasure T) =
      (∫ t, L (f.val t) * z t ∂PParabolic.FunctionSpaces.timeMeasure T) -
        (∫ t, L (g.val t) * z t ∂PParabolic.FunctionSpaces.timeMeasure T) := by
  have hleft := cData_C12_step2_integrable_lp_test L (f-g) z hz hq
  have hright₁ := cData_C12_step2_integrable_lp_test L f z hz hq
  have hright₂ := cData_C12_step2_integrable_lp_test L g z hz hq
  calc
    (∫ t, L ((f-g).val t) * z t ∂PParabolic.FunctionSpaces.timeMeasure T) =
        ∫ t, (L (f.val t) * z t - L (g.val t) * z t)
          ∂PParabolic.FunctionSpaces.timeMeasure T := by
            apply integral_congr_ae
            filter_upwards [Lp.coeFn_sub f g] with t ht
            rw [ht, Pi.sub_apply, map_sub]
            ring
    _ = _ := integral_sub hright₁ hright₂

private theorem cData_C12_step2_eval_integral_sub
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : ℝ} {q : ℝ≥0∞}
    (f g : Lp (StrongDual ℝ V) q (PParabolic.FunctionSpaces.timeMeasure T)) (w : V)
    (φ : ℝ → ℝ) (hφ : Continuous φ) (hq : Fact (1 ≤ q)) :
    (∫ t, (f-g).val t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure T) =
      (∫ t, f.val t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure T) -
        (∫ t, g.val t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure T) := by
  exact cData_C12_step2_test_integral_sub
    (ContinuousLinearMap.apply ℝ ℝ w) f g φ hφ hq

private theorem cData_C12_step2_weak_difference
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u₁ u₂ : d.X) (du₁ du₂ : d.XStar)
    (hweak₁ : cDataC12_WeakTimeIdentity d u₁ du₁)
    (hweak₂ : cDataC12_WeakTimeIdentity d u₂ du₂) :
    cDataC12_WeakTimeIdentity d (u₁-u₂) (du₁-du₂) := by
  intro w φ hφ hcompact hsupport
  let hD := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let v : d.H := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w
  let G₁ : Lp d.H p.q (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u₁
  let G₂ : Lp d.H p.q (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u₂
  let G₀ : Lp d.H p.q (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u₁-u₂)
  let J : d.H →L[ℝ] ℝ := innerSL ℝ v
  let L₁ : ℝ := ∫ t, du₁.val t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T
  let L₂ : ℝ := ∫ t, du₂.val t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T
  let R₀ : ℝ := ∫ t, inner ℝ (G₀ t) v * deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T
  let R₁ : ℝ := ∫ t,
    inner ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u₁ t)
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
        deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T
  let R₂ : ℝ := ∫ t,
    inner ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u₂ t)
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
        deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T
  have hJ (z : d.H) : J z = inner ℝ z v := by
    change inner ℝ v z = inner ℝ z v
    exact real_inner_comm z v
  have hG0 : G₀ = G₁-G₂ := by
    change PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u₁-u₂) =
      PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u₁ -
        PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u₂
    exact (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T).map_sub u₁ u₂
  have hleft := @cData_C12_step2_eval_integral_sub d.V
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD)
    (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD) d.T p.dual.q du₁ du₂ w φ
    hφ.continuous ⟨p.dual.q_one_lt.le⟩
  have hleft' :
      (∫ t, du₁.val t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) -
        (∫ t, du₂.val t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) = L₁-L₂ := rfl
  have hrightJ := cData_C12_step2_test_integral_sub J G₁ G₂
    (deriv φ) (hφ.continuous_deriv (by simp)) ⟨p.q_one_lt.le⟩
  have hR₀J : R₀ = ∫ t, J ((G₁-G₂).val t) * deriv φ t
      ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
    apply integral_congr_ae
    filter_upwards with t
    have ht : G₀.val t = (G₁-G₂).val t :=
      congrArg (fun f : Lp d.H p.q (PParabolic.FunctionSpaces.timeMeasure d.T) => f.val t) hG0
    calc
      inner ℝ (G₀.val t) v * deriv φ t =
          J (G₀.val t) * deriv φ t := by rw [hJ]
      _ = J ((G₁-G₂).val t) * deriv φ t :=
          congrArg (fun z : d.H => J z * deriv φ t) ht
  have hR₁J : (∫ t, J (G₁ t) * deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) = R₁ := by
    apply integral_congr_ae
    filter_upwards with t
    exact congrArg (fun r : ℝ => r * deriv φ t) (hJ (G₁ t))
  have hR₂J : (∫ t, J (G₂ t) * deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) = R₂ := by
    apply integral_congr_ae
    filter_upwards with t
    exact congrArg (fun r : ℝ => r * deriv φ t) (hJ (G₂ t))
  have hright : R₀ = R₁-R₂ := by
    rw [hR₀J, ← hR₁J, ← hR₂J]
    exact hrightJ
  have he₁ := hweak₁ w φ hφ hcompact hsupport
  have he₂ := hweak₂ w φ hφ hcompact hsupport
  have he₁' : L₁ = -R₁ := by
    change (∫ t, du₁.val t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      -(∫ t, inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u₁ t)
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)
    exact he₁
  have he₂' : L₂ = -R₂ := by
    change (∫ t, du₂.val t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      -(∫ t, inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u₂ t)
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)
    exact he₂
  have hweakSub :
      L₁-L₂ = -R₁+R₂ := by
    rw [he₁', he₂']
    ring
  calc
    (∫ t, (du₁-du₂).val t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) = _ := hleft
    _ = L₁-L₂ := hleft'
    _ = -R₁+R₂ := hweakSub
    _ = -(R₁-R₂) := by ring
    _ = -R₀ := by rw [hright]

private theorem cData_C12_step2_integral_to_time
    (T : ℝ) (f : ℝ → ℝ) :
    (∫ t, f t ∂PParabolic.FunctionSpaces.timeMeasure T) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, f t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
  change (∫ t in Set.Ioo (0 : ℝ) T, f t) = _
  exact (integral_subtype_comap measurableSet_Ioo f).symm

private theorem cData_C12_step2_ae_source_to_time
    {T : ℝ} {P : ℝ → Prop}
    (hP : ∀ᵐ r ∂PParabolic.FunctionSpaces.timeMeasure T, P r) :
    ∀ᵐ t : PParabolic.FunctionSpaces.Evolution.Time 0 T ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T, P t.val := by
  have hI : ∀ᵐ r ∂volume.restrict (Set.Ioo (0 : ℝ) T), P r := hP
  rw [← map_comap_subtype_coe measurableSet_Ioo] at hI
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mp hI

private theorem cData_C12_step2_memLpTimeSubtype
    {E : Type*} [NormedAddCommGroup E] {q : ℝ≥0∞} {T : ℝ}
    (f : Lp E q (PParabolic.FunctionSpaces.timeMeasure T)) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => f.1 t.val) q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
  have hmap : Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) = PParabolic.FunctionSpaces.timeMeasure T := by
    change Measure.map (Subtype.val : Set.Ioo (0 : ℝ) T → ℝ)
      (volume.comap (Subtype.val : Set.Ioo (0 : ℝ) T → ℝ)) =
        volume.restrict (Set.Ioo 0 T)
    exact map_comap_subtype_coe measurableSet_Ioo volume
  have hf : MemLp f.1 q
      (Measure.map (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) := by
    rw [hmap]
    exact Lp.memLp f
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).memLp_map_measure_iff.mp hf

private noncomputable def cDataC12_ClosedPath {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (U : ℝ → d.H)
    (hUcont : ContinuousOn U (Set.Icc 0 d.T)) :
    C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, d.H) :=
  ⟨fun τ => U τ.val, continuousOn_iff_continuous_domRestrict.mp hUcont⟩

private theorem cData_C12_step2_weak_to_time
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : d.X) (du : d.XStar)
    (hweak : cDataC12_WeakTimeIdentity d u du) :
    ∀ (w : d.V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, du.val τ.val w * φ τ.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
      -(∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p
          (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.val τ.val))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
          deriv φ τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := by
  intro w φ hφ hcompact hsupport
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  have hreal := hweak w φ hφ hcompact hsupport
  have hincl :
      (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD d.T u : ℝ → d.H) =ᵐ[
        PParabolic.FunctionSpaces.timeMeasure d.T] fun r => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.val r) := by
    change ((PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD).compLpL p.q
      (PParabolic.FunctionSpaces.timeMeasure d.T) u : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        fun r => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.val r)
    exact (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD).coeFn_compLpL u
  have hrhs :
      (∫ r, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD d.T u r)
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD w) * deriv φ r ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      ∫ r, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.val r))
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD w) * deriv φ r
        ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
    apply integral_congr_ae
    filter_upwards [hincl] with r hr
    exact congrArg (fun z : d.H => inner ℝ z
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD w) * deriv φ r) hr
  calc
    (∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T, du.val τ.val w * φ τ.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) =
      ∫ r, du.val r w * φ r ∂PParabolic.FunctionSpaces.timeMeasure d.T :=
        (cData_C12_step2_integral_to_time d.T
          (fun r => du.val r w * φ r)).symm
    _ = -(∫ r, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD d.T u r)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD w) * deriv φ r
          ∂PParabolic.FunctionSpaces.timeMeasure d.T) := hreal
    _ = -(∫ r, inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.val r))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD w) * deriv φ r
          ∂PParabolic.FunctionSpaces.timeMeasure d.T) := congrArg Neg.neg hrhs
    _ = -(∫ τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T,
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.val τ.val))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD w) * deriv φ τ.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) := congrArg Neg.neg
          (cData_C12_step2_integral_to_time d.T
            (fun r => inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u.val r))
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD w) * deriv φ r))

private theorem cData_C12_step2_A3_energy
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {p : PParabolic.Exponent} {T : ℝ} (j : V →L[ℝ] H) (hT : 0 < T)
    (u : PParabolic.FunctionSpaces.Evolution.Time 0 T → V) (f : PParabolic.FunctionSpaces.Evolution.Time 0 T → StrongDual ℝ V)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (hweak : ∀ (v : V) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T, f t v * φ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time 0 T,
        inner ℝ (j (u t)) (j v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, H))
    (hU : (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 T => j (u t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) :
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, s.val ≤ t.val →
      (1 / 2 : ℝ) * ‖U t‖ ^ 2 - (1 / 2 : ℝ) * ‖U s‖ ^ 2 =
        ∫ τ, f τ (u τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have hA3 := @PParabolic.FunctionSpaces.Internal.Resolutivity.Obstacle.sourceA3_parent V H inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance 0 T p j (by linarith) u f hu hf hweak
  rcases hA3 with ⟨U0, hU0, _⟩
  rcases hU0 with ⟨hU0rep, _, hU0energy⟩
  have hUeq : U0 = U :=
    PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hT U0 U (hU0rep.symm.trans hU)
  intro s t hst
  have hUt : ‖U0 t‖ = ‖U t‖ := congrArg (fun W => ‖W t‖) hUeq
  have hUs : ‖U0 s‖ = ‖U s‖ := congrArg (fun W => ‖W s‖) hUeq
  calc
    (1 / 2 : ℝ) * ‖U t‖ ^ 2 - (1 / 2 : ℝ) * ‖U s‖ ^ 2 =
        (1 / 2 : ℝ) * ‖U0 t‖ ^ 2 - (1 / 2 : ℝ) * ‖U0 s‖ ^ 2 := by
          rw [← hUt, ← hUs]
    _ = ∫ τ, f τ (u τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := hU0energy s t hst

private theorem cData_C12_step2_energy_identity
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : d.X) (du : d.XStar) (U : ℝ → d.H)
    (hUcont : ContinuousOn U (Set.Icc 0 d.T))
    (hUae : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      U t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
    (hweak : cDataC12_WeakTimeIdentity d u du) :
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, s.val ≤ t.val →
      (1 / 2 : ℝ) * ‖cDataC12_ClosedPath d U hUcont t‖ ^ 2 -
        (1 / 2 : ℝ) * ‖cDataC12_ClosedPath d U hUcont s‖ ^ 2 =
        ∫ τ, du.val τ.val (u.val τ.val)
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let V := PParabolic.MixedGraph p (D := d.D) hD
  let uV : Lp V p.q (PParabolic.FunctionSpaces.timeMeasure d.T) := u
  let duV : Lp (StrongDual ℝ V) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T) := du
  let j : V →L[ℝ] d.H := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
  let upath : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → V := fun τ => uV.val τ.val
  let fpath : PParabolic.FunctionSpaces.Evolution.Time 0 d.T → StrongDual ℝ V := fun τ => duV.val τ.val
  have hweakTime := cData_C12_step2_weak_to_time d u du hweak
  have hrep :
      (fun τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => j (upath τ)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
        (fun τ => cDataC12_ClosedPath d U hUcont (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)) := by
    have hUaeTime :
        (fun τ : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => U τ.val) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T]
          (fun τ => PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD d.T u τ.val) := by
      exact cData_C12_step2_ae_source_to_time hUae
    have hsec : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T,
        PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD d.T u τ.val = j (uV.val τ.val) := by
      have hs := j.coeFn_compLpL uV
      have hsource : ∀ᵐ r ∂PParabolic.FunctionSpaces.timeMeasure d.T,
          PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD d.T u r = j (uV.val r) := by
        change ∀ᵐ r ∂PParabolic.FunctionSpaces.timeMeasure d.T,
          ((j.compLpL p.q (PParabolic.FunctionSpaces.timeMeasure d.T) uV : Lp d.H p.q
            (PParabolic.FunctionSpaces.timeMeasure d.T)) : ℝ → d.H) r = j (u.val r)
        exact hs
      exact cData_C12_step2_ae_source_to_time hsource
    filter_upwards [hUaeTime, hsec] with τ hτ hs
    change j (uV.val τ.val) = U τ.val
    exact hs.symm.trans hτ.symm
  have henergy := cData_C12_step2_A3_energy j d.T_pos upath fpath
      (cData_C12_step2_memLpTimeSubtype (E := V) (q := p.q) uV)
      (cData_C12_step2_memLpTimeSubtype
        (E := StrongDual ℝ V) (q := p.dual.q) duV)
      hweakTime (cDataC12_ClosedPath d U hUcont) hrep
  intro s t hst
  exact henergy s t hst

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step2_source_q_tendsto
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u₀ : d.X) (u : ℕ → d.X)
    (hweak : ∀ L : StrongDual ℝ d.X,
      Tendsto (fun k => L (u k)) atTop (𝓝 (L u₀))) :
    Tendsto (fun k => ∫ y, d.q y * P (u k-u₀) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
      atTop (𝓝 0) := by
  let _ : IsFiniteMeasure (volume.restrict d.Q) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_finite d
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_finite d
  have hqtop : MemLp (d.q : PParabolic.Space n × ℝ → ℝ) ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change MemLp (d.q : PParabolic.Space n × ℝ → ℝ) ∞
      ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact Lp.memLp d.q
  have hqdual : MemLp (d.q : PParabolic.Space n × ℝ → ℝ) p.dual.q
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hqtop.mono_exponent le_top
  let qLp : Lp ℝ p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := hqdual.toLp d.q
  have hqae : (qLp : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] d.q :=
    hqdual.coeFn_toLp
  have hlim := Wiener.Resolutivity.Obstacle.cData_C12_step2_q_pairing_tendsto p (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    P qLp u₀ u hweak
  have heq (k : ℕ) : (∫ y, qLp y * P (u k-u₀) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, d.q y * P (u k-u₀) y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    apply integral_congr_ae
    filter_upwards [hqae] with y hy
    exact congrArg (fun z : ℝ => z * P (u k-u₀) y) hy
  exact hlim.congr' (Eventually.of_forall heq)

private theorem cData_C12_step2_difference_inclusion
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (u₁ u₂ : d.X)
    (U₁ U₂ : ℝ → d.H)
    (hae₁ : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      U₁ t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u₁ t)
    (hae₂ : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      U₂ t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u₂ t) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      U₁ t-U₂ t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (u₁-u₂) t := by
  let J : d.X →L[ℝ] Lp d.H p.q (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
  have hj : J (u₁-u₂) = J u₁-J u₂ := J.map_sub u₁ u₂
  filter_upwards [hae₁, hae₂, Lp.coeFn_sub (J u₁) (J u₂)] with t h₁ h₂ ht
  have ht' : (J u₁-J u₂).val t = J u₁ t - J u₂ t := by
    simpa only [Pi.sub_apply] using ht
  have hjt : (J (u₁-u₂)).val t = (J u₁-J u₂).val t :=
    congrArg (fun f : Lp d.H p.q (PParabolic.FunctionSpaces.timeMeasure d.T) => f.val t) hj
  change U₁ t = J u₁ t at h₁
  change U₂ t = J u₂ t at h₂
  have h12 : U₁ t-U₂ t = J u₁ t-J u₂ t :=
    congrArg₂ (fun x y : d.H => x-y) h₁ h₂
  calc
    U₁ t - U₂ t = J u₁ t - J u₂ t := h12
    _ = (J u₁-J u₂).val t := ht'.symm
    _ = J (u₁-u₂) t := hjt.symm

private theorem cData_C12_step2_full_time (T : ℝ) (hT : 0 < T) :
    PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hT)
      (PParabolic.FunctionSpaces.Evolution.terminalTime hT) = PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T := by
  have hs : PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hT)
      (PParabolic.FunctionSpaces.Evolution.terminalTime hT) = Set.univ := by
    ext t
    change (0 < t.val ∧ t.val ≤ T) ↔ True
    exact ⟨fun _ => trivial, fun _ => ⟨t.property.1, t.property.2.le⟩⟩
  rw [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure, hs, Measure.restrict_univ]

private theorem cData_C12_step2_terminal_energy
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : d.X) (du : d.XStar) (U : ℝ → d.H)
    (hc : ContinuousOn U (Set.Icc 0 d.T)) (hz : U 0 = 0)
    (hae : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      U t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u t)
    (hw : cDataC12_WeakTimeIdentity d u du) :
    (∫ t, du.val t (u.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      (1 / 2 : ℝ) * ‖U d.T‖ ^ 2 := by
  have he := cData_C12_step2_energy_identity d u du U hc hae hw
    (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos) d.T_pos.le
  change (1 / 2 : ℝ) * ‖U d.T‖ ^ 2 - (1 / 2 : ℝ) * ‖U 0‖ ^ 2 =
    ∫ τ, du.val τ.val (u.val τ.val)
      ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos)
        (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos) at he
  have hz' : ‖U 0‖ ^ (2 : ℕ) = (0 : ℝ) := by
    rw [hz, norm_zero]
    norm_num
  have hz'' : (1 / 2 : ℝ) * ‖U 0‖ ^ 2 = 0 := by rw [hz', mul_zero]
  have hleft : (1 / 2 : ℝ) * ‖U d.T‖ ^ 2 =
      (1 / 2 : ℝ) * ‖U d.T‖ ^ 2 - (1 / 2 : ℝ) * ‖U 0‖ ^ 2 := by
    rw [hz'', sub_zero]
  have hm : PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos)
      (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos) = PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T :=
    cData_C12_step2_full_time d.T d.T_pos
  have hi : (∫ τ, du.val τ.val (u.val τ.val)
      ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos)
        (PParabolic.FunctionSpaces.Evolution.terminalTime d.T_pos)) =
      ∫ τ, du.val τ.val (u.val τ.val) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T :=
    congrArg (fun m : Measure (PParabolic.FunctionSpaces.Evolution.Time 0 d.T) =>
      ∫ τ, du.val τ.val (u.val τ.val) ∂m) hm
  have ht := cData_C12_step2_integral_to_time d.T (fun t => du.val t (u.val t))
  exact ht.trans (hleft.trans (he.trans hi)).symm

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step2_difference_expansion
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u₁ u₂ : d.X) (du₁ du₂ : d.XStar) (U₁ U₂ : ℝ → d.H)
    (hc₁ : ContinuousOn U₁ (Set.Icc 0 d.T))
    (hc₂ : ContinuousOn U₂ (Set.Icc 0 d.T))
    (hzero₁ : U₁ 0 = 0) (hzero₂ : U₂ 0 = 0)
    (hae₁ : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      U₁ t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u₁ t)
    (hae₂ : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      U₂ t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u₂ t)
    (hw₁ : ∀ (w : d.V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, du₁.val t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u₁ t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T))
    (hw₂ : ∀ (w : d.V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, du₂.val t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u₂ t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) :
    (∫ t, du₁.val t ((u₁-u₂).val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      (1 / 2 : ℝ) * ‖U₁ d.T - U₂ d.T‖ ^ 2 +
        ∫ t, du₂.val t ((u₁-u₂).val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
  have hz : (fun t => U₁ t-U₂ t) 0 = 0 := by
    change U₁ 0-U₂ 0 = 0
    rw [hzero₁, hzero₂, sub_self]
  have he := Wiener.Resolutivity.Obstacle.cData_C12_step2_terminal_energy d (u₁-u₂) (du₁-du₂)
    (fun t => U₁ t-U₂ t) (hc₁.sub hc₂) hz
    (Wiener.Resolutivity.Obstacle.cData_C12_step2_difference_inclusion d u₁ u₂ U₁ U₂ hae₁ hae₂)
    (Wiener.Resolutivity.Obstacle.cData_C12_step2_weak_difference d u₁ u₂ du₁ du₂ hw₁ hw₂)
  have he' : (∫ t, (du₁-du₂).val t ((u₁-u₂).val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      (1 / 2 : ℝ) * ‖U₁ d.T-U₂ d.T‖ ^ 2 := he
  have hsplit := @Wiener.Resolutivity.Obstacle.cData_C12_step2_dual_pairing_sub d.V
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ℝ inferInstance p (PParabolic.FunctionSpaces.timeMeasure d.T) (u₁-u₂) du₁ du₂
  calc
    (∫ t, du₁.val t ((u₁-u₂).val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
      (∫ t, (du₁-du₂).val t ((u₁-u₂).val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ t, du₂.val t ((u₁-u₂).val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T := hsplit
    _ = (1 / 2 : ℝ) * ‖U₁ d.T-U₂ d.T‖ ^ 2 +
        ∫ t, du₂.val t ((u₁-u₂).val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T :=
      congrArg (fun x : ℝ => x +
        ∫ t, du₂.val t ((u₁-u₂).val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) he'

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step2_weak_sequence_bounded {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (u : ℕ → X) (u₀ : X)
    (hweak : ∀ L : StrongDual ℝ X,
      Tendsto (fun k => L (u k)) atTop (𝓝 (L u₀))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖u k‖ ≤ C := by
  let J := NormedSpace.inclusionInDoubleDual ℝ X
  have hp : ∀ L : StrongDual ℝ X, ∃ C : ℝ, ∀ k, ‖J (u k) L‖ ≤ C := by
    intro L
    obtain ⟨C, hC⟩ :=
      (Metric.isBounded_range_of_tendsto (fun k => L (u k)) (hweak L)).exists_norm_le
    refine ⟨C, ?_⟩
    intro k
    exact hC _ ⟨k, rfl⟩
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun k => J (u k)) hp
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro k
  have he : ‖u k‖ = ‖J (u k)‖ :=
    ((NormedSpace.inclusionInDoubleDualLi (E := X) ℝ).norm_map (u k)).symm
  exact he.trans_le ((hC k).trans (le_max_left _ _))


private theorem cData_C12_step2_flux_pairing_lower_bound
    {X α : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace α] {n : ℕ} (p : PParabolic.Exponent) (μ : Measure α)
    (G : X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q μ)
    (xi : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q μ)
    (u : ℕ → X) (u₀ : X) (C : ℝ) (hC : 0 ≤ C)
    (hxi : ∀ᶠ k in atTop, ‖xi k‖ ≤ C)
    (hu : ∀ᶠ k in atTop, ‖u k‖ ≤ C) :
    ∃ L : ℝ, ∀ᶠ k in atTop,
      L ≤ PParabolic.Analysis.Internal.fluxLpPairing p (xi k) (G (u k-u₀)) := by
  let F := PParabolic.Analysis.Internal.fluxLpPairing (n := n) (μ := μ) p
  let K : ℝ := ‖F‖ * C * (‖G‖ * (C + ‖u₀‖))
  refine ⟨-K, ?_⟩
  filter_upwards [hxi, hu] with k hkx hku
  have hw : ‖u k-u₀‖ ≤ C + ‖u₀‖ :=
    (norm_sub_le _ _).trans (add_le_add hku (le_refl ‖u₀‖))
  have hG : ‖G (u k-u₀)‖ ≤ ‖G‖ * (C+‖u₀‖) :=
    (G.le_opNorm _).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
  have hF : ‖F (xi k)‖ ≤ ‖F‖ * C :=
    (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left hkx (norm_nonneg _))
  have hb : ‖F (xi k) (G (u k-u₀))‖ ≤ K := by
    calc
      ‖F (xi k) (G (u k-u₀))‖ ≤ ‖F (xi k)‖ * ‖G (u k-u₀)‖ :=
        (F (xi k)).le_opNorm _
      _ ≤ (‖F‖ * C) * (‖G‖ * (C+‖u₀‖)) :=
        mul_le_mul hF hG (norm_nonneg (G (u k-u₀)))
          (mul_nonneg (norm_nonneg F) hC)
      _ = K := rfl
  have hn : -‖F (xi k) (G (u k-u₀))‖ ≤ F (xi k) (G (u k-u₀)) := by
    simpa only [Real.norm_eq_abs] using neg_abs_le (F (xi k) (G (u k-u₀)))
  exact (neg_le_neg hb).trans hn


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step2_map_sub_ae {X E α : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace α]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (μ : Measure α)
    (P : X →L[ℝ] Lp E q μ) (x y : X) :
    ∀ᵐ z ∂μ, P (x-y) z = P x z - P y z := by
  have hmap : P (x-y) = P x-P y := P.map_sub x y
  filter_upwards [Lp.coeFn_sub (P x) (P y)] with z hz
  have hval : (P (x-y)).val z = (P x-P y).val z :=
    congrArg (fun f : Lp E q μ => f.val z) hmap
  exact hval.trans (by simpa only [Pi.sub_apply] using hz)


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step2_flux_pair_map_sub {X α : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace α] {n : ℕ}
    (μ : Measure α) (p : PParabolic.Exponent)
    (G : X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q μ)
    (xi : Lp (PParabolic.HilbertVec n) p.dual.q μ) (u u₀ : X) :
    PParabolic.Analysis.Internal.fluxLpPairing p xi (G (u-u₀)) =
      ∫ y, inner ℝ (xi y) (G u y-G u₀ y) ∂μ := by
  let _ : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  calc
    PParabolic.Analysis.Internal.fluxLpPairing p xi (G (u-u₀)) =
        ∫ y, inner ℝ (xi y) (G (u-u₀) y) ∂μ :=
      PParabolic.Analysis.Internal.fluxLpPairing_apply p xi (G (u-u₀))
    _ = ∫ y, inner ℝ (xi y) (G u y-G u₀ y) ∂μ := by
      apply integral_congr_ae
      filter_upwards [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step2_map_sub_ae μ G u u₀] with y hy
      exact congrArg (fun z : PParabolic.HilbertVec n => inner ℝ (xi y) z) hy


private theorem cData_C12_step2_penalty_pairing {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (p : PParabolic.Exponent)
    (rho : Lp ℝ p.dual.q μ) (a b psi : Lp ℝ p.q μ)
    (hrho : ∀ᵐ y ∂μ, 0 ≤ rho y)
    (hprod : ∀ᵐ y ∂μ, rho y * (a y-psi y) ≤ 0)
    (hobs : ∀ᵐ y ∂μ, psi y ≤ b y) :
    (∫ y, rho y * (a y-b y) ∂μ) =
      (∫ y, rho y * (a y-psi y) ∂μ) -
        (∫ y, rho y * (b y-psi y) ∂μ) ∧
    (∫ y, rho y * (a y-b y) ∂μ) ≤ 0 := by
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have ha : Integrable (fun y => rho y * (a y-psi y)) μ :=
    (Lp.memLp rho).integrable_mul ((Lp.memLp a).sub (Lp.memLp psi))
  have hb : Integrable (fun y => rho y * (b y-psi y)) μ :=
    (Lp.memLp rho).integrable_mul ((Lp.memLp b).sub (Lp.memLp psi))
  constructor
  · calc
      (∫ y, rho y * (a y-b y) ∂μ) =
          ∫ y, (rho y * (a y-psi y) - rho y * (b y-psi y)) ∂μ := by
            apply integral_congr_ae
            filter_upwards with y
            ring
      _ = _ := integral_sub ha hb
  · apply integral_nonpos_of_ae
    filter_upwards [hrho, hprod, hobs] with y hy hp ho
    change rho y * (a y-b y) ≤ 0
    have h : 0 ≤ rho y * (b y-psi y) := mul_nonneg hy (sub_nonneg.mpr ho)
    nlinarith only [hp, h]


private theorem cData_C12_step2_penalty_on_map {X α : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace α] (μ : Measure α) (p : PParabolic.Exponent)
    (P : X →L[ℝ] Lp ℝ p.q μ) (u u₀ : X)
    (rho : Lp ℝ p.dual.q μ) (psi : Lp ℝ p.q μ)
    (rawrho rawpsi : α → ℝ)
    (hrho : (rho : α → ℝ) =ᵐ[μ] rawrho)
    (hpsi : (psi : α → ℝ) =ᵐ[μ] rawpsi)
    (hpos : ∀ᵐ y ∂μ, 0 ≤ rawrho y)
    (hprod : ∀ᵐ y ∂μ, rawrho y * (P u y-rawpsi y) ≤ 0)
    (hobs : ∀ᵐ y ∂μ, rawpsi y ≤ P u₀ y) :
    (∫ y, rawrho y * P (u-u₀) y ∂μ) =
      (∫ y, rawrho y * (P u y-rawpsi y) ∂μ) -
        (∫ y, rawrho y * (P u₀ y-rawpsi y) ∂μ) ∧
    (∫ y, rawrho y * P (u-u₀) y ∂μ) ≤ 0 := by
  let _ : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  have hp : ∀ᵐ y ∂μ, 0 ≤ rho y := by
    filter_upwards [hrho, hpos] with y hr hp
    exact hr ▸ hp
  have hprod' : ∀ᵐ y ∂μ, rho y * (P u y-psi y) ≤ 0 := by
    filter_upwards [hrho, hpsi, hprod] with y hr hs hp
    rw [hr, hs]
    exact hp
  have hobs' : ∀ᵐ y ∂μ, psi y ≤ P u₀ y := by
    filter_upwards [hpsi, hobs] with y hs ho
    exact hs.symm ▸ ho
  have hpairs := cData_C12_step2_penalty_pairing μ p rho (P u) (P u₀) psi hp hprod' hobs'
  have hzero : (∫ y, rawrho y * P (u-u₀) y ∂μ) =
      ∫ y, rho y * (P u y-P u₀ y) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hrho, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step2_map_sub_ae μ P u u₀] with y hr hs
    rw [← hr, hs]
  have hfirst : (∫ y, rho y * (P u y-psi y) ∂μ) =
      ∫ y, rawrho y * (P u y-rawpsi y) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hrho, hpsi] with y hr hs
    rw [hr, hs]
  have hsecond : (∫ y, rho y * (P u₀ y-psi y) ∂μ) =
      ∫ y, rawrho y * (P u₀ y-rawpsi y) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hrho, hpsi] with y hr hs
    rw [hr, hs]
  exact ⟨hzero.trans (hpairs.1.trans (congrArg₂ (fun x y : ℝ => x-y) hfirst hsecond)),
    hzero.le.trans hpairs.2⟩


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step2_penalty_on_map_top {X α : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (p : PParabolic.Exponent)
    (P : X →L[ℝ] Lp ℝ p.q μ) (u u₀ : X)
    (rho : Lp ℝ ∞ μ) (psi : α → ℝ) (hpsi : MemLp psi ∞ μ)
    (hpos : ∀ᵐ y ∂μ, 0 ≤ rho y)
    (hprod : ∀ᵐ y ∂μ, rho y * (P u y-psi y) ≤ 0)
    (hobs : ∀ᵐ y ∂μ, psi y ≤ P u₀ y) :
    (∫ y, rho y * P (u-u₀) y ∂μ) =
      (∫ y, rho y * (P u y-psi y) ∂μ) -
        (∫ y, rho y * (P u₀ y-psi y) ∂μ) ∧
    (∫ y, rho y * P (u-u₀) y ∂μ) ≤ 0 := by
  have hr : MemLp (rho : α → ℝ) p.dual.q μ := (Lp.memLp rho).mono_exponent le_top
  have hs : MemLp psi p.q μ := hpsi.mono_exponent le_top
  let rho' : Lp ℝ p.dual.q μ := hr.toLp rho
  let psi' : Lp ℝ p.q μ := hs.toLp psi
  exact Wiener.Resolutivity.Obstacle.cData_C12_step2_penalty_on_map μ p P u u₀ rho' psi' rho psi
    hr.coeFn_toLp hs.coeFn_toLp hpos hprod hobs


private theorem cData_C12_step2_energy_limsup {f q r g : ℕ → ℝ}
    (hq : Tendsto q atTop (𝓝 0)) (hr : Tendsto r atTop (𝓝 0))
    (hg : Tendsto g atTop (𝓝 0))
    (hlow : ∃ C : ℝ, ∀ᶠ k in atTop, C ≤ f k)
    (hupper : ∀ k, f k ≤ q k - r k + g k) :
    Filter.limsup f atTop ≤ 0 := by
  have ht : Tendsto (fun k => q k-r k+g k) atTop (𝓝 0) := by
    simpa only [sub_self, add_zero] using (hq.sub hr).add hg
  obtain ⟨C, hC⟩ := hlow
  have hc : atTop.IsCoboundedUnder (· ≤ ·) f :=
    isCoboundedUnder_le_of_eventually_le atTop hC
  exact (limsup_le_limsup (Eventually.of_forall hupper) hc
    ht.isBoundedUnder_le).trans_eq ht.limsup_eq

private theorem cData_C12_step2_split_test_equation {α : Type*} [MeasurableSpace α] {n : ℕ}
    (μ : Measure α) (p : PParabolic.Exponent)
    (xi : Lp (PParabolic.HilbertVec n) p.dual.q μ) (eta : Lp (PParabolic.HilbertVec n) p.q μ)
    (rho : Lp ℝ p.dual.q μ) (v : Lp ℝ p.q μ) (D Q : ℝ)
    (hEq : D + (∫ y, (inner ℝ (xi y) (eta y) - rho y * v y) ∂μ) = Q) :
    D + PParabolic.Analysis.Internal.fluxLpPairing p xi eta - (∫ y, rho y * v y ∂μ) = Q := by
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hf : Integrable (fun y => inner ℝ (xi y) (eta y)) μ :=
    PParabolic.Analysis.Internal.integrable_dual_inner p (Lp.memLp xi) (Lp.memLp eta)
  have hr : Integrable (fun y => rho y * v y) μ :=
    (Lp.memLp rho).integrable_mul (Lp.memLp v)
  rw [integral_sub hf hr] at hEq
  rw [PParabolic.Analysis.Internal.fluxLpPairing_apply]
  linarith only [hEq]


private theorem cData_C12_step2_source_test_equation {α : Type*} [MeasurableSpace α] {n : ℕ}
    (μ : Measure α) (p : PParabolic.Exponent)
    (xi : Lp (PParabolic.HilbertVec n) p.dual.q μ) (eta : Lp (PParabolic.HilbertVec n) p.q μ)
    (rho : Lp ℝ p.dual.q μ) (v : Lp ℝ p.q μ)
    (rawFlux : α → PParabolic.HilbertVec n) (rawBeta : α → ℝ)
    (hxi : (xi : α → PParabolic.HilbertVec n) =ᵐ[μ] rawFlux)
    (hrho : (rho : α → ℝ) =ᵐ[μ] fun y => -rawBeta y)
    (D Q : ℝ)
    (hEq : D + (∫ y, (inner ℝ (rawFlux y) (eta y) + rawBeta y * v y) ∂μ) = Q) :
    D + PParabolic.Analysis.Internal.fluxLpPairing p xi eta - (∫ y, rho y * v y ∂μ) = Q := by
  have hi : (∫ y, (inner ℝ (rawFlux y) (eta y) + rawBeta y * v y) ∂μ) =
      ∫ y, (inner ℝ (xi y) (eta y) - rho y * v y) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hxi, hrho] with y hx hr
    rw [← hx]
    have hb : rawBeta y = -rho y := by linarith only [hr]
    rw [hb]
    ring
  have he : D + (∫ y, (inner ℝ (xi y) (eta y) - rho y * v y) ∂μ) = Q := by
    rw [← hi]
    exact hEq
  exact cData_C12_step2_split_test_equation μ p xi eta rho v D Q he


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step2_source_test_equation_top {α : Type*} [MeasurableSpace α] {n : ℕ}
    (μ : Measure α) [IsFiniteMeasure μ] (p : PParabolic.Exponent)
    (xi : Lp (PParabolic.HilbertVec n) p.dual.q μ) (eta : Lp (PParabolic.HilbertVec n) p.q μ)
    (rho : Lp ℝ ∞ μ) (v : Lp ℝ p.q μ)
    (rawFlux : α → PParabolic.HilbertVec n) (rawBeta : α → ℝ)
    (hxi : (xi : α → PParabolic.HilbertVec n) =ᵐ[μ] rawFlux)
    (hrho : (rho : α → ℝ) =ᵐ[μ] fun y => -rawBeta y)
    (D Q : ℝ)
    (hEq : D + (∫ y, (inner ℝ (rawFlux y) (eta y) + rawBeta y * v y) ∂μ) = Q) :
    D + PParabolic.Analysis.Internal.fluxLpPairing p xi eta - (∫ y, rho y * v y ∂μ) = Q := by
  have hr : MemLp (rho : α → ℝ) p.dual.q μ := (Lp.memLp rho).mono_exponent le_top
  let rho' : Lp ℝ p.dual.q μ := hr.toLp rho
  have hrr : (rho' : α → ℝ) =ᵐ[μ] rho := hr.coeFn_toLp
  have he := Wiener.Resolutivity.Obstacle.cData_C12_step2_source_test_equation μ p xi eta rho' v rawFlux rawBeta hxi
    (hrr.trans hrho) D Q hEq
  have hi : (∫ y, rho' y * v y ∂μ) = ∫ y, rho y * v y ∂μ := by
    apply integral_congr_ae
    filter_upwards [hrr] with y hy
    exact congrArg (fun z : ℝ => z * v y) hy
  rw [hi] at he
  exact he


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step2_endpoint_weak_lsc {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (U : ℕ → H) (V : H)
    (hweak : ∀ L : StrongDual ℝ H,
      Tendsto (fun k => L (U k)) atTop (𝓝 (L V))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ‖V‖ ^ 2 ≤ ‖U k‖ ^ 2 + ε := by
  let L : StrongDual ℝ H := innerSL ℝ V
  have hh := hweak L
  have hi : Tendsto (fun k => inner ℝ (U k) V) atTop (𝓝 (inner ℝ V V)) := by
    have hEq (x : H) : L x = inner ℝ x V := by
      change inner ℝ V x = inner ℝ x V
      exact (real_inner_comm V x).symm
    simpa only [hEq] using hh
  intro ε hε
  have he := hi.eventually (lt_mem_nhds (show inner ℝ V V - ε / 2 < inner ℝ V V by
    linarith only [hε]))
  filter_upwards [he] with k hk
  rw [real_inner_self_eq_norm_sq] at hk
  have hn := sq_nonneg ‖U k - V‖
  rw [norm_sub_sq_real] at hn
  linarith only [hk, hn]


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step2_endpoint_weak_liminf {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (U : ℕ → H) (V : H)
    (hweak : ∀ L : StrongDual ℝ H,
      Tendsto (fun k => L (U k)) atTop (𝓝 (L V)))
    (C : ℝ) (hC : ∀ k, ‖U k‖ ≤ C) :
    ‖V‖ ^ 2 ≤ Filter.liminf (fun k => ‖U k‖ ^ 2) atTop := by
  have hbound : ∀ k, ‖U k‖ ^ 2 ≤ C ^ 2 := fun k =>
    pow_le_pow_left₀ (norm_nonneg _) (hC k) 2
  have hc : atTop.IsCoboundedUnder (· ≥ ·) (fun k => ‖U k‖ ^ 2) :=
    isCoboundedUnder_ge_of_le atTop hbound
  apply le_of_forall_lt_imp_le_of_dense
  intro z hz
  have he : 0 < (‖V‖ ^ 2-z) / 2 := by linarith only [hz]
  have hevent := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step2_endpoint_weak_lsc U V hweak _ he
  apply le_liminf_of_le hc
  filter_upwards [hevent] with k hk
  linarith only [hz, hk]


theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step2_diagonal_limsup_from_test
    {X α : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace α] {n : ℕ} (p : PParabolic.Exponent) (μ : Measure α)
    (G : X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q μ)
    (xi : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q μ)
    (u : ℕ → X) (u₀ : X) (C : ℝ) (hC : 0 ≤ C)
    (hxi : ∀ᶠ k in atTop, ‖xi k‖ ≤ C)
    (hu : ∀ᶠ k in atTop, ‖u k‖ ≤ C)
    (D E q r cross : ℕ → ℝ)
    (hq : Tendsto q atTop (𝓝 0)) (hcross : Tendsto cross atTop (𝓝 0))
    (hEq : ∀ k, D k + PParabolic.Analysis.Internal.fluxLpPairing p (xi k) (G (u k-u₀)) - r k = q k)
    (hE : ∀ k, D k = E k + cross k) (hEpos : ∀ k, 0 ≤ E k)
    (hr : ∀ k, r k ≤ 0) :
    Filter.limsup (fun k => PParabolic.Analysis.Internal.fluxLpPairing p (xi k) (G (u k-u₀))) atTop ≤ 0 := by
  have hlower := Wiener.Resolutivity.Obstacle.cData_C12_step2_flux_pairing_lower_bound p μ G xi u u₀ C hC hxi hu
  apply Wiener.Resolutivity.Obstacle.cData_C12_step2_energy_limsup hq hcross tendsto_const_nhds hlower
  intro k
  have heq := hEq k
  have hd := hE k
  have hp := hEpos k
  have hn := hr k
  linarith only [heq, hd, hp, hn]



end Wiener.Resolutivity.Obstacle

end
