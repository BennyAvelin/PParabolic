/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import PParabolic.Analysis.BochnerFoundations.WeakCompactness
import PParabolic.Analysis.LpDuality.Representation
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import PParabolic.Existence.Rothe.Legacy.EulerCellOperator
public import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity
import PParabolic.FunctionSpaces.Lp.FiniteTargetLpReflexivity
import PParabolic.Analysis.BidualTransfer
import PParabolic.FunctionSpaces.ParabolicSobolev.Reflexive
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


/-! Generic compactness helpers for common weak subsequences and bounded scalar
weak-star reactions. -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

namespace Wiener.Resolutivity.Obstacle

open Wiener

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.proveRN155bHolderConjugate (p : PParabolic.Exponent) :
    ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.proveRN155bDualQFact (p : PParabolic.Exponent) : Fact (1 ≤ p.dual.q) :=
  ⟨p.dual.q_one_lt.le⟩

@[instance_reducible] def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedAddCommGroup
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD)
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance

@[instance_reducible] def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedSpace
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ (PParabolic.MixedGraph p hD) ℝ
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD).toSeminormedAddCommGroup
    inferInstance inferInstance inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

@[instance_reducible] def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11DualLpNormedAddCommGroup
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) :
    NormedAddCommGroup
      (Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.timeMeasure T)) :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) inferInstance
    p.dual.q (PParabolic.FunctionSpaces.timeMeasure T) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedAddCommGroup p hD)
    ⟨p.dual.q_one_lt.le⟩

@[instance_reducible] def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11DualLpNormedSpace
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) (T : ℝ) :
    NormedSpace ℝ
      (Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.timeMeasure T)) :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p hD)) inferInstance
    p.dual.q (PParabolic.FunctionSpaces.timeMeasure T) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedAddCommGroup p hD) ℝ
    inferInstance (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedSpace p hD) ⟨p.dual.q_one_lt.le⟩

instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11XStarNormedAddCommGroup
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.XStar :=
  @Lp.instNormedAddCommGroup ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.dual.q_one_lt.le⟩

instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11XStarNormedSpace
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.XStar :=
  @Lp.instNormedSpace ℝ (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ℝ
    inferInstance
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    ⟨p.dual.q_one_lt.le⟩

/-- Three bounded sequences in reflexive Banach spaces admit one common
subsequence on which all continuous linear tests converge. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.exists_common_weak_subsequence_three
    {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (x : ℕ → X) (y : ℕ → Y) (z : ℕ → Z)
    (hxBound : ∃ C : ℝ, ∀ k, ‖x k‖ ≤ C)
    (hyBound : ∃ C : ℝ, ∀ k, ‖y k‖ ≤ C)
    (hzBound : ∃ C : ℝ, ∀ k, ‖z k‖ ≤ C) :
    ∃ xlim : X, ∃ ylim : Y, ∃ zlim : Z, ∃ σ : ℕ → ℕ,
      StrictMono σ ∧
      (∀ L : StrongDual ℝ X,
        Tendsto (fun k => L (x (σ k))) atTop (𝓝 (L xlim))) ∧
      (∀ L : StrongDual ℝ Y,
        Tendsto (fun k => L (y (σ k))) atTop (𝓝 (L ylim))) ∧
      (∀ L : StrongDual ℝ Z,
        Tendsto (fun k => L (z (σ k))) atTop (𝓝 (L zlim))) := by
  obtain ⟨xlim, σ, hσ, hxWeak, _⟩ :=
    PParabolic.Analysis.Internal.BochnerFoundations.exists_reflexive_weak_subsequence hX x hxBound
  obtain ⟨ylim, τ, hτ, hyWeak, _⟩ :=
    PParabolic.Analysis.Internal.BochnerFoundations.exists_reflexive_weak_subsequence hY
      (fun k => y (σ k)) ⟨hyBound.choose, fun k => hyBound.choose_spec (σ k)⟩
  let ρ : ℕ → ℕ := σ ∘ τ
  obtain ⟨zlim, κ, hκ, hzWeak, _⟩ :=
    PParabolic.Analysis.Internal.BochnerFoundations.exists_reflexive_weak_subsequence hZ
      (fun k => z (ρ k)) ⟨hzBound.choose, fun k => hzBound.choose_spec (ρ k)⟩
  let θ : ℕ → ℕ := ρ ∘ κ
  refine ⟨xlim, ylim, zlim, θ, (hσ.comp hτ).comp hκ, ?_, ?_, ?_⟩
  · intro L
    have h := (hxWeak L).comp hτ.tendsto_atTop
    have h' := h.comp hκ.tendsto_atTop
    change Tendsto (fun k => L (x (σ (τ (κ k))))) atTop (𝓝 (L xlim)) at h'
    exact h'
  · intro L
    have h := (hyWeak L).comp hκ.tendsto_atTop
    change Tendsto (fun k => L (y (σ (τ (κ k))))) atTop (𝓝 (L ylim)) at h
    exact h
  · intro L
    change Tendsto (fun k => L (z (ρ (κ k)))) atTop (𝓝 (L zlim))
    exact hzWeak L

/-- A bounded order interval in scalar `L∞` is sequentially compact for the
weak-star topology represented by its integrals against the original `L¹` space.
The reaction order bounds are retained by the limit. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.exists_weakStar_subsequence_of_order_interval
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [IsSeparable μ]
    (h : Lp ℝ (∞ : ℝ≥0∞) μ)
    (f : ℕ → Lp ℝ (∞ : ℝ≥0∞) μ)
    (hf : ∀ k, 0 ≤ f k ∧ f k ≤ h) :
    ∃ g : Lp ℝ (∞ : ℝ≥0∞) μ, ∃ σ : ℕ → ℕ,
      StrictMono σ ∧ 0 ≤ g ∧ g ≤ h ∧
      ∀ v : Lp ℝ 1 μ,
        Tendsto (fun k => ∫ x, f (σ k) x * v x ∂μ) atTop
          (𝓝 (∫ x, g x * v x ∂μ)) := by
  classical
  have : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let pairing : Lp ℝ (∞ : ℝ≥0∞) μ →L[ℝ] Lp ℝ 1 μ →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ (∞ : ℝ≥0∞) 1
  have hhNonneg : 0 ≤ h := le_trans (hf 0).1 (hf 0).2
  have hnorm (k : ℕ) : ‖f k‖ ≤ ‖h‖ := by
    have hae : ∀ᵐ x ∂μ, ‖f k x‖ ≤ ‖h x‖ := by
      filter_upwards [Lp.coeFn_nonneg (f k) |>.mpr (hf k).1,
        Lp.coeFn_nonneg h |>.mpr hhNonneg, Lp.coeFn_le (f k) h |>.mpr (hf k).2] with x hfk hh hle
      rw [Real.norm_eq_abs, abs_of_nonneg hfk, Real.norm_eq_abs, abs_of_nonneg hh]
      exact hle
    rw [Lp.norm_def, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp h).eLpNorm_ne_top (eLpNorm_mono_ae hae)
  let radius : ℝ := ‖pairing‖ * ‖h‖
  have hradius : 0 ≤ radius := mul_nonneg (norm_nonneg pairing) (norm_nonneg h)
  have hpairingBound (k : ℕ) : ‖pairing (f k)‖ ≤ radius := by
    calc
      ‖pairing (f k)‖ ≤ ‖pairing‖ * ‖f k‖ := pairing.le_opNorm (f k)
      _ ≤ ‖pairing‖ * ‖h‖ := mul_le_mul_of_nonneg_left (hnorm k) (norm_nonneg pairing)
      _ = radius := rfl
  let functionals : ℕ → WeakDual ℝ (Lp ℝ 1 μ) :=
    fun k => StrongDual.toWeakDual (pairing (f k))
  let ball : Set (WeakDual ℝ (Lp ℝ 1 μ)) :=
    (WeakDual.toStrongDual) ⁻¹' Metric.closedBall
      (0 : StrongDual ℝ (Lp ℝ 1 μ)) radius
  have hball : ∀ k, functionals k ∈ ball := by
    intro k
    change dist (WeakDual.toStrongDual (functionals k)) 0 ≤ radius
    rw [show WeakDual.toStrongDual (functionals k) = pairing (f k) from rfl,
      dist_eq_norm, sub_zero]
    exact hpairingBound k
  obtain ⟨z, hzball, σ, hσ, hzlim⟩ :=
    (WeakDual.isSeqCompact_closedBall ℝ (Lp ℝ 1 μ) 0 radius) hball
  let T : Lp ℝ 1 μ →L[ℝ] ℝ := WeakDual.toStrongDual z
  have hTball : dist (WeakDual.toStrongDual z) 0 ≤ radius := hzball
  have hTbound : ‖T‖ ≤ radius := by
    simpa only [dist_eq_norm, sub_zero, T] using hTball
  obtain ⟨w, hwMeas, hwInt, hwSet⟩ :=
    PParabolic.Analysis.Internal.LpDuality.exists_integrable_indicator_representation
      (p := (1 : ℝ≥0∞)) (by norm_num) (by norm_num) T
  have hIntH : Integrable (h : α → ℝ) μ :=
    MemLp.integrable (by norm_num : 1 ≤ (1 : ℝ≥0∞))
      ((Lp.memLp h).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ ∞))
  have hFInt (k : ℕ) : Integrable (f k : α → ℝ) μ :=
    MemLp.integrable (by norm_num : 1 ≤ (1 : ℝ≥0∞))
      ((Lp.memLp (f k)).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ ∞))
  have hPairInd (u : Lp ℝ (∞ : ℝ≥0∞) μ) (s : Set α) (hs : MeasurableSet s)
      : pairing u (indicatorConstLp 1 hs (measure_ne_top μ s) 1) =
          ∫ x in s, u x ∂μ := by
    let indicator : Lp ℝ 1 μ := indicatorConstLp 1 hs (measure_ne_top μ s) 1
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    change ∫ x, u x * indicator x ∂μ = _
    calc
      ∫ x, u x * indicator x ∂μ = ∫ x, s.indicator (fun x => u x) x ∂μ := by
        apply integral_congr_ae
        filter_upwards [indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (μ := μ)
          (s := s) (hs := hs) (hμs := measure_ne_top μ s) (c := (1 : ℝ))] with x hi
        change (indicatorConstLp (1 : ℝ≥0∞) hs (measure_ne_top μ s) (1 : ℝ) : α → ℝ) x = _ at hi
        rw [hi]
        by_cases hx : x ∈ s <;> simp [Set.indicator, hx]
      _ = ∫ x in s, u x ∂μ := integral_indicator hs
  have hSetLower (s : Set α) (hs : MeasurableSet s) :
      0 ≤ ∫ x in s, w x ∂μ := by
    let indicator := indicatorConstLp (1 : ℝ≥0∞) hs (measure_ne_top μ s) (1 : ℝ)
    have heval : Tendsto (fun k => pairing (f (σ k)) indicator) atTop
        (𝓝 (T indicator)) := by
      have hev : Tendsto (fun k => functionals (σ k) indicator) atTop (𝓝 (z indicator)) :=
        ((WeakDual.eval_continuous indicator).tendsto z).comp hzlim
      simpa only [functionals, T, StrongDual.toWeakDual_apply,
        WeakDual.toStrongDual_apply] using hev
    have hpoint (k : ℕ) : 0 ≤ pairing (f (σ k)) indicator := by
      rw [hPairInd (f (σ k)) s hs]
      exact setIntegral_nonneg_of_ae
        (Lp.coeFn_nonneg (f (σ k)) |>.mpr (hf (σ k)).1)
    have hlim := ge_of_tendsto heval (Eventually.of_forall hpoint)
    rw [hwSet s hs] at hlim
    exact hlim
  have hSetUpper (s : Set α) (hs : MeasurableSet s) :
      ∫ x in s, w x ∂μ ≤ ∫ x in s, h x ∂μ := by
    let indicator := indicatorConstLp (1 : ℝ≥0∞) hs (measure_ne_top μ s) (1 : ℝ)
    have heval : Tendsto (fun k => pairing (f (σ k)) indicator) atTop
        (𝓝 (T indicator)) := by
      have hev : Tendsto (fun k => functionals (σ k) indicator) atTop (𝓝 (z indicator)) :=
        ((WeakDual.eval_continuous indicator).tendsto z).comp hzlim
      simpa only [functionals, T, StrongDual.toWeakDual_apply,
        WeakDual.toStrongDual_apply] using hev
    have hpoint (k : ℕ) : pairing (f (σ k)) indicator ≤ ∫ x in s, h x ∂μ := by
      rw [hPairInd (f (σ k)) s hs]
      exact setIntegral_mono_ae
        (hFInt (σ k)).integrableOn hIntH.integrableOn
        (Lp.coeFn_le (f (σ k)) h |>.mpr (hf (σ k)).2)
    have hlim := le_of_tendsto heval (Eventually.of_forall hpoint)
    rw [hwSet s hs] at hlim
    exact hlim
  have hwNonneg : 0 ≤ᵐ[μ] w :=
    ae_nonneg_of_forall_setIntegral_nonneg hwInt (fun s hs hμs =>
      hSetLower s hs)
  have hwLeH : w ≤ᵐ[μ] h := by
    apply ae_le_of_forall_setIntegral_le hwInt hIntH
    intro s hs hmu
    exact hSetUpper s hs
  have hwNorm : ∀ᵐ x ∂μ, ‖w x‖ ≤ h x := by
    filter_upwards [hwNonneg, hwLeH] with x hw0 hwh
    rw [Real.norm_eq_abs, abs_of_nonneg hw0]
    exact hwh
  have hwMem : MemLp w (∞ : ℝ≥0∞) μ :=
    (Lp.memLp h).mono' hwMeas.aestronglyMeasurable hwNorm
  let g : Lp ℝ (∞ : ℝ≥0∞) μ := hwMem.toLp w
  have hgw : (g : α → ℝ) =ᵐ[μ] w := MemLp.coeFn_toLp hwMem
  have hgOrder : 0 ≤ g ∧ g ≤ h := by
    constructor
    · apply (Lp.coeFn_nonneg g).mp
      filter_upwards [hwNonneg, hgw] with x hx hxeq
      simpa [hxeq] using hx
    · apply (Lp.coeFn_le g h).mp
      filter_upwards [hwLeH, hgw] with x hx hxeq
      simpa [hxeq] using hx
  have hpairRep : T = pairing g := by
    apply ContinuousLinearMap.ext
    intro v
    refine (Lp.simpleFunc.denseRange (E := ℝ) (μ := μ)
      (by norm_num : (1 : ℝ≥0∞) ≠ ∞)).induction_on v
      (isClosed_eq T.continuous (pairing g).continuous) ?_
    intro s
    have hsimp := PParabolic.Analysis.Internal.LpDuality.pairing_simple
      (p := (1 : ℝ≥0∞)) (μ := μ) (by norm_num) (by norm_num)
      T w hwInt hwSet s
    calc
      T (s : Lp ℝ 1 μ) = ∫ x, w x * Lp.simpleFunc.toSimpleFunc s x ∂μ := hsimp
      _ = ∫ x, g x * (s : Lp ℝ 1 μ) x ∂μ := by
        apply integral_congr_ae
        filter_upwards [hgw, Lp.simpleFunc.toSimpleFunc_eq_toFun s] with x hg hsx
        rw [hg, hsx]
      _ = pairing g (s : Lp ℝ 1 μ) := by
        symm
        exact ContinuousLinearMap.lpPairing_eq_integral
          (ContinuousLinearMap.mul ℝ ℝ) g (s : Lp ℝ 1 μ)
  refine ⟨g, σ, hσ, hgOrder.1, hgOrder.2, ?_⟩
  intro v
  have hev : Tendsto (fun k => pairing (f (σ k)) v) atTop (𝓝 (T v)) := by
    have h : Tendsto (fun k => functionals (σ k) v) atTop (𝓝 (z v)) :=
      ((WeakDual.eval_continuous v).tendsto z).comp hzlim
    simpa only [functionals, T, StrongDual.toWeakDual_apply,
      WeakDual.toStrongDual_apply] using h
  have hrep : T v = pairing g v := congrArg (fun L : Lp ℝ 1 μ →L[ℝ] ℝ => L v) hpairRep
  have hpairConv : Tendsto (fun k => ∫ x, f (σ k) x * v x ∂μ) atTop
      (𝓝 (T v)) := by
    have hseq : (fun k => pairing (f (σ k)) v) =
        fun k => ∫ x, f (σ k) x * v x ∂μ := by
      funext k
      rw [ContinuousLinearMap.lpPairing_eq_integral]
      apply integral_congr_ae
      filter_upwards with x
      rfl
    rw [← hseq]
    exact hev
  have hlimit : T v = ∫ x, g x * v x ∂μ := by
    calc
      T v = pairing g v := hrep
      _ = ∫ x, g x * v x ∂μ :=
        ContinuousLinearMap.lpPairing_eq_integral (ContinuousLinearMap.mul ℝ ℝ) g v
  simpa only [hlimit] using hpairConv

/-- One subsequence works simultaneously for three reflexive weak limits and
an order-bounded scalar weak-star limit. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.exists_common_weak_and_weakStar_ordered_subsequence
    {X Y Z α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [IsSeparable μ]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (x : ℕ → X) (y : ℕ → Y) (z : ℕ → Z)
    (hxBound : ∃ C : ℝ, ∀ k, ‖x k‖ ≤ C)
    (hyBound : ∃ C : ℝ, ∀ k, ‖y k‖ ≤ C)
    (hzBound : ∃ C : ℝ, ∀ k, ‖z k‖ ≤ C)
    (h : Lp ℝ (∞ : ℝ≥0∞) μ)
    (f : ℕ → Lp ℝ (∞ : ℝ≥0∞) μ)
    (hf : ∀ k, 0 ≤ f k ∧ f k ≤ h) :
    ∃ xlim : X, ∃ ylim : Y, ∃ zlim : Z,
    ∃ glim : Lp ℝ (∞ : ℝ≥0∞) μ, ∃ σ : ℕ → ℕ,
      StrictMono σ ∧
      (∀ L : StrongDual ℝ X,
        Tendsto (fun k => L (x (σ k))) atTop (𝓝 (L xlim))) ∧
      (∀ L : StrongDual ℝ Y,
        Tendsto (fun k => L (y (σ k))) atTop (𝓝 (L ylim))) ∧
      (∀ L : StrongDual ℝ Z,
        Tendsto (fun k => L (z (σ k))) atTop (𝓝 (L zlim))) ∧
      0 ≤ glim ∧ glim ≤ h ∧
      ∀ v : Lp ℝ 1 μ,
        Tendsto (fun k => ∫ a, f (σ k) a * v a ∂μ) atTop
          (𝓝 (∫ a, glim a * v a ∂μ)) := by
  obtain ⟨xlim, ylim, zlim, ρ, hρ, hxweak, hyweak, hzweak⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.exists_common_weak_subsequence_three hX hY hZ x y z
      hxBound hyBound hzBound
  obtain ⟨glim, τ, hτ, hglim0, hglimh, hglimweak⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.exists_weakStar_subsequence_of_order_interval h
      (fun k => f (ρ k)) (fun k => hf (ρ k))
  let σ : ℕ → ℕ := ρ ∘ τ
  refine ⟨xlim, ylim, zlim, glim, σ, hρ.comp hτ, ?_, ?_, ?_,
    hglim0, hglimh, ?_⟩
  · intro L
    have h := (hxweak L).comp hτ.tendsto_atTop
    change Tendsto (fun k => L (x (ρ (τ k)))) atTop (𝓝 (L xlim)) at h
    exact h
  · intro L
    have h := (hyweak L).comp hτ.tendsto_atTop
    change Tendsto (fun k => L (y (ρ (τ k)))) atTop (𝓝 (L ylim)) at h
    exact h
  · intro L
    have h := (hzweak L).comp hτ.tendsto_atTop
    change Tendsto (fun k => L (z (ρ (τ k)))) atTop (𝓝 (L zlim)) at h
    exact h
  · intro v
    have h := hglimweak v
    change Tendsto (fun k => ∫ a, f (ρ (τ k)) a * v a ∂μ) atTop
      (𝓝 (∫ a, glim a * v a ∂μ)) at h
    exact h



/-- The real interval with restricted Lebesgue measure is isometric to the
project's subtype interval measure, by the actual inclusion and its inverse on
`(0,T)`. -/
private noncomputable def cDataTimeLp_isometry_to_interval
    {p : PParabolic.Exponent} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (hT : 0 < T) :
    Lp E p.q (PParabolic.FunctionSpaces.timeMeasure T) ≃ₗᵢ[ℝ]
      Lp E p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
  let e := PParabolic.FunctionSpaces.Evolution.Time 0 T
  let val : e → ℝ := Subtype.val
  let valMeasure : MeasurePreserving val
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) (PParabolic.FunctionSpaces.timeMeasure T) := by
    refine ⟨measurable_subtype_coe, ?_⟩
    change Measure.map (Subtype.val : Set.Ioo (0 : ℝ) T → ℝ)
      (volume.comap (Subtype.val : Set.Ioo (0 : ℝ) T → ℝ)) = volume.restrict (Set.Ioo 0 T)
    exact map_comap_subtype_coe measurableSet_Ioo volume
  let valBack : ℝ → ℝ := fun t => if t ∈ Set.Ioo (0 : ℝ) T then t else T / 2
  have hvalBackMeas : Measurable valBack := by
    exact measurable_id.piecewise measurableSet_Ioo measurable_const
  have hvalBackMem : ∀ t, valBack t ∈ Set.Ioo (0 : ℝ) T := by
    intro t
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) T
    · have ht' : 0 < t ∧ t < T := by simpa only [Set.mem_Ioo] using ht
      simp [valBack, Set.mem_Ioo, ht'.1, ht'.2]
    · have ht' : ¬ (0 < t ∧ t < T) := by simpa only [Set.mem_Ioo] using ht
      have hhalf : 0 < T / 2 ∧ T / 2 < T := by constructor <;> linarith
      simpa [valBack, Set.mem_Ioo, ht'] using hhalf
  let back : ℝ → e := fun t => ⟨valBack t, hvalBackMem t⟩
  have hbackMeas : Measurable back := hvalBackMeas.subtype_mk
  have hbackVal (t : e) : back t.val = t := by
    have htmem : t.val ∈ Set.Ioo (0 : ℝ) T := t.property
    have ht : 0 < t.val ∧ t.val < T := by
      simpa only [Set.mem_Ioo] using htmem
    apply Subtype.ext
    simp [back, valBack, Set.mem_Ioo, ht.1, ht.2]
  let backMeasure : MeasurePreserving back (PParabolic.FunctionSpaces.timeMeasure T)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) := by
    refine ⟨hbackMeas, ?_⟩
    have hmapVal : Measure.map val (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) =
        PParabolic.FunctionSpaces.timeMeasure T := valMeasure.map_eq
    rw [← hmapVal, Measure.map_map hbackMeas measurable_subtype_coe]
    have hcomp : back ∘ val = id := by
      funext t
      exact hbackVal t
    rw [hcomp, Measure.map_id]
  letI : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  let forward : Lp E p.q (PParabolic.FunctionSpaces.timeMeasure T) →ₗᵢ[ℝ]
      Lp E p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) :=
    Lp.compMeasurePreservingₗᵢ ℝ val valMeasure
  let backward : Lp E p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) →ₗᵢ[ℝ]
      Lp E p.q (PParabolic.FunctionSpaces.timeMeasure T) :=
    Lp.compMeasurePreservingₗᵢ ℝ back backMeasure
  have hforwardSurj : Function.Surjective forward := by
    intro f
    refine ⟨backward f, ?_⟩
    have houter := Lp.coeFn_compMeasurePreserving
      (f := val) (g := backward f) valMeasure
    have hinner := valMeasure.quasiMeasurePreserving.ae
      (Lp.coeFn_compMeasurePreserving (f := back) (g := f) backMeasure)
    have hback : (∀ᵐ t : e ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
        back (val t) = t) := by
      filter_upwards with t
      exact hbackVal t
    apply Lp.ext
    filter_upwards [houter, hinner, hback] with t hout hin hb
    calc
      (forward (backward f)) t = (backward f) (val t) := hout
      _ = f (back (val t)) := hin
      _ = f t := by rw [hb]
  exact LinearIsometryEquiv.ofSurjective forward hforwardSurj

private theorem cDataStrongDualReflexive {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ E)) := by
  intro B
  refine ⟨B.comp (NormedSpace.inclusionInDoubleDual ℝ E), ?_⟩
  apply ContinuousLinearMap.ext
  intro Z
  obtain ⟨x, rfl⟩ := hE Z
  rfl

private theorem cDataSourceTimeLpReflexiveOf
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : PParabolic.Exponent) [Fact (1 ≤ p.q)] (T : ℝ) (hT : 0 < T)
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (Lp E p.q (PParabolic.FunctionSpaces.timeMeasure T))) := by
  have htime := PParabolic.FunctionSpaces.Internal.BochnerFoundations.time_bochner_bidualevaluation_surjective
    hT p hE
  let e := cDataTimeLp_isometry_to_interval (p := p) (E := E) T hT
  exact PParabolic.Analysis.Internal.inclusionInDoubleDual_surjective_of_continuousLinearEquiv
    e.symm.toContinuousLinearEquiv htime

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11SourceTimeLpReflexive
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (T : ℝ) (hT : 0 < T) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ
      (Lp (PParabolic.MixedGraph p hD) p.q (PParabolic.FunctionSpaces.timeMeasure T))) := by
  exact @Wiener.Resolutivity.Obstacle.cDataSourceTimeLpReflexiveOf (PParabolic.MixedGraph p hD)
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD)
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD)
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD) p ⟨p.q_one_lt.le⟩ T hT
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_reflexive p hD)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11SourceTimeDualLpReflexive
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (T : ℝ) (hT : 0 < T) :
    Function.Surjective (@NormedSpace.inclusionInDoubleDual ℝ inferInstance
      (Lp (StrongDual ℝ (PParabolic.MixedGraph p hD)) p.dual.q (PParabolic.FunctionSpaces.timeMeasure T))
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11DualLpNormedAddCommGroup p hD T).toSeminormedAddCommGroup
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11DualLpNormedSpace p hD T)) := by
  have hV := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_reflexive p hD
  have hVdual := @Wiener.Resolutivity.Obstacle.cDataStrongDualReflexive
    (PParabolic.MixedGraph p hD)
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD)
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) hV
  have hdualComplete : CompleteSpace (StrongDual ℝ (PParabolic.MixedGraph p hD)) := by
    let : CompleteSpace (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD
    exact inferInstance
  exact @Wiener.Resolutivity.Obstacle.cDataSourceTimeLpReflexiveOf
    (StrongDual ℝ (PParabolic.MixedGraph p hD))
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedAddCommGroup p hD)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11GraphDualNormedSpace p hD) hdualComplete p.dual
    ⟨p.dual.q_one_lt.le⟩ T hT hVdual


end Wiener.Resolutivity.Obstacle
end
