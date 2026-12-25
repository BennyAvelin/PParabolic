/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.Rothe.Legacy.CData
public import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
public import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.ScalarPenaltyProperties
public import PParabolic.Existence.Rothe.Legacy.EulerOperator
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.Coercivity
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
import PParabolic.FunctionSpaces.ParabolicSobolev.SourceGraph
import PParabolic.Existence.Rothe.Legacy.EulerCellOperator
import PParabolic.Equation.Operator.FluxLpContinuity
import Mathlib.Analysis.LocallyConvex.Separation
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


/-! Preserve the source obstacle and pass the equation through jointly measurable product representatives. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace Wiener.Resolutivity.Obstacle

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.proveRN155s5CDataXStarNormedAddCommGroup
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup (Lp (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
      p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)) :=
  @Lp.instNormedAddCommGroup ℝ
    (StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
    (inferInstance : MeasurableSpace ℝ) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (inferInstance : NormedAddCommGroup
      (StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))))
    ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.proveRN155s5CDataXStarNormedSpace
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ (Lp (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
      p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)) :=
  @Lp.instNormedSpace ℝ
    (StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
    (inferInstance : MeasurableSpace ℝ) p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)
    (inferInstance : NormedAddCommGroup
      (StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))) ℝ
    (inferInstance : NormedField ℝ)
    (inferInstance : NormedSpace ℝ
      (StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))))
    ⟨p.dual.q_one_lt.le⟩

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.proveRN155s5CDataXStarModule
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ (Lp (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
      p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)) :=
  @NormedSpace.toModule ℝ
    (Lp (StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
      p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)) (inferInstance : NormedField ℝ)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.proveRN155s5CDataXStarNormedAddCommGroup d).toSeminormedAddCommGroup
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.proveRN155s5CDataXStarNormedSpace d)


private noncomputable def c11DualEvaluation
    {α : Type*} [MeasurableSpace α] {μ : Measure α} (p : PParabolic.Exponent)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : Lp V p.q μ) :
    Lp (StrongDual ℝ V) p.dual.q μ →L[ℝ] ℝ := by
  let proveRN155s4Holder : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  let B : V →L[ℝ] (StrongDual ℝ V →L[ℝ] ℝ) := ContinuousLinearMap.apply ℝ ℝ
  exact (B.lpPairing μ p.q p.dual.q) v

private theorem c11DualEvaluation_apply
    {α : Type*} [MeasurableSpace α] {μ : Measure α} (p : PParabolic.Exponent)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : Lp V p.q μ) (z : Lp (StrongDual ℝ V) p.dual.q μ) :
    c11DualEvaluation p v z = ∫ t, z t (v t) ∂μ := by
  rw [c11DualEvaluation]
  let proveRN155s4Holder : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  exact ContinuousLinearMap.lpPairing_eq_integral _ _ _

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_cData_dual_pairing_weak_limit
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (w : d.X)
    (fseq : ℕ → Lp (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))) p.dual.q
        (PParabolic.FunctionSpaces.timeMeasure d.T))
    (f : Lp (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))) p.dual.q
        (PParabolic.FunctionSpaces.timeMeasure d.T))
    (hweak : ∀ L : StrongDual ℝ
      (Lp (StrongDual ℝ
        (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))) p.dual.q
          (PParabolic.FunctionSpaces.timeMeasure d.T)),
      Tendsto (fun k => L (fseq k)) atTop (𝓝 (L f))) :
    Tendsto (fun k => ∫ t, fseq k t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) atTop
      (𝓝 (∫ t, f t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T)) := by
  let W : Lp (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) p.q
      (PParabolic.FunctionSpaces.timeMeasure d.T) := w
  let L : StrongDual ℝ
      (Lp (StrongDual ℝ (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)))
        p.dual.q (PParabolic.FunctionSpaces.timeMeasure d.T)) := Wiener.Resolutivity.Obstacle.c11DualEvaluation p W
  have hL (z : Lp (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))) p.dual.q
        (PParabolic.FunctionSpaces.timeMeasure d.T)) : L z =
      ∫ t, z t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T := by
    change Wiener.Resolutivity.Obstacle.c11DualEvaluation p W z = _
    exact Wiener.Resolutivity.Obstacle.c11DualEvaluation_apply p W z
  have h := hweak L
  simpa only [hL] using h

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_memLp_one_of_ae_eq
    {α E : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {q : ℝ≥0∞} {f g : α → E} [NormedAddCommGroup E]
    (hfg : f =ᵐ[μ] g) (hf : MemLp f q μ) (hq : 1 ≤ q) :
    MemLp g 1 μ :=
  (memLp_congr_ae hfg).mp (hf.mono_exponent hq)

private theorem mem_closed_convex_of_weak_tendsto
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [LocallyConvexSpace ℝ X]
    (S : Set X) (hSconvex : Convex ℝ S) (hSclosed : IsClosed S)
    (f : ℕ → X) (x : X)
    (hS : ∀ᶠ k in atTop, f k ∈ S)
    (hweak : ∀ L : StrongDual ℝ X,
      Tendsto (fun k => L (f k)) atTop (𝓝 (L x))) :
    x ∈ S := by
  by_contra hx
  obtain ⟨L, c, hbelow, habove⟩ :=
    geometric_hahn_banach_closed_point hSconvex hSclosed hx
  have hIoi : Set.Ioi c ∈ 𝓝 (L x) := isOpen_Ioi.mem_nhds habove
  have hnear : ∀ᶠ k in atTop, c < L (f k) := (hweak L).eventually hIoi
  have hfalse : ∀ᶠ k : ℕ in (atTop : Filter ℕ), False := by
    filter_upwards [hnear, hS] with k hknear hkmem
    have hcc : (c : ℝ) < c := lt_trans hknear (hbelow (f k) hkmem)
    exact (lt_irrefl c) hcc
  rcases hfalse.exists with ⟨k, hk⟩
  exact hk

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_obstacle_of_weak_values
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (f : ℕ → Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (x : Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (epsilon : ℕ → ℝ)
    (hepsilon : Tendsto epsilon atTop (𝓝 0))
    (hweak : ∀ L : StrongDual ℝ (Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
      Tendsto (fun k => L (f k)) atTop (𝓝 (L x)))
    (hbarrier : ∀ k, ∀ᵐ y ∂(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d),
      f k y ≥ d.psiExtension y - epsilon k) :
    ∀ᵐ y ∂(PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d), x y ≥ d.psiExtension y := by
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μ := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    infer_instance
  have hpsiContinuous : ContinuousOn d.psiExtension (closure d.Q) :=
    d.psiExtension_smooth.continuous.continuousOn
  obtain ⟨Cpsi, hCpsi, hpsiBound⟩ :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.continuous_norm_bound_of_cData_closure d d.psiExtension
      hpsiContinuous
  have hQ : IsOpen d.Q := PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d
  have hself : ∀ᵐ y ∂μ, y ∈ d.Q := by
    change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), y ∈ d.Q
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact self_mem_ae_restrict hQ.measurableSet
  have hpsiMem : MemLp d.psiExtension p.q μ := by
    apply MemLp.of_bound d.psiExtension_smooth.continuous.measurable.aestronglyMeasurable Cpsi
    filter_upwards [hself] with y hy
    exact hpsiBound y (subset_closure hy)
  let psiLp : Lp ℝ p.q μ := hpsiMem.toLp d.psiExtension
  have hpsiLp : (psiLp : PParabolic.Space n × ℝ → ℝ) =ᵐ[μ] d.psiExtension :=
    hpsiMem.coeFn_toLp
  have hEta (eta : ℝ) (heta : 0 < eta) :
      ∀ᵐ y ∂μ, d.psiExtension y - eta ≤ x y := by
    let hconstant : MemLp (fun _ : PParabolic.Space n × ℝ => eta) p.q μ := memLp_const eta
    let constantLp : Lp ℝ p.q μ := hconstant.toLp (fun _ => eta)
    have hconstantLp : (constantLp : PParabolic.Space n × ℝ → ℝ) =ᵐ[μ] fun _ => eta :=
      hconstant.coeFn_toLp
    let lower : Lp ℝ p.q μ := psiLp - constantLp
    have proveRN155s4LpPosSMulMono : PosSMulMono ℝ (Lp ℝ p.q μ) := ⟨by
      intro a ha v w hvw
      have haew : (v : PParabolic.Space n × ℝ → ℝ) ≤ᵐ[μ] w :=
        (Lp.coeFn_le v w).mpr hvw
      apply (Lp.coeFn_le (a • v) (a • w)).mp
      filter_upwards [haew, Lp.coeFn_smul a v, Lp.coeFn_smul a w] with y hy hsv hsw
      rw [hsv, hsw, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left hy ha⟩
    let S : Set (Lp ℝ p.q μ) := Set.Ici lower
    have hSclosed : IsClosed S := isClosed_Ici
    have hSconvex : Convex ℝ S := convex_Ici lower
    have hS : ∀ᶠ k in atTop, f k ∈ S := by
      have hsmall : ∀ᶠ k in atTop, epsilon k < eta :=
        hepsilon.eventually (Iio_mem_nhds heta)
      filter_upwards [hsmall] with k hk
      change lower ≤ f k
      apply (Lp.coeFn_le lower (f k)).1
      filter_upwards [Lp.coeFn_sub psiLp constantLp, hbarrier k, hpsiLp, hconstantLp]
        with y hsub hb hψ hc
      rw [hsub, Pi.sub_apply, hψ, hc]
      linarith
    have hweakLower := Wiener.Resolutivity.Obstacle.mem_closed_convex_of_weak_tendsto S hSconvex hSclosed
      f x hS hweak
    have hcoe : lower ≤ᵐ[μ] x := (Lp.coeFn_le lower x).mpr hweakLower
    filter_upwards [Lp.coeFn_sub psiLp constantLp, hcoe, hpsiLp, hconstantLp]
      with y hsub hy hψ hc
    rw [hsub, Pi.sub_apply, hψ, hc] at hy
    linarith
  have hsmallSeq : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hall : ∀ᵐ y ∂μ, ∀ m : ℕ,
      d.psiExtension y - (1 : ℝ) / ((m : ℝ) + 1) ≤ x y := by
    rw [ae_all_iff]
    intro m
    exact hEta (1 / ((m : ℝ) + 1)) (by positivity)
  filter_upwards [hall] with y hy
  by_contra hnot
  have hgap : 0 < d.psiExtension y - x y := sub_pos.mpr (lt_of_not_ge hnot)
  have hsmall := hsmallSeq.eventually (Iio_mem_nhds hgap)
  obtain ⟨m, hm⟩ := hsmall.exists
  have hbound := hy m
  linarith

/-- Nonnegative dual tests preserve the obstacle inequality under integration. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C11_obstacle_pairing_nonnegative
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (u : d.X)
    (g : PParabolic.Space n × ℝ → ℝ)
    (_hg : MemLp g p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hg0 : 0 ≤ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] g)
    (hobs : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      P u y ≥ d.psiExtension y) :
    0 ≤ ∫ y, g y * ((P u : PParabolic.Space n × ℝ → ℝ) y - d.psiExtension y)
      ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  apply integral_nonneg_of_ae
  filter_upwards [hg0, hobs] with y hgy hpy
  exact mul_nonneg hgy (sub_nonneg.mpr hpy)

private abbrev c11C9Step1Input {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℕ → ℝ) (uk : ℕ → d.X) : Prop :=
  ∀ k, ∃ v : d.X, ∃ V : ℝ → d.H,
    ContinuousOn V (Set.Icc 0 d.T) ∧ V 0 = 0 ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      V t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T v t) ∧
    (∀ t, 0 ≤ t → t ≤ d.T →
      ∃ w : d.X, ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        w.val s = if s ∈ Set.Ioo 0 t then v.val s else 0) ∧
    (∀ᵐ y ∂volume.restrict d.Q,
      P v y = max (d.psiExtension y - P (uk k) y - epsilon k) 0) ∧
    (∀ᵐ y ∂volume.restrict d.Q,
      P v y > 0 →
        -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
          (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (P (uk k) y - d.psiExtension y) = max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∧
    (∀ᵐ y ∂volume.restrict d.Q,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (v.val y.2) y.1 =
        if P v y > 0 then
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y -
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d ((uk k).val y.2) y.1
        else 0) ∧
    (∀ t, 0 ≤ t → t ≤ d.T →
      (1 / 2 : ℝ) * ‖V t‖ ^ 2 +
          ∫ y in (d.D ×ˢ Set.Ioo 0 t),
            if P v y > 0 then
              inner ℝ
                (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y) -
                  PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
                    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d ((uk k).val y.2) y.1))
                (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y -
                  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d ((uk k).val y.2) y.1)
            else 0 ∂volume =
        ∫ y in (d.D ×ˢ Set.Ioo 0 t),
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y -
            max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) * P v y ∂volume ∧
        ∫ y in (d.D ×ˢ Set.Ioo 0 t),
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y -
            max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) * P v y ∂volume ≤ 0)

private abbrev c11C11Step2Input {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : d.X)
    (du : Lp (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))) p.dual.q
        (PParabolic.FunctionSpaces.timeMeasure d.T)) (Uk : ℕ → ℝ → d.H) : Prop :=
  ∃ U : ℝ → d.H,
    ContinuousOn U (Set.Icc 0 d.T) ∧ U 0 = 0 ∧
    (∀ t, 0 ≤ t → t ≤ d.T → ∀ L : StrongDual ℝ d.H,
      Tendsto (fun k => L (Uk k t)) atTop (𝓝 (L (U t)))) ∧
    (∀ (w : d.V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, du t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            d.T u t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T))

private abbrev c11C7Input {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℕ → ℝ) (uk : ℕ → d.X)
    (duk : ℕ → Lp (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))) p.dual.q
        (PParabolic.FunctionSpaces.timeMeasure d.T)) (Uk : ℕ → ℝ → d.H) : Prop :=
  ∀ k, ContinuousOn (Uk k) (Set.Icc 0 d.T) ∧ Uk k 0 = 0 ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      Uk k t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (uk k) t) ∧
    (∀ (w : d.V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, duk k t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            d.T (uk k) t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
    (∀ w : d.X,
      (∫ t, duk k t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, (inner ℝ
          (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (uk k) y)) (G w y) +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
            (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
            (P (uk k) y - d.psiExtension y) * P w y)
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, d.q y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)

private theorem c11_c7_weak_equation
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℕ → ℝ) (uk : ℕ → d.X)
    (duk : ℕ → Lp (StrongDual ℝ
      (PParabolic.MixedGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))) p.dual.q
        (PParabolic.FunctionSpaces.timeMeasure d.T)) (Uk : ℕ → ℝ → d.H)
    (hC7 :   ∀ k, ContinuousOn (Uk k) (Set.Icc 0 d.T) ∧ Uk k 0 = 0 ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      Uk k t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (uk k) t) ∧
    (∀ (w : d.V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, duk k t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            d.T (uk k) t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) *
          deriv φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
    (∀ w : d.X,
      (∫ t, duk k t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, (inner ℝ
          (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (uk k) y)) (G w y) +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
            (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
            (P (uk k) y - d.psiExtension y) * P w y)
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, d.q y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    ∀ k (w : d.X),
      (∫ t, duk k t (w.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, (inner ℝ
          (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (G (uk k) y)) (G w y) +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
            (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
            (P (uk k) y - d.psiExtension y) * P w y)
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, d.q y * P w y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  intro k w
  exact (hC7 k).2.2.2.2 w

/- The source equation is read using the fixed, jointly measurable
product representatives. The section identities below identify the
product classes with the original value and gradient
at almost every spatial point on almost every time section. -/

private theorem c11_c9_ae_product_to_cylinder {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) {f g : PParabolic.Space n × ℝ → ℝ}
    (h : f =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] g) :
    f =ᵐ[volume.restrict d.Q] g := by
  rw [PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
  exact h

private theorem c11_c9_ae_cylinder_to_product {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) {f g : PParabolic.Space n × ℝ → ℝ}
    (h : f =ᵐ[volume.restrict d.Q] g) :
    f =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] g := by
  change f =ᵐ[(PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)] g
  rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
  exact h

private theorem c11_c9_ae_property_cylinder_to_product {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) {P : PParabolic.Space n × ℝ → Prop}
    (h : ∀ᵐ y ∂volume.restrict d.Q, P y) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, P y := by
  change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), P y
  rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
  exact h

private theorem c11_c9_energy_nonnegative
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (v u : d.X) :
    ∀ t, 0 ≤ t → t ≤ d.T →
      0 ≤ ∫ y in (d.D ×ˢ Set.Ioo 0 t),
        if P v y > 0 then
          inner ℝ
            (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
                (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y) -
              PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
                (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.val y.2) y.1))
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y -
              PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.val y.2) y.1)
        else 0 ∂volume := by
  have hδsing : p.val ≤ 2 → 0 < d.delta := by
    intro hp
    have hrange := d.delta_range
    rw [if_pos hp] at hrange
    exact hrange.1
  have hδdeg : 2 < p.val → d.delta = 0 := by
    intro hp
    have hrange := d.delta_range
    rw [if_neg (not_le_of_gt hp)] at hrange
    exact hrange
  have hEnergyNonneg : ∀ t, 0 ≤ t → t ≤ d.T →
      0 ≤ ∫ y in (d.D ×ˢ Set.Ioo 0 t),
        if P v y > 0 then
          inner ℝ
            (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
                (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y) -
              PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
                (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.val y.2) y.1))
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y -
              PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.val y.2) y.1)
        else 0 ∂volume := by
    intro t ht0 htT
    apply integral_nonneg_of_ae
    let Qt : Set (PParabolic.Space n × ℝ) := d.D ×ˢ Set.Ioo 0 t
    have hQt : MeasurableSet Qt := by
      dsimp [Qt]
      exact (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius).measurableSet.prod measurableSet_Ioo
    have hmem : ∀ᵐ y ∂(volume.restrict Qt), y ∈ Qt := self_mem_ae_restrict hQt
    filter_upwards [hmem] with y hy
    have hyQ : y ∈ d.Q := by
      change y.1 ∈ d.D ∧ y.2 ∈ Set.Ioo 0 d.T
      change y.1 ∈ d.D ∧ y.2 ∈ Set.Ioo 0 t at hy
      exact ⟨hy.1, ⟨hy.2.1, lt_of_lt_of_le hy.2.2 htT⟩⟩
    by_cases hv : P v y > 0
    · rw [if_pos hv]
      by_cases heq : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y =
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.val y.2) y.1
      · have hzero : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y -
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.val y.2) y.1 = 0 := sub_eq_zero.mpr heq
        simp [hzero]
      · have hmono := (PParabolic.Existence.Internal.shiftedFlux_strict_mono d.dimension_pos p d.delta
          hδsing hδdeg (d.aExtension y) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.val y.2) y.1) heq)
        have hmono0 : 0 ≤ inner ℝ
            (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y) -
              PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
                (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.val y.2) y.1))
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y -
              PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.val y.2) y.1) := by
          change 0 ≤ inner ℝ
            (PParabolic.Existence.Internal.shiftedFlux p d.delta (fun _ : Unit => d.aExtension y) ()
                (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y) -
              PParabolic.Existence.Internal.shiftedFlux p d.delta (fun _ : Unit => d.aExtension y) ()
                (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.val y.2) y.1)) _
          exact hmono.le
        change 0 ≤ inner ℝ
          (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y) -
            PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.val y.2) y.1))
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y -
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.val y.2) y.1)
        exact hmono0
    · rw [if_neg hv]
      norm_num
  exact hEnergyNonneg

private def c11C9EnergyCondition
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (v u : d.X) (V : ℝ → d.H) : Prop :=
  ∀ t, 0 ≤ t → t ≤ d.T →
    ((1 / 2 : ℝ) * ‖V t‖ ^ 2 +
        ∫ y in (d.D ×ˢ Set.Ioo 0 t),
          if P v y > 0 then
            inner ℝ
              (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y) -
                PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
                  (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.val y.2) y.1))
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y -
                PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (u.val y.2) y.1)
          else 0 ∂volume =
      ∫ y in (d.D ×ˢ Set.Ioo 0 t),
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y - max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) * P v y ∂volume) ∧
    ∫ y in (d.D ×ˢ Set.Ioo 0 t),
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y - max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) * P v y ∂volume ≤ 0

private theorem c11_real_zero_of_nonneg_eq_le
    {a b c : ℝ} (ha : 0 ≤ a) (hb : b ≤ 0) (hc : 0 ≤ c)
    (h : c + a = b) : c = 0 := by
  linarith only [ha, hb, hc, h]

private theorem c11_c9_v_zero_from_energy
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (v u : d.X) (V : ℝ → d.H)
    (hEnergy : c11C9EnergyCondition d P v u V) :
    ∀ t, 0 ≤ t → t ≤ d.T → V t = 0 := by
  have hEnergyNonneg := c11_c9_energy_nonnegative d P v u
  intro t ht0 htT
  rcases hEnergy t ht0 htT with ⟨hidentity, hrhs⟩
  have henergy := hEnergyNonneg t ht0 htT
  have hhalfNonneg : 0 ≤ (1 / 2 : ℝ) * ‖V t‖ ^ 2 := by positivity
  have hhalf : (1 / 2 : ℝ) * ‖V t‖ ^ 2 = 0 :=
    c11_real_zero_of_nonneg_eq_le henergy hrhs hhalfNonneg hidentity
  have hnorm : ‖V t‖ ^ 2 = 0 := by
    nlinarith only [hhalf]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

private theorem c11_c9_v_zero_of_trace
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (v : d.X) (V : ℝ → d.H)
    (hVtime : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      V t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T v t)
    (hVzero : ∀ t, 0 ≤ t → t ≤ d.T → V t = 0) : v = 0 := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  have htimeValueZero :
      (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD d.T v : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] 0 := by
    have hmem : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, t ∈ Set.Ioo 0 d.T :=
      self_mem_ae_restrict measurableSet_Ioo
    filter_upwards [hVtime, hmem] with t hv htI
    calc
      _ = V t := hv.symm
      _ = 0 := hVzero t (by linarith [htI.1]) (by linarith [htI.2])
  have hzeroPath :
      (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD d.T (0 : d.X) : ℝ → d.H) =ᵐ[
        PParabolic.FunctionSpaces.timeMeasure d.T] 0 := by
    rw [ContinuousLinearMap.map_zero]
    exact Lp.coeFn_zero d.H p.q (PParabolic.FunctionSpaces.timeMeasure d.T)
  have htimeEq :
      (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD d.T v : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD d.T (0 : d.X) := by
    exact htimeValueZero.trans hzeroPath.symm
  exact (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_injective p hD d.T)
    (Lp.ext htimeEq)

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_step3_barrier
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (epsilon : ℕ → ℝ) (uk : ℕ → d.X)
    (hC9Step1 :   ∀ k, ∃ v : d.X, ∃ V : ℝ → d.H,
    ContinuousOn V (Set.Icc 0 d.T) ∧ V 0 = 0 ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      V t = PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T v t) ∧
    (∀ t, 0 ≤ t → t ≤ d.T →
      ∃ w : d.X, ∀ᵐ s ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        w.val s = if s ∈ Set.Ioo 0 t then v.val s else 0) ∧
    (∀ᵐ y ∂volume.restrict d.Q,
      P v y = max (d.psiExtension y - P (uk k) y - epsilon k) 0) ∧
    (∀ᵐ y ∂volume.restrict d.Q,
      P v y > 0 →
        -PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta (epsilon k)
          (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
          (P (uk k) y - d.psiExtension y) = max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∧
    (∀ᵐ y ∂volume.restrict d.Q,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (v.val y.2) y.1 =
        if P v y > 0 then
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y -
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d ((uk k).val y.2) y.1
        else 0) ∧
    (∀ t, 0 ≤ t → t ≤ d.T →
      (1 / 2 : ℝ) * ‖V t‖ ^ 2 +
          ∫ y in (d.D ×ˢ Set.Ioo 0 t),
            if P v y > 0 then
              inner ℝ
                (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y) -
                  PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y
                    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d ((uk k).val y.2) y.1))
                (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataObstacleGradient d y -
                  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d ((uk k).val y.2) y.1)
            else 0 ∂volume =
        ∫ y in (d.D ×ˢ Set.Ioo 0 t),
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y -
            max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) * P v y ∂volume ∧
        ∫ y in (d.D ×ˢ Set.Ioo 0 t),
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y -
            max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) * P v y ∂volume ≤ 0)) :
    ∀ k, ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      P (uk k) y ≥ d.psiExtension y - epsilon k := by
  intro k
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let hFirst := hC9Step1 k
  let v : d.X := Classical.choose hFirst
  have hSecond := Classical.choose_spec hFirst
  let V : ℝ → d.H := Classical.choose hSecond
  have hFields := Classical.choose_spec hSecond
  have hVtime := hFields.2.2.1
  have hVvalue := hFields.2.2.2.2.1
  have hEnergy := hFields.2.2.2.2.2.2.2
  change Wiener.Resolutivity.Obstacle.c11C9EnergyCondition d P v (uk k) V at hEnergy
  have hVzero := Wiener.Resolutivity.Obstacle.c11_c9_v_zero_from_energy d P v (uk k) V hEnergy
  have hvZero := Wiener.Resolutivity.Obstacle.c11_c9_v_zero_of_trace d v V hVtime hVzero
  have hPVzero : P v = 0 := by rw [hvZero]; exact P.map_zero
  have hPVzeroAE : (P v : PParabolic.Space n × ℝ → ℝ) =ᵐ[μ] 0 := by
    rw [hPVzero]
    exact Lp.coeFn_zero ℝ p.q μ
  have hPVzeroQ : (P v : PParabolic.Space n × ℝ → ℝ) =ᵐ[volume.restrict d.Q] 0 :=
    Wiener.Resolutivity.Obstacle.c11_c9_ae_product_to_cylinder d hPVzeroAE
  have hbarrier : ∀ᵐ y ∂(volume.restrict d.Q),
      P (uk k) y ≥ d.psiExtension y - epsilon k := by
    filter_upwards [hVvalue, hPVzeroQ] with y hy hv
    have hmax : max (d.psiExtension y - P (uk k) y - epsilon k) 0 = 0 := by
      calc
        _ = P v y := hy.symm
        _ = 0 := by simpa using hv
    have hle : d.psiExtension y - P (uk k) y - epsilon k ≤ 0 := by
      calc
        _ ≤ max (d.psiExtension y - P (uk k) y - epsilon k) 0 := le_max_left _ _
        _ = 0 := hmax
    linarith
  exact Wiener.Resolutivity.Obstacle.c11_c9_ae_property_cylinder_to_product d hbarrier


end Wiener.Resolutivity.Obstacle

end
