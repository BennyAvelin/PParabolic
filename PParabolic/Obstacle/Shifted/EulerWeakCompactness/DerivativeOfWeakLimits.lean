/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.PrimalIntegralConvergence
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.PreservationOfObstacleBarrier
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter
open scoped ENNReal Topology

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11TraceDerivative_CDataXModule
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11TraceDerivative_SourceMixedGraphNormedAddCommGroup
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11TraceDerivative_SourceMixedGraphNormedSpace
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD


private theorem c11_memLp_sourceTime_of_continuous
    {q : ℝ≥0∞} (T : ℝ) (hfinite : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure T))
    (f : ℝ → ℝ) (hf : Continuous f) :
    MemLp f q (PParabolic.FunctionSpaces.timeMeasure T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image
    (f := fun t : ℝ => ‖f t‖) hf.norm.continuousOn
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖f t‖ ≤ C := by
    intro t ht
    exact hC ⟨t, ht, rfl⟩
  have hself : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T, t ∈ Set.Ioo 0 T := by
    change ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), t ∈ Set.Ioo 0 T
    exact self_mem_ae_restrict measurableSet_Ioo
  have hboundAE : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure T, ‖f t‖ ≤ C := by
    filter_upwards [hself] with t ht
    exact hbound t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  exact @MemLp.of_bound ℝ ℝ inferInstance q (PParabolic.FunctionSpaces.timeMeasure T) inferInstance
    hfinite f hf.measurable.aestronglyMeasurable C hboundAE

private noncomputable def c11_scalarToV_c11_step2_trace_derivative_aux
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (w : V) :
    ℝ →L[ℝ] V := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w

private theorem c11_integral_eval_smul
    {α V : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : α → StrongDual ℝ V) (v : α → V) (φ : α → ℝ) (w : V)
    (hv : v =ᵐ[μ] fun t => φ t • w) :
    (∫ t, f t (v t) ∂μ) = ∫ t, f t w * φ t ∂μ := by
  apply integral_congr_ae
  filter_upwards [hv] with t ht
  calc
    f t (v t) = f t (φ t • w) := congrArg (fun z : V => f t z) ht
    _ = φ t • f t w := map_smul (f t) (φ t) w
    _ = f t w * φ t := by simp only [smul_eq_mul, mul_comm]

private theorem c11_integral_limit_smul
    {α V : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (fseq : ℕ → α → StrongDual ℝ V) (f : α → StrongDual ℝ V)
    (v : α → V) (φ : α → ℝ) (w : V)
    (hv : v =ᵐ[μ] fun t => φ t • w)
    (h : Tendsto (fun k => ∫ t, fseq k t (v t) ∂μ) atTop
      (𝓝 (∫ t, f t (v t) ∂μ))) :
    Tendsto (fun k => ∫ t, fseq k t w * φ t ∂μ) atTop
      (𝓝 (∫ t, f t w * φ t ∂μ)) := by
  have hlimit : (∫ t, f t (v t) ∂μ) = ∫ t, f t w * φ t ∂μ :=
    @c11_integral_eval_smul α V inferInstance μ inferInstance inferInstance f v φ w hv
  have hseq (k : ℕ) : (∫ t, fseq k t (v t) ∂μ) =
      ∫ t, fseq k t w * φ t ∂μ :=
    @c11_integral_eval_smul α V inferInstance μ inferInstance inferInstance
      (fseq k) v φ w hv
  simpa only [hlimit] using h.congr hseq

private theorem c11_d_integral_limit_smul
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (fseq : ℕ → PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (f : PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (v : d.X) (φ : ℝ → ℝ) (w : d.V)
    (hv : (v : ℝ → d.V) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] fun t => φ t • w)
    (h : Tendsto (fun k => ∫ t, fseq k t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) atTop
      (𝓝 (∫ t, f t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T))) :
    Tendsto (fun k => ∫ t, fseq k t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) atTop
      (𝓝 (∫ t, f t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T)) := by
  exact @c11_integral_limit_smul ℝ d.V inferInstance (PParabolic.FunctionSpaces.timeMeasure d.T)
    (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))
    (fun k t => fseq k t) (fun t => f t) (v : ℝ → d.V) φ w hv h

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_derivative_of_limits
    {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : ℕ → PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (du : ℕ → PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (uLimit : PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (duLimit : PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T)
    (σ : ℕ → ℕ)
    (huWeak : ∀ L : StrongDual ℝ
      (PParabolic.FunctionSpaces.Internal.sourceTimeV p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T),
      Tendsto (fun k => L (u (σ k))) atTop (𝓝 (L uLimit)))
    (hduWeak : ∀ L : StrongDual ℝ
      (PParabolic.FunctionSpaces.Internal.sourceTimeDual p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T),
      Tendsto (fun k => L (du (σ k))) atTop (𝓝 (L duLimit)))
    (hC7Derivative : ∀ k, ∀ (w : d.V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, du (σ k) t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
            (u (σ k)) t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) * deriv φ t
          ∂PParabolic.FunctionSpaces.timeMeasure d.T)) :
    ∀ (w : d.V) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 d.T →
      (∫ t, duLimit t w * φ t ∂PParabolic.FunctionSpaces.timeMeasure d.T) =
        -(∫ t, inner ℝ
          (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T uLimit t)
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) * deriv φ t
          ∂PParabolic.FunctionSpaces.timeMeasure d.T) := by
  intro w φ hφ hcompact hsupp
  let hD : IsOpen (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius) :=
    PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let μ := PParabolic.FunctionSpaces.timeMeasure d.T
  let hμFinite : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let hφPrimalMem : MemLp φ p.q μ :=
    Wiener.Resolutivity.Obstacle.c11_memLp_sourceTime_of_continuous d.T hμFinite φ hφ.continuous
  let φLp : Lp ℝ p.q μ := MemLp.toLp φ hφPrimalMem
  let scalarToV : ℝ →L[ℝ] d.V :=
    @Wiener.Resolutivity.Obstacle.c11_scalarToV_c11_step2_trace_derivative_aux d.V (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD)
      (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) w
  let wφ : d.X :=
    @ContinuousLinearMap.compLpL ℝ ℝ d.V inferInstance p.q μ inferInstance
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) ℝ ℝ inferInstance inferInstance
      inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) (RingHom.id ℝ)
      inferInstance ⟨p.q_one_lt.le⟩ scalarToV φLp
  have hcomp : (wφ : ℝ → d.V) =ᵐ[μ] fun t => scalarToV (φLp t) := by
    exact @ContinuousLinearMap.coeFn_compLpL ℝ ℝ d.V inferInstance p.q μ inferInstance
      (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) ℝ ℝ inferInstance inferInstance
      inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) (RingHom.id ℝ)
      inferInstance ⟨p.q_one_lt.le⟩ scalarToV φLp
  have hwφ : wφ =ᵐ[μ] fun t => φ t • w := by
    filter_upwards [hcomp, hφPrimalMem.coeFn_toLp] with t htφ hφ
    calc
      (wφ : ℝ → d.V) t = scalarToV (φLp t) := htφ
      _ = scalarToV (φ t) := congrArg scalarToV hφ
      _ = φ t • w := rfl
  have hleft :
      Tendsto (fun k => ∫ t, du (σ k) t w * φ t ∂μ) atTop
        (𝓝 (∫ t, duLimit t w * φ t ∂μ)) := by
    have h := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_cData_dual_pairing_weak_limit n p d wφ
      (fun k => du (σ k)) duLimit hduWeak
    exact Wiener.Resolutivity.Obstacle.c11_d_integral_limit_smul d (fun k => du (σ k)) duLimit wφ φ w hwφ h
  have hright := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_primal_integral_weak d u uLimit σ huWeak w φ hφ
  have hrightNeg := hright.neg
  have hrightSame : Tendsto (fun k => ∫ t, du (σ k) t w * φ t ∂μ) atTop
      (𝓝 (-(∫ t, inner ℝ
        (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T uLimit t)
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) * deriv φ t ∂μ))) :=
    hrightNeg.congr (fun k => (hC7Derivative k w φ hφ hcompact hsupp).symm)
  exact tendsto_nhds_unique hleft hrightSame

end Wiener.Resolutivity.Obstacle
end
