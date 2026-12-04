/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.SourceGraph
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Comparison.Energy.BoxUnion.GraphEnergyComparison.SpatialDensity
import PParabolic.Existence.CauchyDirichlet.GraphSpacePoincareAndShiftedFlux
import PParabolic.Equation.Analysis.SmoothApproximation.MeasurableSpatialCore
import PParabolic.Comparison.DifferenceEnergy.PowerCalculus
import PParabolic.Comparison.DifferenceEnergy.PositiveSimple
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


@[expose] public section
noncomputable section
open Wiener MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Dirichlet

/-- Nonnegative elements of the mixed source graph have nonnegative smooth
compactly supported approximants in the mixed graph norm. -/
private theorem source_nonnegative_graph_spatial_density {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (z : PParabolic.MixedGraph p hD)
    (hz : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z x) :
    ∃ zs : ℕ → PParabolic.MixedGraph p hD,
      (∀ k, ∃ (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ),
        tsupport φ ⊆ D ∧ (∀ x, 0 ≤ φ x) ∧
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (zs k) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] φ ∧
        (zs k).val.fst.val = PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D φ hφ hc) ∧ Tendsto zs atTop (𝓝 z) := by
  obtain ⟨u,hu,hg⟩ := z.val.fst.property
  have hzval : (z.val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.val.snd := z.property
  have hu2 : MemLp u 2 (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (Lp.memLp z.val.snd).ae_eq (hzval.symm.trans hu)
  have hpos : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u x := by
    filter_upwards [hz,hzval,hu] with x hx he hu'
    change 0 ≤ z.val.snd x at hx
    rw [← he,hu'] at hx
    exact hx
  obtain ⟨a,ha,hap,hag,ha2⟩ := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_nonnegative_spatial_density p hD hDb u hu2 hpos
  let hsm (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (a k) := (ha k).1
  let hc (k : ℕ) : HasCompactSupport (a k) := (ha k).2.1
  let hsup (k : ℕ) : tsupport (a k) ⊆ D := (ha k).2.2.1
  let hp (k : ℕ) : MemLp (a k) p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    ((hsm k).continuous.memLp_of_hasCompactSupport (hc k)).restrict D
  let htwo (k : ℕ) : MemLp (a k) 2 (PParabolic.FunctionSpaces.spatialMeasure D) :=
    ((hsm k).continuous.memLp_of_hasCompactSupport (hc k)).restrict D
  let hgm (k : ℕ) : MemLp (PParabolic.FunctionSpaces.smoothSpatialGradient (a k)) p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (hsm k) (hc k)
  let Z (k : ℕ) : PParabolic.FunctionSpaces.ZeroTraceClass p hD :=
    ⟨PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D (a k) (hsm k) (hc k),
      PParabolic.FunctionSpaces.Internal.supportedSmoothPair_mem_zeroTraceGraph p hD (a k) (hsm k) (hc k) (hsup k)⟩
  let zs (k : ℕ) : PParabolic.MixedGraph p hD :=
    ⟨WithLp.toLp 1 (Z k,(htwo k).toLp (a k)), by
      change ((hp k).toLp (a k) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (htwo k).toLp (a k)
      exact ((hp k).coeFn_toLp).trans ((htwo k).coeFn_toLp).symm⟩
  have hval : Tendsto (fun k => (Z k).val.fst) atTop (𝓝 z.val.fst.val.fst) := by
    have hraw : Tendsto (fun k => eLpNorm
        (fun x => a k x-z.val.fst.val.fst x) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) := by
      apply hap.congr
      intro k
      exact eLpNorm_congr_ae (EventuallyEq.rfl.sub hu.symm)
    have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun k => a k) hp
      (z.val.fst.val.fst : PParabolic.Space n → ℝ) (Lp.memLp z.val.fst.val.fst)).2 hraw
    simpa only [Z, PParabolic.FunctionSpaces.Internal.supportedSmoothPair, WithLp.toLp_fst, Lp.toLp_coeFn] using! ht
  have hgrad : Tendsto (fun k => (Z k).val.snd) atTop (𝓝 z.val.fst.val.snd) := by
    have hraw : Tendsto (fun k => eLpNorm
        (fun x => PParabolic.FunctionSpaces.smoothSpatialGradient (a k) x-z.val.fst.val.snd x)
        p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) := by
      apply hag.congr
      intro k
      exact eLpNorm_congr_ae (EventuallyEq.rfl.sub hg.symm)
    have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun k => PParabolic.FunctionSpaces.smoothSpatialGradient (a k)) hgm
      (z.val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) (Lp.memLp z.val.fst.val.snd)).2 hraw
    simpa only [Z, PParabolic.FunctionSpaces.Internal.supportedSmoothPair, WithLp.toLp_snd, Lp.toLp_coeFn] using! ht
  have hZ : Tendsto Z atTop (𝓝 z.val.fst) := by
    apply tendsto_subtype_rng.mpr
    have ht := (WithLp.prod_continuous_toLp p.q _ _).tendsto
      (z.val.fst.val.fst,z.val.fst.val.snd) |>.comp (hval.prodMk_nhds hgrad)
    simpa only [Function.comp_def, Z, PParabolic.FunctionSpaces.Internal.supportedSmoothPair] using! ht
  have hH : Tendsto (fun k => (htwo k).toLp (a k)) atTop (𝓝 z.val.snd) := by
    have hraw : Tendsto (fun k => eLpNorm (fun x => a k x-z.val.snd x)
        2 (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) := by
      apply ha2.congr
      intro k
      exact eLpNorm_congr_ae (EventuallyEq.rfl.sub (hzval.symm.trans hu).symm)
    have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun k => a k) htwo
      (z.val.snd : PParabolic.Space n → ℝ) (Lp.memLp z.val.snd)).2 hraw
    simpa only [Lp.toLp_coeFn] using! ht
  refine ⟨zs,?_,?_⟩
  · intro k
    refine ⟨a k,hsm k,hc k,hsup k,(ha k).2.2.2,?_,rfl⟩
    exact (htwo k).coeFn_toLp
  · apply tendsto_subtype_rng.mpr
    have ht := (WithLp.prod_continuous_toLp 1 _ _).tendsto
      (z.val.fst,z.val.snd) |>.comp (hZ.prodMk_nhds hH)
    simpa only [Function.comp_def, zs] using! ht

/-- The nonnegative compactly supported smooth functions, represented in the
actual mixed zero-trace/Sobolev and L² source graph. -/
def _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.nonnegativeSmoothGraphValues {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) : Set (PParabolic.MixedGraph p hD) :=
  {z | ∃ (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ),
    tsupport φ ⊆ D ∧ (∀ x, 0 ≤ φ x) ∧
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] φ ∧
    z.val.fst.val = PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D φ hφ hc}

theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.zero_mem_nonnegativeSmoothGraphValues {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    (0 : PParabolic.MixedGraph p hD) ∈ PParabolic.Comparison.Internal.Resolutivity.Dirichlet.nonnegativeSmoothGraphValues p hD := by
  refine ⟨0,contDiff_const,HasCompactSupport.zero,?_,?_,?_,?_⟩
  · simp
  · intro x
    exact le_rfl
  · simpa only [map_zero] using Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)
  · apply WithLp.ofLp_injective p.q
    apply Prod.ext
    · apply Lp.ext
      simp [PParabolic.FunctionSpaces.Internal.supportedSmoothPair]
    · have hg0 : PParabolic.FunctionSpaces.smoothSpatialGradient (0 : PParabolic.Space n → ℝ) = 0 := by
        funext x
        apply PiLp.ext
        intro i
        simp [PParabolic.FunctionSpaces.smoothSpatialGradient]
      apply Lp.ext
      simp [PParabolic.FunctionSpaces.Internal.supportedSmoothPair,hg0]


/-- Nonnegative graph-valued Lp paths can be approximated in the source norm
by simple functions whose values are nonnegative supported smooth graphs. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_nonnegative_smooth_simple_time_density {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (a b : ℝ) (v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hpos : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (v t) x) :
    ∃ s : ℕ → SimpleFunc (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD),
      (∀ k, MemLp (s k) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) ∧
      (∀ k t, s k t ∈ PParabolic.Comparison.Internal.Resolutivity.Dirichlet.nonnegativeSmoothGraphValues p hD) ∧
      Tendsto (fun k => eLpNorm (fun t => s k t-v t) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) atTop (𝓝 0) := by
  let _ : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
  let _ : TopologicalSpace.SeparableSpace (PParabolic.MixedGraph p hD) :=
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd11_graph_space hn p hD hDb).2.1
  apply PParabolic.Equation.Internal.exists_simple_approximation_in_closure (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) p
    (PParabolic.Comparison.Internal.Resolutivity.Dirichlet.nonnegativeSmoothGraphValues p hD) (PParabolic.Comparison.Internal.Resolutivity.Dirichlet.zero_mem_nonnegativeSmoothGraphValues p hD) v hv
  filter_upwards [hpos] with t ht
  obtain ⟨zs,hzs,hlim⟩ := Wiener.Resolutivity.Dirichlet.source_nonnegative_graph_spatial_density p hD hDb (v t) ht
  apply mem_closure_of_tendsto hlim
  exact Eventually.of_forall hzs


end Wiener.Resolutivity.Dirichlet
end
