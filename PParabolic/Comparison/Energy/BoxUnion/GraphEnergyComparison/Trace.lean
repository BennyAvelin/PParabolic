/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.FunctionSpaces.ParabolicSobolev.SourceGraph
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeInjection
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
public import PParabolic.Equation.Operator.Euler.Equation
public import PParabolic.FunctionSpaces.Sobolev.CompactSobolevZeroTrace
public import PParabolic.FunctionSpaces.Sobolev.LipschitzSobolevComposition
public import PParabolic.FunctionSpaces.Sobolev.Replacement.Order.FullTruncation
public import PParabolic.Analysis.PositivePartEnergy
public import PParabolic.FunctionSpaces.ParabolicSobolev.PositivePart
import PParabolic.Equation.Operator.Euler.FluxCalculus
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftEstimates.Convex
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftEstimates.Lift
import PParabolic.Existence.CauchyDirichlet.GraphSpacePoincareAndShiftedFlux
import PParabolic.FunctionSpaces.Sobolev.SobolevFoundations.Banach
import PParabolic.FunctionSpaces.Sobolev.BochnerFoundations.SobolevApplications
import PParabolic.Equation.Operator.Euler.FluxPairing
import PParabolic.FunctionSpaces.TimeDependent.TimeBoundaryIdentity
import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Analysis.Normed.Operator.NormedSpace
import PParabolic.FunctionSpaces.GelfandTriple.Source.LionsMagenesEnergyPath
import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.ZeroTraceIdeal
import PParabolic.Comparison.DifferenceEnergy.PowerCalculus
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


/-! Graph-energy inequalities for the bounded-open comparison. The definition
uses the graph-space testing convention. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
open Wiener.Evolution

namespace Wiener.Resolutivity.Dirichlet
open Wiener.Reception.TimeTranslation

/-- A nonempty bounded open subset of the positive-dimensional source space
has a nonempty compact lateral boundary. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_frontier_nonempty_of_bounded_open {n : ℕ} (hn : 1 ≤ n)
    {D : Set (PParabolic.Space n)} (hDb : Bornology.IsBounded D)
    (hDne : D.Nonempty) : (frontier D).Nonempty := by
  have hnontrivial : Nontrivial (PParabolic.Space n) := by
    let i : Fin n := ⟨0, by omega⟩
    have h01 : (0 : PParabolic.Space n) ≠ 1 := by
      intro h
      have hi := congrFun h i
      norm_num at hi
    exact ⟨⟨0, 1, h01⟩⟩
  apply nonempty_frontier_iff.mpr
  constructor
  · exact hDne
  · intro hDuniv
    have hbounded : Bornology.IsBounded (Set.univ : Set (PParabolic.Space n)) := by
      simpa only [hDuniv] using hDb
    exact @NormedSpace.unbounded_univ ℝ (PParabolic.Space n) inferInstance inferInstance
      inferInstance hnontrivial hbounded

/-- Translation by a scalar is represented by the actual Sobolev class, with
the original Euclidean gradient. -/
def _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (z : PParabolic.Sobolev p hD) (c : ℝ) : PParabolic.Sobolev p hD := by
  let u := PParabolic.FunctionSpaces.Internal.Replacement.Order.classWitness z
  let F : ℝ → ℝ := fun x => x - c
  have hF : LipschitzWith 1 F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change |(x-c)-(y-c)| ≤ (1 : ℝ) * |x-y|
    rw [show (x-c)-(y-c) = x-y by ring, one_mul]
  let _ : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hval := PParabolic.FunctionSpaces.Internal.memLp_lipschitz_sobolev_value D hDb p u F 1 hF
  have hgrad (i : Fin n) :=
    PParabolic.FunctionSpaces.Internal.memLp_lipschitz_sobolev_candidate_gradient p u F 1 hF i
  have hw := PParabolic.FunctionSpaces.Internal.lipschitz_weakGradient D hD hDb p u F 1 hF
  let pair : PParabolic.FunctionSpaces.SobolevLpPair p D := WithLp.toLp p.q
    (hval.toLp (F ∘ u.toFun), z.val.snd)
  refine ⟨pair, ?_⟩
  have hpair : PParabolic.FunctionSpaces.HasWeakGradientOn D (F ∘ u.toFun)
      (fun x i => z.val.snd x i) := by
    apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hw))
    · filter_upwards with x
      rfl
    intro i
    filter_upwards with x
    change deriv F (u.toFun x) * (z.val.snd x).toVec i = z.val.snd x i
    have hderiv : deriv F (u.toFun x) = 1 :=
      ((hasDerivAt_id (u.toFun x)).sub_const c).deriv
    rw [hderiv]
    simp only [one_mul, PParabolic.HilbertVec.toVec]
  change PParabolic.FunctionSpaces.HasWeakGradientOn D (pair.fst : PParabolic.Space n → ℝ)
    (fun x i => pair.snd x i)
  apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hpair))
  · exact hval.coeFn_toLp.symm
  · intro i
    filter_upwards with x
    rfl

private theorem sobolevOffsetClass_value_ae {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (z : PParabolic.Sobolev p hD) (c : ℝ) :
    ((PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z c).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => z.val.fst x - c) := by
  let u := PParabolic.FunctionSpaces.Internal.Replacement.Order.classWitness z
  let F : ℝ → ℝ := fun x => x - c
  have hF : LipschitzWith 1 F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change |(x-c)-(y-c)| ≤ (1 : ℝ) * |x-y|
    rw [show (x-c)-(y-c) = x-y by ring, one_mul]
  let _ : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hval := PParabolic.FunctionSpaces.Internal.memLp_lipschitz_sobolev_value D hDb p u F 1 hF
  change (hval.toLp (F ∘ u.toFun) : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
    (F ∘ u.toFun)
  exact hval.coeFn_toLp

/-- Uniform continuity on the compact comparison cylinder supplies the fixed
spatial collar where a continuous lateral offset is below every positive
threshold. -/
private theorem source_uniform_lateral_collar {n : ℕ} {D : Set (PParabolic.Space n)}
    (hDb : Bornology.IsBounded D) (a b : ℝ)
    (h : PParabolic.Space n × ℝ → ℝ)
    (hcont : ContinuousOn h (closure D ×ˢ Icc a b))
    (hboundary : ∀ x ∈ frontier D, ∀ t ∈ Icc a b, h (x,t) ≤ 0)
    (hfront : (frontier D).Nonempty) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ closure D, ∀ t ∈ Icc a b,
      Metric.infDist x (frontier D) < δ → h (x,t) < ε := by
  let K : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a b
  have hK : IsCompact K := hDb.isCompact_closure.prod isCompact_Icc
  obtain ⟨δ,hδ,huniform⟩ :=
    Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hcont) ε hε
  refine ⟨δ,hδ,?_⟩
  intro x hx t ht hdist
  obtain ⟨y,hy,hxy⟩ := (Metric.infDist_lt_iff hfront).mp hdist
  have hxy' : dist (x,t) (y,t) < δ := by simpa using hxy
  have hxK : (x,t) ∈ K := ⟨hx,ht⟩
  have hyK : (y,t) ∈ K := ⟨frontier_subset_closure hy,ht⟩
  have hclose := huniform (x,t) hxK (y,t) hyK hxy'
  have hclose' : |h (x,t) - h (y,t)| < ε := by
    simpa only [Real.dist_eq] using hclose
  have hby := hboundary y hy t ht
  have hupper := (abs_lt.mp hclose').2
  linarith

private theorem source_uniform_spatial_collar {n : ℕ} {D : Set (PParabolic.Space n)}
    (hDb : Bornology.IsBounded D) (f : PParabolic.Space n → ℝ)
    (hcont : ContinuousOn f (closure D))
    (hboundary : ∀ x ∈ frontier D, f x ≤ 0)
    (hfront : (frontier D).Nonempty) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ closure D,
      Metric.infDist x (frontier D) < δ → f x < ε := by
  obtain ⟨δ,hδ,huniform⟩ := Metric.uniformContinuousOn_iff.mp
    (hDb.isCompact_closure.uniformContinuousOn_of_continuous hcont) ε hε
  refine ⟨δ,hδ,?_⟩
  intro x hx hdist
  obtain ⟨y,hy,hxy⟩ := (Metric.infDist_lt_iff hfront).mp hdist
  have hclose := huniform x hx y (frontier_subset_closure hy) hxy
  have hclose' : |f x - f y| < ε := by
    simpa only [Real.dist_eq] using hclose
  have hby := hboundary y hy
  have hupper := (abs_lt.mp hclose').2
  linarith

/-- The positive part of a compactly supported correction plus a Sobolev
lateral offset, reduced by a positive constant, has compact interior support
and therefore belongs to the literal zero-trace graph. -/
private theorem source_offset_positivePart_zeroTrace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hfront : (frontier D).Nonempty)
    (z : PParabolic.Sobolev p hD) (f : PParabolic.Space n → ℝ)
    (hfcont : ContinuousOn f (closure D))
    (hfclass : f =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.val.fst)
    (hboundary : ∀ x ∈ frontier D, f x ≤ 0)
    (ε : ℝ) (hε : 0 < ε)
    (v : PParabolic.Sobolev p hD) (K₀ : Set (PParabolic.Space n))
    (hK₀ : IsCompact K₀) (hK₀D : K₀ ⊆ D)
    (hv : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K₀ → v.val.fst x = 0) :
    ∃ K : Set (PParabolic.Space n), IsCompact K ∧ K ⊆ D ∧
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K →
        (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
          (v + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε)).val.fst x = 0) ∧
      ∃ w : PParabolic.FunctionSpaces.ZeroTraceClass p hD,
        w.val = (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
          (v + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε)).val := by
  obtain ⟨δ,hδ,hcollar⟩ :=
    source_uniform_spatial_collar hDb f hfcont hboundary hfront ε hε
  let K₁ : Set (PParabolic.Space n) := closure D ∩
    {x | δ ≤ Metric.infDist x (frontier D)}
  have hK₁closed : IsClosed {x : PParabolic.Space n | δ ≤ Metric.infDist x (frontier D)} :=
    isClosed_le continuous_const (Metric.continuous_infDist_pt _)
  have hK₁ : IsCompact K₁ := hDb.isCompact_closure.inter_right hK₁closed
  have hK₁D : K₁ ⊆ D := by
    rintro x ⟨hxcl,hδx⟩
    by_contra hxD
    have hxf : x ∈ frontier D := by
      rw [hD.frontier_eq]
      exact ⟨hxcl,hxD⟩
    have hzero : Metric.infDist x (frontier D) = 0 :=
      Metric.infDist_zero_of_mem hxf
    change δ ≤ Metric.infDist x (frontier D) at hδx
    rw [hzero] at hδx
    exact (not_lt_of_ge hδx) hδ
  let K : Set (PParabolic.Space n) := K₁ ∪ K₀
  have hK : IsCompact K := hK₁.union hK₀
  have hKD : K ⊆ D := union_subset hK₁D hK₀D
  let q := PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
    (v + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε)
  have hsum : (fun x => q.val.fst x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => max ((v + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε).val.fst x) 0) := by
    exact PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae _
  have hbase : ((v + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => v.val.fst x + (PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε).val.fst x) := by
    change ((v.val.fst + (PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε).val.fst :
      Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] _
    exact Lp.coeFn_add _ _
  have hoff := sobolevOffsetClass_value_ae p hD hDb z ε
  have hzero : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → q.val.fst x = 0 := by
    filter_upwards [hsum,hbase,hoff,hfclass,hv,
      ae_restrict_mem hD.measurableSet] with x hq hb ho hf hvx hxD
    intro hxnot
    have hxnotK₀ : x ∉ K₀ := by
      intro hx₀
      exact hxnot (Or.inr hx₀)
    have hxnotK₁ : x ∉ K₁ := by
      intro hx₁
      exact hxnot (Or.inl hx₁)
    have hdist : Metric.infDist x (frontier D) < δ := by
      by_contra hnot
      exact hxnotK₁ ⟨subset_closure hxD, le_of_not_gt hnot⟩
    have hfxlt : f x < ε := hcollar x (subset_closure hxD) hdist
    have hv0 := hvx hxnotK₀
    have hoffx := ho
    have hfx := hf
    have hzlt : z.val.fst x < ε := by rw [← hfx]; exact hfxlt
    calc
      q.val.fst x = max ((v + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε).val.fst x) 0 := hq
      _ = max (v.val.fst x + (PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε).val.fst x) 0 := by rw [hb]
      _ = max (z.val.fst x - ε) 0 := by rw [hv0,hoffx]; simp
      _ = 0 := max_eq_right (sub_nonpos.mpr hzlt.le)
  obtain ⟨w,hw⟩ := PParabolic.Sobolev.exists_zeroTraceClass_of_compact_ae_support
    p hD q hK hKD hzero
  exact ⟨K,hK,hKD,hzero,w,hw⟩

open Wiener.Replacement.Order

private theorem source_offsetClass_add_constant {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (z : PParabolic.Sobolev p hD) (c : ℝ) :
    PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z c =
      z + c • PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb (0 : PParabolic.Sobolev p hD) 1 := by
  apply PParabolic.Sobolev.value_injective p hD
  apply Lp.ext
  filter_upwards [sobolevOffsetClass_value_ae p hD hDb z c,
    sobolevOffsetClass_value_ae p hD hDb (0 : PParabolic.Sobolev p hD) 1,
    Lp.coeFn_add z.val.fst
      (c • (PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb (0 : PParabolic.Sobolev p hD) 1).val.fst),
    Lp.coeFn_smul c
      (PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb (0 : PParabolic.Sobolev p hD) 1).val.fst,
    Lp.coeFn_zero ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)]
      with x hx hk hadd hsmul hz
  calc
    ((PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z c).val.fst : PParabolic.Space n → ℝ) x = z.val.fst x - c := hx
    _ = z.val.fst x + c *
        (PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb (0 : PParabolic.Sobolev p hD) 1).val.fst x := by
          have hz' : ((0 : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) : PParabolic.Space n → ℝ) x = 0 := by
            simpa using hz
          have hk' : (PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb
              (0 : PParabolic.Sobolev p hD) 1).val.fst x = -1 := by
            calc
              _ = ((0 : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) : PParabolic.Space n → ℝ) x - 1 := hk
              _ = -1 := by rw [hz']; norm_num
          rw [hk']
          ring
    _ = (z.val.fst + c •
        (PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb (0 : PParabolic.Sobolev p hD) 1).val.fst) x := by
          rw [hadd]
          rw [Pi.add_apply, hsmul, Pi.smul_apply]
          simp only [smul_eq_mul]

/-- The offset varies continuously in its scalar parameter, with its exact
source Sobolev value and unchanged gradient. -/
private theorem source_offsetClass_tendsto_zero {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (z : PParabolic.Sobolev p hD) :
    Tendsto (fun ε : ℝ => PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε)
      (𝓝 0) (𝓝 z) := by
  let k : PParabolic.Sobolev p hD := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb (0 : PParabolic.Sobolev p hD) 1
  have hrepr : (fun ε : ℝ => PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε) =
      fun ε => z + ε • k := funext fun ε => source_offsetClass_add_constant p hD hDb z ε
  rw [hrepr]
  have hmul : Continuous (fun ε : ℝ => ε • k) :=
    (continuous_id : Continuous (fun ε : ℝ => ε)).smul continuous_const
  have hcont : Continuous (fun ε : ℝ => z + ε • k) := continuous_const.add hmul
  simpa using hcont.tendsto (0 : ℝ)

/-- A continuous Sobolev lift which is nonpositive on the boundary has a
zero-trace positive part. The witness is obtained as a limit over every
positive offset, not a selected sequence. -/
private theorem source_nonpositiveBoundary_positivePart_zeroTrace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hfront : (frontier D).Nonempty) (z : PParabolic.Sobolev p hD)
    (f : PParabolic.Space n → ℝ) (hfcont : ContinuousOn f (closure D))
    (hfclass : f =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.val.fst)
    (hboundary : ∀ x ∈ frontier D, f x ≤ 0) :
    PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass z ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD ∧
      Tendsto (fun ε : ℝ => PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
        (PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε))
        (nhdsWithin 0 (Ioi 0)) (𝓝 (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass z)) := by
  let P : ℝ → PParabolic.Sobolev p hD := fun ε =>
    PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε)
  let k : PParabolic.Sobolev p hD := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb (0 : PParabolic.Sobolev p hD) 1
  have hbaseCont : Continuous (fun ε : ℝ => PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε) := by
    rw [show (fun ε : ℝ => PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε) =
      fun ε => z + ε • k from
      funext fun ε => by simpa [k] using source_offsetClass_add_constant p hD hDb z ε]
    have hmul : Continuous (fun ε : ℝ => ε • k) :=
      (continuous_id : Continuous (fun ε : ℝ => ε)).smul continuous_const
    exact continuous_const.add hmul
  have hPcont : Continuous P :=
    PParabolic.FunctionSpaces.Internal.Replacement.Order.continuous_positivePartClass.comp hbaseCont
  have hεlim : Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Ioi 0)) (𝓝 0) :=
    ((continuous_id : Continuous (fun ε : ℝ => ε)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hlim0 := hPcont.continuousAt.tendsto.comp hεlim
  have hlim : Tendsto P (nhdsWithin 0 (Ioi 0)) (𝓝 (P 0)) := by
    simpa only [Function.comp_def] using hlim0
  have hz0 : PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z 0 = z := by
    rw [source_offsetClass_add_constant]
    simp
  have hlim' : Tendsto P (nhdsWithin 0 (Ioi 0))
      (𝓝 (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass z)) := by
    simpa only [P, hz0] using hlim
  have hPeps (ε : ℝ) (hε : 0 < ε) : P ε ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD := by
    obtain ⟨K,hK,hKD,_hs,w,hw⟩ := source_offset_positivePart_zeroTrace
      p hD hDb hfront z f hfcont hfclass hboundary ε hε
      (0 : PParabolic.Sobolev p hD) ∅ isCompact_empty (Set.empty_subset D) (by
        filter_upwards [Lp.coeFn_zero ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx0
        intro hx
        change (0 : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) x = 0
        exact hx0)
    have hw' : w.val = (P ε).val := by simpa [P, zero_add] using hw
    change (P ε).val ∈ PParabolic.FunctionSpaces.zeroTraceGraph p hD
    rw [← hw']
    exact w.property
  have hclosed := PParabolic.FunctionSpaces.Internal.isClosed_zeroTraceSubspace p hD
  have hmem : PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass z ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD := by
    apply hclosed.mem_of_tendsto hlim'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hPeps ε hε
  exact ⟨hmem, hlim'⟩


/-- Zero-trace paths admit an actual sequence of compactly supported smooth
Sobolev classes converging in the source W^(1,p) norm. -/
private theorem source_zeroTrace_supported_smooth_approximation {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (v : PParabolic.Sobolev p hD)
    (hv : v ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD) :
    ∃ vₘ : ℕ → PParabolic.Sobolev p hD,
      (∀ m, (vₘ m).val ∈ PParabolic.FunctionSpaces.Internal.supportedSmoothPairs p D) ∧
      Tendsto vₘ atTop (𝓝 v) := by
  have hcl : v ∈ closure {u : PParabolic.Sobolev p hD |
      u.val ∈ PParabolic.FunctionSpaces.Internal.supportedSmoothPairs p D} := by
    rw [← PParabolic.FunctionSpaces.Internal.zeroTraceSubspace_eq_closure_supportedSmoothClasses p hD]
    exact hv
  have happrox (m : ℕ) : ∃ q ∈ {u : PParabolic.Sobolev p hD |
      u.val ∈ PParabolic.FunctionSpaces.Internal.supportedSmoothPairs p D}, dist q v < 1 / ((m : ℝ) + 1) := by
    obtain ⟨q,hq,hqdist⟩ :=
      (Metric.mem_closure_iff.mp hcl) (1 / ((m : ℝ) + 1)) (by positivity)
    exact ⟨q,hq,by simpa only [dist_comm] using hqdist⟩
  choose vₘ hvₘ hdist using happrox
  have hrad : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hdist0 : Tendsto (fun m => dist (vₘ m) v) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrad
      (fun _ => dist_nonneg) (fun m => (hdist m).le)
  have hnorm : Tendsto (fun m => ‖vₘ m - v‖) atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using hdist0
  refine ⟨vₘ, (fun m => hvₘ m), ?_⟩
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

/-- Compact support of the correction and a nonpositive boundary lift give
zero-trace positive parts for every positive offset. Their limit as the
offset tends to zero is the unshifted positive part. -/
private theorem source_compactOffset_positivePart_zeroTrace {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hfront : (frontier D).Nonempty) (v z : PParabolic.Sobolev p hD)
    (f : PParabolic.Space n → ℝ) (hfcont : ContinuousOn f (closure D))
    (hfclass : f =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.val.fst)
    (hboundary : ∀ x ∈ frontier D, f x ≤ 0)
    (K₀ : Set (PParabolic.Space n)) (hK₀ : IsCompact K₀) (hK₀D : K₀ ⊆ D)
    (hv : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K₀ → v.val.fst x = 0) :
    (∀ ε : ℝ, 0 < ε → ∃ K : Set (PParabolic.Space n), IsCompact K ∧ K ⊆ D ∧
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
        (v + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε)).val.fst x = 0) ∧
      ∃ w : PParabolic.FunctionSpaces.ZeroTraceClass p hD,
        w.val = (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
          (v + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε)).val) ∧
    Tendsto (fun ε : ℝ => PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
      (v + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε))
      (nhdsWithin 0 (Ioi 0))
      (𝓝 (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (v + z))) ∧
    PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (v + z) ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD := by
  let Q : ℝ → PParabolic.Sobolev p hD := fun ε =>
    PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
      (v + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε)
  let k : PParabolic.Sobolev p hD := PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb (0 : PParabolic.Sobolev p hD) 1
  have hoffCont : Continuous (fun ε : ℝ => PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε) := by
    rw [show (fun ε : ℝ => PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε) =
      fun ε => z + ε • k from
      funext fun ε => by simpa [k] using source_offsetClass_add_constant p hD hDb z ε]
    have hmul : Continuous (fun ε : ℝ => ε • k) :=
      (continuous_id : Continuous (fun ε : ℝ => ε)).smul continuous_const
    exact continuous_const.add hmul
  have hQcont : Continuous Q :=
    PParabolic.FunctionSpaces.Internal.Replacement.Order.continuous_positivePartClass.comp
      (continuous_const.add hoffCont)
  have hεlim : Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Ioi 0)) (𝓝 0) :=
    ((continuous_id : Continuous (fun ε : ℝ => ε)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hQlim0 := hQcont.continuousAt.tendsto.comp hεlim
  have hz0 : PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z 0 = z := by
    rw [source_offsetClass_add_constant]
    simp
  have hQlim : Tendsto Q (nhdsWithin 0 (Ioi 0))
      (𝓝 (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (v + z))) := by
    simpa only [Function.comp_def, Q, hz0] using hQlim0
  have hQε (ε : ℝ) (hε : 0 < ε) : ∃ K : Set (PParabolic.Space n), IsCompact K ∧ K ⊆ D ∧
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → (Q ε).val.fst x = 0) ∧
      ∃ w : PParabolic.FunctionSpaces.ZeroTraceClass p hD, w.val = (Q ε).val := by
    simpa only [Q] using source_offset_positivePart_zeroTrace
      p hD hDb hfront z f hfcont hfclass hboundary ε hε v K₀ hK₀ hK₀D hv
  have hclosed := PParabolic.FunctionSpaces.Internal.isClosed_zeroTraceSubspace p hD
  have hQzero : PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (v + z) ∈
      PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD := by
    apply hclosed.mem_of_tendsto hQlim
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨K,hK,hKD,_hs,w,hw⟩ := hQε ε hε
    change (Q ε).val ∈ PParabolic.FunctionSpaces.zeroTraceGraph p hD
    rw [← hw]
    exact w.property
  exact ⟨hQε, hQlim, hQzero⟩

/-- For every zero-trace correction, the nonpositive-boundary offset has compactly
supported smooth approximants whose shifted positive parts remain in the
zero-trace space and converge as the positive offset tends to zero. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_lateralPositivePart_admissible {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hfront : (frontier D).Nonempty) (v z : PParabolic.Sobolev p hD)
    (hv : v ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD)
    (f : PParabolic.Space n → ℝ) (hfcont : ContinuousOn f (closure D))
    (hfclass : f =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.val.fst)
    (hboundary : ∀ x ∈ frontier D, f x ≤ 0) :
    ∃ vₘ : ℕ → PParabolic.Sobolev p hD,
      (∀ m, (vₘ m).val ∈ PParabolic.FunctionSpaces.Internal.supportedSmoothPairs p D) ∧
      Tendsto vₘ atTop (𝓝 v) ∧
      (∀ ε : ℝ, Tendsto (fun m => PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
        (vₘ m + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε)) atTop
        (𝓝 (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
          (v + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε)))) ∧
      (∀ m (ε : ℝ), 0 < ε → ∃ K : Set (PParabolic.Space n), IsCompact K ∧ K ⊆ D ∧
        (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
          (vₘ m + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε)).val.fst x = 0) ∧
        ∃ w : PParabolic.FunctionSpaces.ZeroTraceClass p hD,
          w.val = (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
            (vₘ m + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε)).val) ∧
      Tendsto (fun ε : ℝ => PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
        (v + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε))
        (nhdsWithin 0 (Ioi 0))
        (𝓝 (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (v + z))) ∧
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (v + z) ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD := by
  obtain ⟨vₘ,hvₘ,hvlim⟩ := Wiener.Resolutivity.Dirichlet.source_zeroTrace_supported_smooth_approximation p hD v hv
  have hsourceSubset :
      {u : PParabolic.Sobolev p hD | u.val ∈ PParabolic.FunctionSpaces.Internal.supportedSmoothPairs p D} ⊆
        {u : PParabolic.Sobolev p hD |
          PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (u + z) ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD} := by
    intro u hu
    rcases hu with ⟨φ,hφ,hc,hφD,hpair⟩
    let K₀ : Set (PParabolic.Space n) := tsupport φ
    have hK₀ : IsCompact K₀ := hc.isCompact
    have hK₀D : K₀ ⊆ D := hφD
    have hφmem : MemLp φ p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
      (hφ.continuous.memLp_of_hasCompactSupport hc).restrict D
    have hLp : u.val.fst = hφmem.toLp φ := by
      rw [hpair]
      rfl
    have hvae : (u.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] φ := by
      filter_upwards [hφmem.coeFn_toLp] with x hx
      exact (congrArg (fun q : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D) =>
        (q : PParabolic.Space n → ℝ) x) hLp).trans hx
    have hvsupport : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K₀ → u.val.fst x = 0 := by
      filter_upwards [hvae] with x hx
      intro hxK
      calc
        u.val.fst x = φ x := hx
        _ = 0 := image_eq_zero_of_notMem_tsupport hxK
    exact (Wiener.Resolutivity.Dirichlet.source_compactOffset_positivePart_zeroTrace p hD hDb hfront
      u z f hfcont hfclass hboundary K₀ hK₀ hK₀D hvsupport).2.2
  have hclosed : IsClosed {u : PParabolic.Sobolev p hD |
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (u + z) ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD} := by
    apply (PParabolic.FunctionSpaces.Internal.isClosed_zeroTraceSubspace p hD).preimage
    exact (PParabolic.FunctionSpaces.Internal.Replacement.Order.continuous_positivePartClass.comp
      (continuous_id.add continuous_const))
  have hvcl : v ∈ closure {u : PParabolic.Sobolev p hD |
      u.val ∈ PParabolic.FunctionSpaces.Internal.supportedSmoothPairs p D} := by
    rw [← PParabolic.FunctionSpaces.Internal.zeroTraceSubspace_eq_closure_supportedSmoothClasses p hD]
    exact hv
  have hfinal : PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (v + z) ∈
      PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD :=
    closure_minimal hsourceSubset hclosed hvcl
  have hlimit : Tendsto (fun ε : ℝ =>
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
        (v + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε))
      (nhdsWithin 0 (Ioi 0))
      (𝓝 (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (v + z))) := by
    have hbase : Tendsto (fun ε : ℝ => v + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε)
        (nhdsWithin 0 (Ioi 0)) (𝓝 (v + z)) := by
      have h := Wiener.Resolutivity.Dirichlet.source_offsetClass_tendsto_zero p hD hDb z
      have heps : Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Ioi 0)) (𝓝 0) :=
        ((continuous_id : Continuous (fun ε : ℝ => ε)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      have hoff := h.comp heps
      have hshift : Continuous (fun y : PParabolic.Sobolev p hD => v + y) :=
        continuous_const.add continuous_id
      have ht := hshift.continuousAt.tendsto.comp hoff
      simpa only [Function.comp_def] using ht
    have hposCont : Continuous
        (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass : PParabolic.Sobolev p hD → PParabolic.Sobolev p hD) :=
      PParabolic.FunctionSpaces.Internal.Replacement.Order.continuous_positivePartClass
    have hpos := hposCont.continuousAt.tendsto.comp hbase
    simpa only [Function.comp_def] using hpos
  have hpositiveLimit (ε : ℝ) : Tendsto
      (fun m => PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
        (vₘ m + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε)) atTop
      (𝓝 (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
        (v + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε))) := by
    have hadd : Tendsto (fun m => vₘ m + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε)
        atTop (𝓝 (v + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε)) :=
      hvlim.add tendsto_const_nhds
    exact PParabolic.FunctionSpaces.Internal.Replacement.Order.continuous_positivePartClass.continuousAt.tendsto.comp hadd
  refine ⟨vₘ,hvₘ,hvlim,hpositiveLimit, ?_, hlimit,hfinal⟩
  intro m ε hε
  rcases hvₘ m with ⟨φ,hφ,hc,hφD,hpair⟩
  let K₀ : Set (PParabolic.Space n) := tsupport φ
  have hK₀ : IsCompact K₀ := hc.isCompact
  have hK₀D : K₀ ⊆ D := hφD
  have hφmem : MemLp φ p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (hφ.continuous.memLp_of_hasCompactSupport hc).restrict D
  have hLp : (vₘ m).val.fst = hφmem.toLp φ := by rw [hpair]; rfl
  have hvae : ((vₘ m).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] φ := by
    filter_upwards [hφmem.coeFn_toLp] with x hx
    exact (congrArg (fun q : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D) =>
      (q : PParabolic.Space n → ℝ) x) hLp).trans hx
  have hvsupport : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K₀ → (vₘ m).val.fst x = 0 := by
    filter_upwards [hvae] with x hx
    intro hxK
    calc
      (vₘ m).val.fst x = φ x := hx
      _ = 0 := image_eq_zero_of_notMem_tsupport hxK
  exact (Wiener.Resolutivity.Dirichlet.source_compactOffset_positivePart_zeroTrace p hD hDb hfront
    (vₘ m) z f hfcont hfclass hboundary K₀ hK₀ hK₀D hvsupport).1 ε hε

/-- The fixed uniform boundary collar exists also when the source domain is
empty, where the relative collar assertion is vacuous. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_uniform_lateral_collar_full
    {n : ℕ} (hn : 1 ≤ n) {D : Set (PParabolic.Space n)} (hDb : Bornology.IsBounded D)
    (a b : ℝ) (F : PParabolic.Space n × ℝ → ℝ)
    (hFcont : ContinuousOn F (closure D ×ˢ Icc a b))
    (hboundary : ∀ x ∈ frontier D, ∀ t ∈ Icc a b, F (x,t) ≤ 0) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ closure D, ∀ t ∈ Icc a b,
        Metric.infDist x (frontier D) < δ → F (x,t) < ε := by
  intro ε hε
  by_cases hne : D.Nonempty
  · exact Wiener.Resolutivity.Dirichlet.source_uniform_lateral_collar hDb a b F hFcont hboundary
      (PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_frontier_nonempty_of_bounded_open hn hDb hne) ε hε
  · have hDempty : D = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    refine ⟨1, by norm_num, ?_⟩
    intro x hx
    simp only [hDempty, closure_empty, Set.mem_empty_iff_false] at hx

private theorem source_empty_sobolev_eq_zero
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDempty : D = ∅) (z : PParabolic.Sobolev p hD) : z = 0 := by
  apply PParabolic.Sobolev.value_injective p hD
  apply Lp.ext
  simp [hDempty]
  exact Filter.eventually_bot

/-- The fixed-time collar and compactly supported approximation work on
every bounded open source domain, including the empty set. -/
private theorem source_lateralPositivePart_admissible_full
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (v z : PParabolic.Sobolev p hD) (hv : v ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD)
    (f : PParabolic.Space n → ℝ) (hfcont : ContinuousOn f (closure D))
    (hfclass : f =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] z.val.fst)
    (hboundary : ∀ x ∈ frontier D, f x ≤ 0) :
    ∃ vₘ : ℕ → PParabolic.Sobolev p hD,
      (∀ m, (vₘ m).val ∈ PParabolic.FunctionSpaces.Internal.supportedSmoothPairs p D) ∧
      Tendsto vₘ atTop (𝓝 v) ∧
      (∀ ε : ℝ, Tendsto (fun m => PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
        (vₘ m + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε)) atTop
        (𝓝 (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
          (v + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε)))) ∧
      (∀ m (ε : ℝ), 0 < ε → ∃ K : Set (PParabolic.Space n), IsCompact K ∧ K ⊆ D ∧
        (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
          (vₘ m + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε)).val.fst x = 0) ∧
        ∃ w : PParabolic.FunctionSpaces.ZeroTraceClass p hD,
          w.val = (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
            (vₘ m + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε)).val) ∧
      Tendsto (fun ε : ℝ => PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
        (v + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε))
        (nhdsWithin 0 (Ioi 0)) (𝓝 (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (v + z))) ∧
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (v + z) ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD := by
  by_cases hne : D.Nonempty
  · exact PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_lateralPositivePart_admissible p hD hDb
      (PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_frontier_nonempty_of_bounded_open hn hDb hne) v z hv f hfcont hfclass hboundary
  · have hDempty : D = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hall (q : PParabolic.Sobolev p hD) : q = 0 := source_empty_sobolev_eq_zero p hD hDempty q
    obtain ⟨vₘ,hvₘ,hvlim⟩ := source_zeroTrace_supported_smooth_approximation p hD v hv
    refine ⟨vₘ,hvₘ,hvlim,?_,?_,?_,?_⟩
    · intro ε
      have hf : (fun m => PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
          (vₘ m + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε)) = fun _ => (0 : PParabolic.Sobolev p hD) := by
        funext m
        exact hall _
      rw [hf, hall (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
        (v + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε))]
      exact tendsto_const_nhds
    · intro m ε _hε
      refine ⟨∅, isCompact_empty, Set.empty_subset D, ?_, 0, ?_⟩
      · simp [hDempty]
      · rw [hall (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
        (vₘ m + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε))]
        rfl
    · have hf : (fun ε : ℝ => PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
          (v + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb z ε)) = fun _ => (0 : PParabolic.Sobolev p hD) := by
        funext ε
        exact hall _
      rw [hf, hall (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (v+z))]
      exact tendsto_const_nhds
    · rw [hall (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (v+z))]
      exact (PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD).zero_mem

/-- At almost every source time the original zero-trace correction admits
the compactly supported approximants and both source truncation limits. -/
theorem _root_.PParabolic.Comparison.Internal.Resolutivity.Dirichlet.source_continuousLift_approximation_ae
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a b : ℝ}
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (ℓ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD)
    (F : PParabolic.Space n × ℝ → ℝ) (hFcont : ContinuousOn F (closure D ×ˢ Icc a b))
    (hFval : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((ℓ t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F (x,t.val)))
    (hboundary : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ∀ x ∈ frontier D, F (x,t.val) ≤ 0) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∃ vₘ : ℕ → PParabolic.Sobolev p hD,
      (∀ m, (vₘ m).val ∈ PParabolic.FunctionSpaces.Internal.supportedSmoothPairs p D) ∧
      Tendsto vₘ atTop (𝓝 (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t))) ∧
      (∀ ε : ℝ, Tendsto (fun m => PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
        (vₘ m + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb (ℓ t) ε)) atTop
        (𝓝 (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
          (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t) + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb (ℓ t) ε)))) ∧
      (∀ m (ε : ℝ), 0 < ε → ∃ K : Set (PParabolic.Space n), IsCompact K ∧ K ⊆ D ∧
        (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
          (vₘ m + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb (ℓ t) ε)).val.fst x = 0) ∧
        ∃ w : PParabolic.FunctionSpaces.ZeroTraceClass p hD,
          w.val = (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
            (vₘ m + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb (ℓ t) ε)).val) ∧
      Tendsto (fun ε : ℝ => PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
        (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t) + PParabolic.Comparison.Internal.Resolutivity.Dirichlet.sobolevOffsetClass p hD hDb (ℓ t) ε))
        (nhdsWithin 0 (Ioi 0))
        (𝓝 (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t) + ℓ t))) ∧
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t) + ℓ t)
        ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD := by
  filter_upwards [hFval] with t ht
  have hslice : ContinuousOn (fun x : PParabolic.Space n => F (x,t.val)) (closure D) := by
    apply hFcont.comp (continuous_id.prodMk continuous_const).continuousOn
    intro x hx
    exact ⟨hx, t.property.1.le, t.property.2.le⟩
  have hv : PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t) ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p hD := by
    change (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t)).val ∈ PParabolic.FunctionSpaces.zeroTraceGraph p hD
    exact (u t).val.fst.property
  exact Wiener.Resolutivity.Dirichlet.source_lateralPositivePart_admissible_full hn p hD hDb
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraphToSobolev p hD (u t)) (ℓ t) hv (fun x => F (x,t.val))
    hslice ht.symm (fun x hx => hboundary (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x hx)


end Wiener.Resolutivity.Dirichlet
end
