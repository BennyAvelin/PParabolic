/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.Sobolev.Periodic.GraphCarrier
import PParabolic.Analysis.ConjugateExponent
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Topology.Defs.Sequences

@[expose] public section

open MeasureTheory
open Filter
open Topology
open scoped ENNReal

set_option linter.style.haveILetI false
noncomputable section

namespace PParabolic.FunctionSpaces.Internal.Periodic

private theorem memLp_continuous_torus {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {g : FlatTorus n ℓ → ℝ} (hg : Continuous g) (q : ℝ≥0∞) :
    MemLp g q (torusVolume n ℓ) := by
  have hμ : IsFiniteMeasure (torusVolume n ℓ) := by
    refine ⟨?_⟩
    rw [torusVolume_univ]
    finiteness
  haveI : IsFiniteMeasure (torusVolume n ℓ) := hμ
  obtain ⟨C, hC⟩ := (isCompact_univ.image hg).isBounded.exists_norm_le
  have hbound : ∀ᵐ z ∂torusVolume n ℓ, ‖g z‖ ≤ C :=
    ae_of_all _ fun z => hC (g z) ⟨z, Set.mem_univ _, rfl⟩
  exact (memLp_top_of_bound hg.aestronglyMeasurable C hbound).mono_exponent (by simp)

private def graphValueProjection {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] (p : Exponent) :
    GraphProduct n ℓ p →L[ℝ] ValueLp n ℓ p :=
  WithLp.fstL 1 ℝ _ _

private def graphTailProjection {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] (p : Exponent) :
    GraphProduct n ℓ p →L[ℝ] WithLp 1 (GradientLp n ℓ p × ValueL2 n ℓ) :=
  WithLp.sndL 1 ℝ _ _

private def graphGradientProjection {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] (p : Exponent) :
    GraphProduct n ℓ p →L[ℝ] GradientLp n ℓ p :=
  (WithLp.fstL 1 ℝ _ _).comp (graphTailProjection p)

private def graphValue2Projection {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] (p : Exponent) :
    GraphProduct n ℓ p →L[ℝ] ValueL2 n ℓ :=
  (WithLp.sndL 1 ℝ _ _).comp (graphTailProjection p)

private theorem isClosed_value_diagonal {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {p : Exponent} :
    IsClosed {z : ValueLp n ℓ p × ValueL2 n ℓ |
      (z.1 : FlatTorus n ℓ → ℝ) =ᵐ[torusVolume n ℓ] (z.2 : FlatTorus n ℓ → ℝ)} := by
  apply IsSeqClosed.isClosed
  intro zs z hzs hlim
  have hfirst : Tendsto (fun k => (zs k).1) atTop (𝓝 z.1) :=
    (continuous_fst.tendsto z).comp hlim
  have hsecond : Tendsto (fun k => (zs k).2) atTop (𝓝 z.2) :=
    (continuous_snd.tendsto z).comp hlim
  have hfirstMeasure : TendstoInMeasure (torusVolume n ℓ)
      (fun k => (zs k).1) atTop z.1 := tendstoInMeasure_of_tendsto_Lp hfirst
  have hsecondMeasure : TendstoInMeasure (torusVolume n ℓ)
      (fun k => (zs k).2) atTop z.2 := tendstoInMeasure_of_tendsto_Lp hsecond
  change ∀ k, (zs k).1 =ᵐ[torusVolume n ℓ] (zs k).2 at hzs
  have hfirstMeasure' : TendstoInMeasure (torusVolume n ℓ)
      (fun k => (zs k).2) atTop z.1 :=
    hfirstMeasure.congr_left fun k => hzs k
  exact tendstoInMeasure_ae_unique hfirstMeasure' hsecondMeasure

private noncomputable def graphTestOperator {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    (p : Exponent) (i : Fin n) (φ : FlatTorus n ℓ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ quotient ℓ)) :
    GraphProduct n ℓ p →L[ℝ] ℝ := by
  let μ := torusVolume n ℓ
  let hφcont : Continuous φ := continuous_of_continuous_quotient_lift hφ.continuous
  let hgradVec : Continuous (periodicGradient ℓ φ) := continuous_periodicGradient hφ
  let hgrad : Continuous (fun z => periodicGradient ℓ φ z i) := by
    have heval : Continuous (fun v : HilbertVec n => v i) := by fun_prop
    exact heval.comp hgradVec
  let qTest : ℝ≥0∞ := ENNReal.ofReal p.conjugate
  haveI : Fact (1 ≤ qTest) := by
    refine ⟨?_⟩
    simpa [qTest, Exponent.dual_q] using
      (inferInstance : Fact (1 ≤ p.dual.q)).out
  let hgradLp : Lp ℝ qTest μ :=
    (memLp_continuous_torus hgrad qTest).toLp _
  let hφLp : Lp ℝ qTest μ :=
    (memLp_continuous_torus hφcont qTest).toLp _
  haveI : ENNReal.HolderConjugate qTest p.q := by
    simpa [qTest, Exponent.dual_q] using p.holder_conjugate.symm
  let first : ValueLp n ℓ p →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ qTest p.q hgradLp
  let coordinate : HilbertVec n →L[ℝ] ℝ :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i)
  let second : GradientLp n ℓ p →L[ℝ] ℝ :=
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ qTest p.q hφLp).comp
      (coordinate.compLpL p.q μ)
  exact first.comp (graphValueProjection p) + second.comp (graphGradientProjection p)

private theorem graphTestOperator_apply {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    (p : Exponent) (i : Fin n) (φ : FlatTorus n ℓ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ quotient ℓ)) (u : GraphProduct n ℓ p) :
    graphTestOperator p i φ hφ u =
      (∫ z, u.fst z * periodicGradient ℓ φ z i ∂torusVolume n ℓ) +
        (∫ z, u.snd.fst z i * φ z ∂torusVolume n ℓ) := by
  let hφcont : Continuous φ := continuous_of_continuous_quotient_lift hφ.continuous
  let hgradVec : Continuous (periodicGradient ℓ φ) := continuous_periodicGradient hφ
  let hgrad : Continuous (fun z => periodicGradient ℓ φ z i) := by
    have heval : Continuous (fun v : HilbertVec n => v i) := by fun_prop
    exact heval.comp hgradVec
  let qTest : ℝ≥0∞ := ENNReal.ofReal p.conjugate
  haveI : Fact (1 ≤ qTest) := by
    refine ⟨?_⟩
    simpa [qTest, Exponent.dual_q] using
      (inferInstance : Fact (1 ≤ p.dual.q)).out
  let hgradLp : Lp ℝ qTest (torusVolume n ℓ) :=
    (memLp_continuous_torus hgrad qTest).toLp _
  let hφLp : Lp ℝ qTest (torusVolume n ℓ) :=
    (memLp_continuous_torus hφcont qTest).toLp _
  haveI : ENNReal.HolderConjugate qTest p.q := by
    simpa [qTest, Exponent.dual_q] using p.holder_conjugate.symm
  let coordinate : HilbertVec n →L[ℝ] ℝ :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i)
  dsimp [graphTestOperator, graphValueProjection, graphGradientProjection,
    graphTailProjection]
  simp only [add_apply, ContinuousLinearMap.comp_apply, WithLp.fstL_apply,
    WithLp.sndL_apply]
  rw [ContinuousLinearMap.lpPairing_eq_integral,
    ContinuousLinearMap.lpPairing_eq_integral]
  congr 1
  · apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp (memLp_continuous_torus hgrad qTest)] with z hz
    rw [hz]
    exact mul_comm _ _
  · apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp (memLp_continuous_torus hφcont qTest),
      ContinuousLinearMap.coeFn_compLpL coordinate u.snd.fst] with z hφz hcoord
    rw [hφz, hcoord]
    exact mul_comm _ _

theorem isClosed_graph {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] (p : Exponent) :
    IsClosed (graphSubmodule n ℓ p : Set (GraphProduct n ℓ p)) := by
  let D : Set (ValueLp n ℓ p × ValueL2 n ℓ) :=
    {z | (z.1 : FlatTorus n ℓ → ℝ) =ᵐ[torusVolume n ℓ]
      (z.2 : FlatTorus n ℓ → ℝ)}
  let valueMap : GraphProduct n ℓ p →L[ℝ] ValueLp n ℓ p × ValueL2 n ℓ :=
    (graphValueProjection p).prod (graphValue2Projection p)
  let Index := Σ φ : FlatTorus n ℓ → ℝ,
    {hφ : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ quotient ℓ) // True}
  let W : Set (GraphProduct n ℓ p) :=
    ⋂ t : Index, ⋂ i : Fin n, (graphTestOperator p i t.1 t.2.1).ker
  have hD : IsClosed D := isClosed_value_diagonal
  have hvalue : IsClosed (valueMap ⁻¹' D) := hD.preimage valueMap.continuous
  have hW : IsClosed W := by
    apply isClosed_iInter
    intro t
    apply isClosed_iInter
    intro i
    exact (graphTestOperator p i t.1 t.2.1).isClosed_ker
  have hset : (graphSubmodule n ℓ p : Set (GraphProduct n ℓ p)) =
      valueMap ⁻¹' D ∩ W := by
    ext u
    change GraphConditions u ↔ u ∈ valueMap ⁻¹' D ∩ W
    constructor
    · intro hu
      have hW : u ∈ W := by
        simp only [W, Set.mem_iInter]
        intro t i
        change graphTestOperator p i t.1 t.2.1 u = 0
        rw [graphTestOperator_apply]
        have hweak := hu.2 t.1 t.2.1 i
        linarith
      exact ⟨by simpa [valueMap, D, graphValueProjection, graphValue2Projection,
          graphTailProjection] using hu.1, hW⟩
    · rintro ⟨hvalue, hweak⟩
      constructor
      · simpa [valueMap, D, graphValueProjection, graphValue2Projection,
          graphTailProjection] using hvalue
      · intro φ hφ i
        have hweak' : ∀ t : Index, ∀ i : Fin n,
            graphTestOperator p i t.1 t.2.1 u = 0 := by
          simp only [W, Set.mem_iInter] at hweak
          intro t i
          have hz := hweak t i
          change graphTestOperator p i t.1 t.2.1 u = 0 at hz
          exact hz
        have hz := hweak' ⟨φ, ⟨hφ, trivial⟩⟩ i
        rw [graphTestOperator_apply] at hz
        linarith
  rw [hset]
  exact hvalue.inter hW

end PParabolic.FunctionSpaces.Internal.Periodic
