/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.Sobolev.Periodic.SmoothGraph
public import PParabolic.FunctionSpaces.Sobolev.Periodic.PeriodicSmoothing
import Mathlib.MeasureTheory.Function.LpSpace.Complete

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.style.haveILetI false

noncomputable section

namespace PParabolic.FunctionSpaces.Internal.Periodic

theorem exists_smooth_graph_approximation {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] {p : Exponent}
    (u : Graph n ℓ p) :
    ∃ uSeq : ℕ → Graph n ℓ p,
      (∀ k,
        (value (uSeq k) : FlatTorus n ℓ → ℝ) =ᵐ[torusVolume n ℓ]
          periodicSmooth k (value2 u : FlatTorus n ℓ → ℝ) ∧
        (gradient (uSeq k) : FlatTorus n ℓ → HilbertVec n) =ᵐ[torusVolume n ℓ]
          periodicSmooth k (gradient u : FlatTorus n ℓ → HilbertVec n) ∧
        (value2 (uSeq k) : FlatTorus n ℓ → ℝ) =ᵐ[torusVolume n ℓ]
          periodicSmooth k (value2 u : FlatTorus n ℓ → ℝ)) ∧
      Tendsto (fun k => value (uSeq k)) atTop (𝓝 (value u)) ∧
      Tendsto (fun k => gradient (uSeq k)) atTop (𝓝 (gradient u)) ∧
      Tendsto (fun k => value2 (uSeq k)) atTop (𝓝 (value2 u)) := by
  classical
  let μ : Measure (FlatTorus n ℓ) := torusVolume n ℓ
  let pTwo : Exponent := ⟨2, by norm_num⟩
  let smoothValue : ℕ → FlatTorus n ℓ → ℝ :=
    fun k => periodicSmooth k (value2 u : FlatTorus n ℓ → ℝ)
  let smoothGradient : ℕ → FlatTorus n ℓ → HilbertVec n :=
    fun k => periodicSmooth k (gradient u : FlatTorus n ℓ → HilbertVec n)
  let uSeq : ℕ → Graph n ℓ p := fun k =>
    Classical.choose (exists_smooth_graph p (periodicSmooth_gradient u k).1)
  have hseq (k : ℕ) :
      (value (uSeq k) : FlatTorus n ℓ → ℝ) =ᵐ[μ] smoothValue k ∧
      (gradient (uSeq k) : FlatTorus n ℓ → HilbertVec n) =ᵐ[μ] smoothGradient k ∧
      (value2 (uSeq k) : FlatTorus n ℓ → ℝ) =ᵐ[μ] smoothValue k := by
    have hs := Classical.choose_spec (exists_smooth_graph p (periodicSmooth_gradient u k).1)
    refine ⟨hs.1, ?_, hs.2.2⟩
    exact hs.2.1.trans <| by
      filter_upwards with z
      exact congrFun (periodicSmooth_gradient u k).2 z
  have hvalue2p : MemLp (value2 u : FlatTorus n ℓ → ℝ) p.q μ :=
    (Lp.memLp (value u)).ae_eq u.property.1
  have hgradientp : MemLp (gradient u : FlatTorus n ℓ → HilbertVec n) p.q μ :=
    Lp.memLp _
  have hvalue2two : MemLp (value2 u : FlatTorus n ℓ → ℝ) 2 μ := Lp.memLp _
  have hvalueSmoothError :
      Tendsto (fun k => eLpNorm
        (smoothValue k - (value u : FlatTorus n ℓ → ℝ)) p.q μ) atTop (𝓝 0) := by
    have ht := tendsto_periodicSmooth_sub p hvalue2p
    refine Filter.Tendsto.congr (fun k => eLpNorm_congr_ae ?_) ht
    filter_upwards [u.property.1.symm] with z hz
    simp [smoothValue, hz]
  have hgradientSmoothError :
      Tendsto (fun k => eLpNorm
        (smoothGradient k - (gradient u : FlatTorus n ℓ → HilbertVec n)) p.q μ) atTop (𝓝 0) := by
    simpa only [smoothGradient] using tendsto_periodicSmooth_sub p hgradientp
  have hvalueError :
      Tendsto (fun k => eLpNorm
        ((value (uSeq k) : FlatTorus n ℓ → ℝ) - (value u : FlatTorus n ℓ → ℝ)) p.q μ)
        atTop (𝓝 0) := by
    apply hvalueSmoothError.congr
    intro k
    exact eLpNorm_congr_ae ((hseq k).1.symm.sub Filter.EventuallyEq.rfl)
  have hgradientError :
      Tendsto (fun k => eLpNorm
        ((gradient (uSeq k) : FlatTorus n ℓ → HilbertVec n) -
          (gradient u : FlatTorus n ℓ → HilbertVec n))
        p.q μ) atTop (𝓝 0) := by
    apply hgradientSmoothError.congr
    intro k
    exact eLpNorm_congr_ae ((hseq k).2.1.symm.sub Filter.EventuallyEq.rfl)
  have hvalueTendsto : Tendsto (fun k => value (uSeq k)) atTop (𝓝 (value u)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun k => value (uSeq k)) (value u)).2 hvalueError
  have hgradientTendsto : Tendsto (fun k => gradient (uSeq k)) atTop (𝓝 (gradient u)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun k => gradient (uSeq k)) (gradient u)).2
      hgradientError
  have hpTwo : pTwo.q = 2 := by norm_num [pTwo, Exponent.q]
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hvalue2pTwo : MemLp (value2 u : FlatTorus n ℓ → ℝ) pTwo.q μ := by
    simpa [pTwo, Exponent.q] using hvalue2two
  have hvalue2SmoothError :
      Tendsto (fun k => eLpNorm
        (smoothValue k - (value2 u : FlatTorus n ℓ → ℝ)) 2 μ) atTop (𝓝 0) := by
    simpa only [smoothValue, hpTwo] using
      (tendsto_periodicSmooth_sub pTwo hvalue2pTwo)
  have hvalue2Error :
      Tendsto (fun k => eLpNorm
        ((value2 (uSeq k) : FlatTorus n ℓ → ℝ) - (value2 u : FlatTorus n ℓ → ℝ)) 2 μ)
        atTop (𝓝 0) := by
    apply hvalue2SmoothError.congr
    intro k
    exact eLpNorm_congr_ae ((hseq k).2.2.symm.sub Filter.EventuallyEq.rfl)
  have hvalue2Tendsto : Tendsto (fun k => value2 (uSeq k)) atTop (𝓝 (value2 u)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun k => value2 (uSeq k)) (value2 u)).2 hvalue2Error
  refine ⟨uSeq, ?_, hvalueTendsto, hgradientTendsto, hvalue2Tendsto⟩
  intro k
  simpa [μ, smoothValue, smoothGradient] using hseq k

end PParabolic.FunctionSpaces.Internal.Periodic
