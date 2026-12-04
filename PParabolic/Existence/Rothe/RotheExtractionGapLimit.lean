/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheExtractionTimeBridge
public import PParabolic.Existence.Rothe.RotheUniqueEuler
import PParabolic.Existence.Rothe.RotheTracesAssembly
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Order.Filter.Defs
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


@[expose] public section
noncomputable section
namespace Wiener.Existence.Rothe
open MeasureTheory Filter
open scoped Topology Wiener.Existence.Rothe
open Wiener.Evolution Wiener.Resolutivity.Obstacle

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheGapLimitVAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedAddCommGroup d.V :=
  PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheGapLimitVSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : NormedSpace ℝ d.V :=
  PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p (D := d.D)
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheGapLimitVModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.V := (PParabolic.Existence.Internal.Existence.Rothe.rotheGapLimitVSpace d).toModule

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheExtraction_gap_limit {n : ℕ} {p : PParabolic.Exponent}
    (hn : 1 ≤ n) (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (sigma : ℕ → ℕ) (hsigma : StrictMono sigma)
    (err : ℕ → Lp d.H 2 (PParabolic.FunctionSpaces.timeMeasure d.T))
    (herr : ∀ j, (err j : ℝ → d.H) =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (fun t => PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (sigma j + 1) (by omega)
          (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (by omega)) t -
        PParabolic.Existence.Internal.Existence.Rothe.eulerC6HInclusion d
          (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d (sigma j + 1) (by omega)
            (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (by omega)) t)))
    (C : ℝ)
    (hbound : ∀ j, ‖err j‖ ^ 2 ≤
      C * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d (sigma j + 1) (by omega)) :
    (∀ j, MemLp
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (sigma j + 1) (by omega)
          (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (by omega)) t.val -
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d (sigma j + 1) (by omega)
            (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (by omega)) t.val))
      2 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) ∧
    Tendsto (fun j => lpNorm
      (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (sigma j + 1) (by omega)
          (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (by omega)) t.val -
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d (sigma j + 1) (by omega)
            (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (by omega)) t.val))
      2 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) atTop (𝓝 0) := by
  have hNat : Tendsto (fun j : ℕ => ((sigma j + 1 : ℕ) : ℝ)) atTop atTop := by
    refine Filter.tendsto_atTop.2 ?_
    intro b
    obtain ⟨m, hm⟩ := exists_nat_gt b
    have hEventually : ∀ᶠ j : ℕ in atTop, m + 1 ≤ sigma j :=
      (Filter.tendsto_atTop.1 hsigma.tendsto_atTop) (m + 1)
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.1 hEventually
    apply Filter.eventually_atTop.2
    refine ⟨J, ?_⟩
    intro j hj
    have hσj := hJ j hj
    have hlarge : m ≤ sigma j + 1 := by omega
    have hcast : (m : ℝ) ≤ ((sigma j + 1 : ℕ) : ℝ) := by exact_mod_cast hlarge
    linarith
  have hTau : Tendsto
      (fun j => PParabolic.Existence.Internal.Existence.Rothe.eulerTau d (sigma j + 1) (by omega)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun j => d.T / ((sigma j + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hNat
    simpa [PParabolic.Existence.Internal.Existence.Rothe.eulerTau] using hdiv
  have hUpper : Tendsto
      (fun j => C * PParabolic.Existence.Internal.Existence.Rothe.eulerTau d (sigma j + 1) (by omega)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hTau)
  have hErrNorm : Tendsto (fun j => ‖err j‖) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro a ha
      filter_upwards with j
      have hn0 : 0 ≤ ‖err j‖ := norm_nonneg _
      linarith
    · intro b hb
      have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
      have hEventually := (tendsto_order.1 hUpper).2 (b ^ 2) hb2
      filter_upwards [hEventually, Filter.Eventually.of_forall hbound] with j hsmall hsq
      have hnorm0 : 0 ≤ ‖err j‖ := norm_nonneg _
      nlinarith
  have hgap (j : ℕ) :
      lpNorm
        (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (sigma j + 1) (by omega)
          (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (by omega)) t.val -
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d (sigma j + 1) (by omega)
              (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (by omega)) t.val))
        2 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T) = ‖err j‖ := by
    exact PParabolic.Existence.Internal.Existence.Rothe.rothe_extraction_time_gap_norm d (sigma j + 1) (by omega)
      (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (by omega))
      (err j) (herr j)
  constructor
  · intro j
    exact PParabolic.Existence.Internal.Existence.Rothe.sourceEulerGap_memLp d (sigma j + 1) (by omega)
      (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (by omega))
  · have hEq :
        (fun j => lpNorm
          (fun t : PParabolic.FunctionSpaces.Evolution.Time 0 d.T => PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt d (sigma j + 1) (by omega)
              (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (by omega)) t.val -
            PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (D := d.D) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              (PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt d (sigma j + 1) (by omega)
                (PParabolic.Existence.Internal.Existence.Rothe.sourceUniqueEulerKnots hn d epsilon he (sigma j + 1) (by omega)) t.val))
          2 (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 d.T)) = fun j => ‖err j‖ := by
      funext j
      exact hgap j
    rw [hEq]
    exact hErrNorm

end Wiener.Existence.Rothe
end
