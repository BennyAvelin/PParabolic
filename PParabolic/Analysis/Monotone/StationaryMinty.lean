/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Monotone.StationaryProjectionZero
public import Mathlib.Analysis.Normed.Module.DoubleDual
import PParabolic.Analysis.BochnerFoundations.WeakCompactness
import PParabolic.Analysis.Monotone.ContinuousMinty
import PParabolic.Analysis.ScalarLpReflexivity
import PParabolic.Analysis.StrongDualReflexivity
import PParabolic.Analysis.LpDuality.InnerPairing
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Seminorm
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Sequences
import PParabolic.Analysis.Monotone.VectorSuperposition
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


/-! The limit-identification step for the direct stationary Browder--Minty
argument. -/

@[expose] public section

open Filter
open scoped Topology

namespace Wiener.Resolutivity.Obstacle

private theorem stationary_minty_variational
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V → StrongDual ℝ V) (uSeq : ℕ → V) (u : V)
    (b : StrongDual ℝ V)
    (hmono : ∀ x y : V, 0 ≤ (B x - B y) (x - y))
    (hu : ∀ L : StrongDual ℝ V,
      Tendsto (fun j => L (uSeq j)) atTop (𝓝 (L u)))
    (hB : ∀ x : V, Tendsto (fun j => B (uSeq j) x) atTop (𝓝 (b x)))
    (hdiag : ∀ eps : ℝ, 0 < eps → ∀ᶠ j in atTop,
      B (uSeq j) (uSeq j) ≤ b u + eps) :
    ∀ v : V, 0 ≤ (b - B v) (u - v) := by
  intro v
  have hmono_j (j : ℕ) :
      0 ≤ (B (uSeq j) - B v) (uSeq j - v) := hmono (uSeq j) v
  have hcross := ((hB v).add (hu (B v))).sub
    (tendsto_const_nhds (x := B v v))
  have hle (eps : ℝ) (heps : 0 < eps) :
      b v + B v u - B v v ≤ b u + eps := by
    apply le_of_tendsto hcross
    filter_upwards [hdiag eps heps] with j hj
    have hm := hmono_j j
    simp only [sub_apply, map_sub] at hm
    change _ ≤ b u + eps
    linarith only [hm, hj]
  have hle' : b v + B v u - B v v ≤ b u :=
    le_of_forall_pos_le_add hle
  simp only [sub_apply, map_sub]
  linarith only [hle']

/-- The stationary Minty limit step: the Galerkin zeros supplied by the
projection theorem have a common weakly convergent subsequence; its
dual limit is the source datum by density, and Minty's argument identifies the
operator value with that same datum. -/
theorem _root_.PParabolic.Analysis.Internal.Resolutivity.Obstacle.stationary_minty_step
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [TopologicalSpace.SeparableSpace V]
    (B : V → StrongDual ℝ V) (f : StrongDual ℝ V)
    (hB : Continuous B)
    (hBbounded : ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ,
      ∀ v : V, ‖v‖ ≤ R → ‖B v‖ ≤ C)
    (hmono : ∀ x y : V, 0 ≤ (B x - B y) (x - y))
    (hCoercive : ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧
      ∀ v : V, R ≤ ‖v‖ → M ≤ (B v) v / ‖v‖)
    (hVreflexive : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V)) :
    ∃ (x : ℕ → V) (E : ℕ → Submodule ℝ V) (uSeq : ℕ → V)
      (u : V) (b : StrongDual ℝ V) (σ : ℕ → ℕ),
      DenseRange x ∧ Monotone E ∧
      (∀ j, E j = Submodule.span ℝ (Set.range fun k : Fin j => x k)) ∧
      (∀ j, FiniteDimensional ℝ (E j)) ∧
      Dense ((⨆ j, E j : Submodule ℝ V) : Set V) ∧
      (∀ j, uSeq j ∈ E j) ∧
      (∀ j, ∀ v : E j, (B (uSeq j) - f) v = 0) ∧
      (∃ C : ℝ, ∀ j, ‖B (uSeq j)‖ ≤ C) ∧
      StrictMono σ ∧
      (∀ L : StrongDual ℝ V,
        Tendsto (fun k => L (uSeq (σ k))) atTop (𝓝 (L u))) ∧
      (∀ L : StrongDual ℝ (StrongDual ℝ V),
        Tendsto (fun k => L (B (uSeq (σ k)))) atTop (𝓝 (L b))) ∧
      (∀ j, ∀ v : E j, ∀ᶠ k in atTop,
        B (uSeq (σ k)) (v : V) = f (v : V)) ∧
      (∀ k, B (uSeq (σ k)) (uSeq (σ k)) = f (uSeq (σ k))) ∧
      f u = b u ∧
      Tendsto (fun k => B (uSeq (σ k)) (uSeq (σ k))) atTop (𝓝 (b u)) ∧
      (∀ v : V, 0 ≤ (b - B v) (u - v)) ∧
      (∀ w : V, ∀ lam : ℝ, 0 < lam → 0 ≤ (b - B (u - lam • w)) w) ∧
      (∀ w : V, 0 ≤ (b - B u) w) ∧ b = B u ∧ b = f ∧ B u = f := by
  obtain ⟨x, E, hx, hEmono, hspan, hfinite, hdense, R, hR,
    hRpair, S, hS, hstrict, hsolutions⟩ :=
    PParabolic.Analysis.Internal.Resolutivity.Obstacle.exists_uniformly_bounded_stationary_galerkin_zeros B f hB hCoercive
  choose L r hr hlarge Φ hformula hcontinuous hangle ξ hξball hΦzero hgal hdimzero
      hnorm using hsolutions
  let uSeq : ℕ → V := fun j => ((L j (ξ j) : E j) : V)
  have huMem (j : ℕ) : uSeq j ∈ E j := (L j (ξ j)).property
  have hgalerkin (j : ℕ) (v : E j) : (B (uSeq j) - f) v = 0 := by
    simpa only [uSeq] using hgal j v
  have huBound : ∃ C : ℝ, ∀ j, ‖uSeq j‖ ≤ C := ⟨S, hnorm⟩
  obtain ⟨u, σ, hσ, huWeak, _huLower⟩ :=
    PParabolic.Analysis.Internal.BochnerFoundations.exists_reflexive_weak_subsequence hVreflexive uSeq huBound
  obtain ⟨C, hBbound⟩ := hBbounded S hS.le
  have hBSeqBound : ∃ C : ℝ, ∀ j, ‖B (uSeq (σ j))‖ ≤ C := by
    exact ⟨C, fun j => hBbound (uSeq (σ j)) (hnorm (σ j))⟩
  obtain ⟨b, τ, hτ, hBWeak, _hBLower⟩ :=
    PParabolic.Analysis.Internal.BochnerFoundations.exists_reflexive_weak_subsequence
      (PParabolic.Analysis.Internal.inclusionInDoubleDual_surjective_strongDual hVreflexive)
      (fun j => B (uSeq (σ j))) hBSeqBound
  let ρ : ℕ → ℕ := σ ∘ τ
  have hρ : StrictMono ρ := hσ.comp hτ
  let uDiag : ℕ → V := fun k => uSeq (ρ k)
  have huDiagWeak (T : StrongDual ℝ V) :
      Tendsto (fun k => T (uDiag k)) atTop (𝓝 (T u)) := by
    exact (huWeak T).comp hτ.tendsto_atTop
  have hBDiagWeak (T : StrongDual ℝ (StrongDual ℝ V)) :
      Tendsto (fun k => T (B (uDiag k))) atTop (𝓝 (T b)) := by
    exact hBWeak T
  have hTests (j : ℕ) (v : E j) : ∀ᶠ k in atTop,
      B (uDiag k) (v : V) = f (v : V) := by
    have hN : ∀ᶠ k in atTop, j ≤ ρ k := tendsto_atTop.1 hρ.tendsto_atTop j
    filter_upwards [hN] with k hk
    have hmem : v.val ∈ E (ρ k) := hEmono hk v.property
    have hzero := hgalerkin (ρ k) ⟨v.val, hmem⟩
    exact sub_eq_zero.mp (by simpa only [sub_apply, map_sub] using hzero)
  have hbfOnDense (i : ℕ) : b (x i) = f (x i) := by
    have hxi : x i ∈ E (i + 1) := by
      rw [hspan]
      exact Submodule.subset_span ⟨⟨i, Nat.lt_succ_self i⟩, rfl⟩
    have hweakEval := hBDiagWeak (NormedSpace.inclusionInDoubleDual ℝ V (x i))
    have hweakPoint : Tendsto (fun k => B (uDiag k) (x i)) atTop (𝓝 (b (x i))) := by
      change Tendsto (fun k => B (uDiag k) (x i)) atTop (𝓝 (b (x i))) at hweakEval
      exact hweakEval
    have hevent := hTests (i + 1) ⟨x i, hxi⟩
    have hEq : (fun k => B (uDiag k) (x i)) =ᶠ[atTop] fun _ => f (x i) := by
      filter_upwards [hevent] with k hk
      exact hk
    have hconstant : Tendsto (fun _ : ℕ => f (x i)) atTop (𝓝 (b (x i))) :=
      Tendsto.congr' hEq hweakPoint
    exact tendsto_nhds_unique hconstant tendsto_const_nhds
  have hbf : b = f := by
    have hclosed : IsClosed {v : V | b v = f v} := isClosed_eq b.continuous f.continuous
    have hsubset : Set.range x ⊆ {v : V | b v = f v} := by
      rintro v ⟨i, rfl⟩
      exact hbfOnDense i
    have hcl := closure_minimal hsubset hclosed
    apply ContinuousLinearMap.ext
    intro v
    exact hcl (hx v)
  have hdiagIdentity (k : ℕ) :
      B (uDiag k) (uDiag k) = f (uDiag k) := by
    have hzero := hgalerkin (ρ k) ⟨uSeq (ρ k), huMem (ρ k)⟩
    exact sub_eq_zero.mp (by simpa only [sub_apply, map_sub] using hzero)
  have hdiagLimit :
      Tendsto (fun k => B (uDiag k) (uDiag k)) atTop (𝓝 (b u)) := by
    have hEq : (fun k => B (uDiag k) (uDiag k)) = fun k => f (uDiag k) := by
      funext k
      exact hdiagIdentity k
    rw [hEq]
    simpa only [hbf] using huDiagWeak f
  have hfub : f u = b u := congrArg (fun L : StrongDual ℝ V => L u) hbf.symm
  have hdiag : ∀ eps : ℝ, 0 < eps → ∀ᶠ k in atTop,
      B (uDiag k) (uDiag k) ≤ b u + eps := by
    intro eps heps
    filter_upwards [(tendsto_order.1 hdiagLimit).2 (b u + eps) (by linarith)] with k hk
    exact hk.le
  have hvariational := Wiener.Resolutivity.Obstacle.stationary_minty_variational B uDiag u b hmono huDiagWeak
    (fun v => by
      have heval := hBDiagWeak (NormedSpace.inclusionInDoubleDual ℝ V v)
      change Tendsto (fun k => B (uDiag k) v) atTop (𝓝 (b v)) at heval
      exact heval) hdiag
  have hbBu := PParabolic.Analysis.Internal.continuous_monotone_minty B hB hmono uDiag u b
    huDiagWeak (fun v => by
      have heval := hBDiagWeak (NormedSpace.inclusionInDoubleDual ℝ V v)
      change Tendsto (fun k => B (uDiag k) v) atTop (𝓝 (b v)) at heval
      exact heval) hdiag
  have hdirectional : ∀ w : V, ∀ lam : ℝ, 0 < lam →
      0 ≤ (b - B (u - lam • w)) w := by
    intro w lam hlam
    have h := hvariational (u - lam • w)
    have heq : u - (u - lam • w) = lam • w := by module
    rw [heq, map_smul, smul_eq_mul] at h
    exact (mul_nonneg_iff_of_pos_left hlam).mp h
  have hOneSide : ∀ w : V, 0 ≤ (b - B u) w := by
    intro w
    rw [hbBu]
    simp
  have hBu : B u = f := hbBu.symm.trans hbf
  refine ⟨x, E, uSeq, u, b, ρ, hx, hEmono, hspan, hfinite, hdense,
    huMem, hgalerkin, ?_, hρ, ?_, ?_, hTests, hdiagIdentity, hfub, hdiagLimit, hvariational,
    hdirectional, hOneSide, hbBu, hbf, hBu⟩
  · obtain ⟨C, hC⟩ := hBbounded S hS.le
    exact ⟨C, fun j => hC (uSeq j) (hnorm j)⟩
  · intro T
    exact huDiagWeak T
  · intro T
    exact hBDiagWeak T

end Wiener.Resolutivity.Obstacle

end
