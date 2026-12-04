/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Resolutivity.Data.Periodic.WeakEnergy
import PParabolic.Analysis.MinimizingSequence
import PParabolic.Analysis.BochnerFoundations.WeakCompactness

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace PParabolic.Equation.Internal.Resolutivity.Periodic

open PParabolic.FunctionSpaces.Internal.Periodic

def Minimizes {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] {p : Exponent} (lam : ℝ)
    (g : ValueL2 n ℓ) (u : Graph n ℓ p) : Prop :=
  ∀ v : Graph n ℓ p, energy lam g u ≤ energy lam g v

theorem exists_torus_minimizer {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] (p : Exponent)
    {lam : ℝ} (hlam : 0 < lam) (g : ValueL2 n ℓ) :
    ∃ u : Graph n ℓ p, Minimizes lam g u := by
  let F : Graph n ℓ p → ℝ := energy lam g
  have hcoef : 0 ≤ lam / p.val := div_nonneg hlam.le (le_of_lt p.pos)
  have hFnonneg : ∀ u : Graph n ℓ p, 0 ≤ F u := by
    intro u
    change 0 ≤ energy lam g u
    rw [energy_eq_norms]
    exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg ‖value2 u - g‖))
      (mul_nonneg hcoef (Real.rpow_nonneg (norm_nonneg _) _))
  have hFbelow : BddBelow (Set.range F) := by
    refine ⟨0, ?_⟩
    rintro y ⟨u, rfl⟩
    exact hFnonneg u
  have hFzero : 0 ≤ F 0 := hFnonneg 0
  have hInfLeZero : sInf (Set.range F) ≤ F 0 :=
    csInf_le hFbelow (Set.mem_range_self 0)
  obtain ⟨seq, hseq, hFseq⟩ :=
    PParabolic.Analysis.Internal.exists_minimizing_sequence F hFbelow
  have herror : ∀ k : ℕ,
      PParabolic.Analysis.Internal.minimizingError k ≤ 1 :=
    PParabolic.Analysis.Internal.minimizingError_le_one
  let M : ℝ := F 0 + 1
  have hseqSublevel : ∀ k, energy lam g (seq k) ≤ M := by
    intro k
    have hupper := (hseq k).2
    dsimp [F, M] at *
    exact hupper.trans (by linarith [hInfLeZero, herror k])
  obtain ⟨R, hRnonneg, hR⟩ := graph_energy_sublevel_bound hlam g M
  have hseqBound : ∃ C : ℝ, ∀ k, ‖seq k‖ ≤ C :=
    ⟨R, fun k => hR (seq k) (hseqSublevel k)⟩
  have hGraphReflexive := torus_graph_reflexive (n := n) (ℓ := ℓ) p
  letI : CompleteSpace (Graph n ℓ p) := hGraphReflexive.1
  obtain ⟨u, σ, hσ, hweak, _⟩ :=
    PParabolic.Analysis.Internal.BochnerFoundations.exists_reflexive_weak_subsequence
      hGraphReflexive.2 seq hseqBound
  have hweakSubsequence : ∀ L : StrongDual ℝ (Graph n ℓ p),
      Tendsto (fun k => L (seq (σ k))) atTop (𝓝 (L u)) := hweak
  have hSubBound : ∃ C : ℝ, ∀ k, ‖seq (σ k)‖ ≤ C :=
    ⟨R, fun k => hR (seq (σ k)) (hseqSublevel (σ k))⟩
  have henergyLower := energy_le_liminf_of_graph_weak hlam g (fun k => seq (σ k)) u
    hSubBound hweakSubsequence
  let m : ℝ := sInf (Set.range F)
  have hvalueTendsto : Tendsto (fun k => energy lam g (seq k)) atTop (𝓝 m) := by
    simpa [m, F] using hFseq
  have hsubTendsto : Tendsto (fun k => energy lam g (seq (σ k))) atTop (𝓝 m) :=
    hvalueTendsto.comp hσ.tendsto_atTop
  have hliminf : liminf (fun k => energy lam g (seq (σ k))) atTop = m :=
    hsubTendsto.liminf_eq
  have huLeInf : energy lam g u ≤ m := by
    simpa only [hliminf] using henergyLower
  refine ⟨u, ?_⟩
  intro v
  have hInfLeV : m ≤ energy lam g v := by
    exact csInf_le hFbelow ⟨v, rfl⟩
  exact huLeInf.trans hInfLeV

end PParabolic.Equation.Internal.Resolutivity.Periodic

end
