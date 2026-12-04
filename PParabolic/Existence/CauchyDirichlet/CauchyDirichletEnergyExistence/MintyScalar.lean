/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Defs.Filter
import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! Passage from discrete monotonicity to a limiting scalar inequality. -/
@[expose] public section
open Filter
open scoped Topology
noncomputable section
namespace Wiener.Resolutivity.Dirichlet

/-- A finite limit below a sequence is bounded by its extended-real limsup. -/
private theorem dd12_minty_scalar_limsup (a c : ℕ → ℝ) (A C : ℝ)
    (hc : Tendsto c atTop (𝓝 C)) (hle : ∀ j, c j ≤ a j)
    (ha : limsup (fun j => (a j : EReal)) atTop ≤ (A : EReal)) : C ≤ A := by
  have hc' : Tendsto (fun j => (c j : EReal)) atTop (𝓝 (C : EReal)) :=
    EReal.tendsto_coe.mpr hc
  have hmon : limsup (fun j => (c j : EReal)) atTop ≤
      limsup (fun j => (a j : EReal)) atTop :=
    Filter.limsup_le_limsup (Eventually.of_forall fun j => EReal.coe_le_coe_iff.mpr (hle j))
  rw [hc'.limsup_eq] at hmon
  exact EReal.coe_le_coe_iff.mp (hmon.trans ha)

/-- Expansion of the four pairings and passage to the upper limit. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_minty_scalar_variational (a f g k : ℕ → ℝ) (A F G K : ℝ)
    (hf : Tendsto f atTop (𝓝 F)) (hg : Tendsto g atTop (𝓝 G))
    (hk : Tendsto k atTop (𝓝 K))
    (hmono : ∀ j, 0 ≤ a j - f j - g j + k j)
    (ha : limsup (fun j => (a j : EReal)) atTop ≤ (A : EReal)) :
    0 ≤ A - F - G + K := by
  have hc : Tendsto (fun j => f j + g j - k j) atTop (𝓝 (F + G - K)) :=
    (hf.add hg).sub hk
  have hle : ∀ j, f j + g j - k j ≤ a j := by
    intro j
    linarith only [hmono j]
  have h := Wiener.Resolutivity.Dirichlet.dd12_minty_scalar_limsup a (fun j => f j + g j - k j) A (F + G - K)
    hc hle ha
  linarith only [h]
/-- The positive-parameter Minty pairing converges along the full filter. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_minty_perturbation_tendsto
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X → StrongDual ℝ X) (hB : Continuous B)
    (u : X) (b : StrongDual ℝ X) (z : X) :
    Tendsto (fun t : ℝ => (b - B (u - t • z)) z) (𝓝[>] (0 : ℝ))
      (𝓝 ((b - B u) z)) := by
  have hf : Continuous (fun t : ℝ => (b - B (u - t • z)) z) := by fun_prop
  have h : Tendsto (fun t : ℝ => (b - B (u - t • z)) z) (𝓝[>] (0 : ℝ))
      (𝓝 ((b - B (u - (0 : ℝ) • z)) z)) :=
    hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [zero_smul, sub_zero] using h

/-- The Minty perturbation identifies a continuous operator from its
variational inequality. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_minty_variational_identification
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X → StrongDual ℝ X) (hB : Continuous B)
    (u : X) (b : StrongDual ℝ X)
    (hvar : ∀ v : X, 0 ≤ (b - B v) (u - v)) :
    b = B u := by
  have hnonneg (z : X) : 0 ≤ (b - B u) z := by
    let f : ℝ → ℝ := fun t => (b - B (u - t • z)) z
    have hf : Continuous f := by
      dsimp [f]
      fun_prop
    have hlim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
      hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h0 : 0 ≤ f 0 := by
      apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hv := hvar (u - t • z)
      have hsub : u - (u - t • z) = t • z := by module
      rw [hsub, map_smul, smul_eq_mul] at hv
      exact (mul_nonneg_iff_of_pos_left ht).mp hv
    simpa only [f, zero_smul, sub_zero] using h0
  ext z
  have hp := hnonneg z
  have hm := hnonneg (-z)
  have hm' : 0 ≤ -((b - B u) z) := by simpa only [map_neg] using hm
  have hz : (b - B u) z = 0 := by linarith only [hp, hm']
  exact sub_eq_zero.mp hz

end Wiener.Resolutivity.Dirichlet
end
