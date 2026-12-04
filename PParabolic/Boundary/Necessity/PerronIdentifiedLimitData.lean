/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.PerronIrregularity
public import PParabolic.Capacity.CompactReduction
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter Wiener Wiener.Comparison Wiener.PotentialTheory
open scoped Topology

private theorem superparabolic_open_restrict {n : ℕ} {p : PParabolic.Exponent}
    {Q V : Set (PParabolic.Space n × ℝ)} {U : PParabolic.Space n × ℝ → EReal}
    (hU : PParabolic.IsSuperparabolic p Q U) (hV : IsOpen V) (hVQ : V ⊆ Q) :
    PParabolic.IsSuperparabolic p V U := by
  refine ⟨hU.1.mono hVQ, fun z hz => hU.2.1 z (hVQ hz), ?_, ?_⟩
  · intro z hz
    apply mem_closure_iff.mpr
    intro N hN hzN
    obtain ⟨y, hy⟩ := mem_closure_iff.mp (hU.2.2.1 (hVQ hz))
      (N ∩ V) (hN.inter hV) ⟨hzN, hz⟩
    exact ⟨y, ⟨hy.1.1, ⟨hy.1.2, hy.2.2⟩⟩⟩
  · intro a b s t hab hst hcl h hcont hpara hbd z hz
    exact hU.2.2.2 a b s t hab hst (hcl.trans hVQ) h hcont hpara hbd z hz

/-- The limit-data application used by the source Perron step. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.perron_from_identified_limit_data {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (Θ Q : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hΘbdd : Bornology.IsBounded Θ)
    (hzero : ((0:PParabolic.Space n),(0:ℝ)) ∈ frontier Θ)
    (U : PParabolic.Space n × ℝ → EReal) (hU : PParabolic.IsSuperparabolic p Q U)
    (hsub : PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ ⊆ Q)
    (hUnonneg : ∀ z ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ, (0:EReal) ≤ U z)
    (hUbdd : ∃ M : ℝ, ∀ z ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ, U z ≤ (M:EReal))
    (h : ℝ) (hh : 0 < h) (W : Set (PParabolic.Space n × ℝ)) (hW : IsOpen W)
    (hzeroW : ((0:PParabolic.Space n),(0:ℝ)) ∈ W)
    (hcontact : ∀ ξ ∈ frontier Θ, ξ ∈ W → ξ.2 < 0 → ξ ∈ Q ∧ U ξ = (h:EReal))
    (z : ℕ → PParabolic.Space n × ℝ) (hz : ∀ j, z j ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ)
    (hzlim : Tendsto z atTop (𝓝 ((0:PParabolic.Space n),(0:ℝ))))
    (hsmall : ∀ j, U (z j) < ((h/2:ℝ):EReal)) :
    (Filter.limsup (fun j => U (z j)) atTop ≤ ((h/2:ℝ):EReal)) ∧
    ¬ PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨((0:PParabolic.Space n),(0:ℝ)),hzero⟩ := by
  have hVopen : IsOpen (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) := hΘ.inter (isOpen_Iio.preimage continuous_snd)
  have hVsuper := Wiener.Necessity.superparabolic_open_restrict hU hVopen hsub
  have hboundary : ∀ ξ ∈ frontier Θ, ξ ∈ W → ξ.2 < 0 →
      (h:EReal) ≤ Filter.liminf U (𝓝[PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ] ξ) := by
    intro ξ hξ hξW hξt
    obtain ⟨hξQ,heq⟩ := hcontact ξ hξ hξW hξt
    have hlsc := (hU.1 ξ hξQ).mono hsub
    simpa only [heq] using lowerSemicontinuousWithinAt_iff_le_liminf.mp hlsc
  have hlim : Filter.limsup (fun k => U (z k)) atTop ≤ ((h/2:ℝ):EReal) :=
    Filter.limsup_le_of_le (h := Filter.Eventually.of_forall (fun k => (hsmall k).le))
  refine ⟨hlim, ?_⟩
  apply PParabolic.Perron.Internal.PotentialTheory.perron_irregularity_parent hn p hp Θ hΘ hΘbdd hzero U hVsuper hUnonneg hUbdd h hh W hW hzeroW hboundary z hz hzlim
  exact hlim.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
end Wiener.Necessity
end
