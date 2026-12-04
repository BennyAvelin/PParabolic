/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Perron
public import PParabolic.Supersolutions.Properties
import PParabolic.Perron.Perron.LowerPerronInterior
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory

public section
noncomputable section
namespace Wiener.PotentialTheory
open Set Filter MeasureTheory Wiener Wiener.Comparison
open scoped Topology ENNReal

theorem _root_.PParabolic.Perron.Internal.PotentialTheory.perron_literal_duality {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (g : ContinuousMap (frontier Θ) ℝ) :
    ∀ y, PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p Θ g y = -PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p Θ (-g) y := by
  classical
  have hLU (v : PParabolic.Space n × ℝ → EReal) (hv : v ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p Θ g) :
      (fun z => -v z) ∈ PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p Θ (-g) := by
    rcases hv with ⟨hv,⟨c,hc⟩,hb⟩
    refine ⟨hv,⟨-c,?_⟩,?_⟩
    · intro z hz
      simpa only [EReal.coe_neg] using EReal.neg_le_neg_iff.mpr (hc z hz)
    · intro ζ
      change (-g ζ : ℝ) ≤ Filter.liminf (fun z => -v z) (𝓝[Θ] (ζ : PParabolic.Space n × ℝ))
      rw [show (fun z => -v z) = -v from rfl, EReal.liminf_neg, EReal.coe_neg]
      exact EReal.neg_le_neg_iff.mpr (hb ζ)
  have hUL (v : PParabolic.Space n × ℝ → EReal) (hv : v ∈ PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p Θ (-g)) :
      (fun z => -v z) ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p Θ g := by
    rcases hv with ⟨hv,⟨c,hc⟩,hb⟩
    refine ⟨?_,⟨-c,?_⟩,?_⟩
    · change PParabolic.IsSuperparabolic p Θ (fun z => - -v z)
      simpa only [neg_neg] using hv
    · intro z hz
      simpa only [EReal.coe_neg] using EReal.neg_le_neg_iff.mpr (hc z hz)
    · intro ζ
      change Filter.limsup (fun z => -v z) (𝓝[Θ] (ζ : PParabolic.Space n × ℝ)) ≤ (g ζ : EReal)
      rw [show (fun z => -v z) = -v from rfl, EReal.limsup_neg]
      have hh := EReal.neg_le_neg_iff.mpr (hb ζ)
      simpa only [ContinuousMap.neg_apply, EReal.coe_neg, neg_neg] using hh
  intro y
  change (⨆ v : PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p Θ g, v.1 y) =
    -(⨅ v : PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p Θ (-g), v.1 y)
  apply le_antisymm
  · apply iSup_le
    intro v
    have hv : (⨅ w : PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p Θ (-g), w.1 y) ≤ -v.1 y :=
      iInf_le (fun w : PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p Θ (-g) => w.1 y) ⟨fun z => -v.1 z,hLU v.1 v.2⟩
    have hh := EReal.neg_le_neg_iff.mpr hv
    simpa only [neg_neg] using hh
  · have hh : -(⨆ v : PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p Θ g, v.1 y) ≤
        (⨅ w : PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p Θ (-g), w.1 y) := by
      apply le_iInf
      intro w
      have hw : -w.1 y ≤ (⨆ v : PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p Θ g, v.1 y) :=
        le_iSup (fun v : PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p Θ g => v.1 y) ⟨fun z => -w.1 z,hUL w.1 w.2⟩
      have ht := EReal.neg_le_neg_iff.mpr hw
      simpa only [neg_neg] using ht
    have ht := EReal.neg_le_neg_iff.mpr hh
    simpa only [neg_neg] using ht


private theorem weak_solution_neg_pci {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {f : PParabolic.Space n × ℝ → ℝ}
    (hf : PParabolic.IsWeakSolution p U f) :
    PParabolic.IsWeakSolution p U (fun z => -f z) := by
  rcases hf.2 with ⟨G, hG, heq⟩
  refine ⟨PParabolic.Equation.Internal.Comparison.localBochnerSobolev_neg hf.1, -G, PParabolic.Equation.Internal.Comparison.coherentSpatialGradient_neg hG, ?_⟩
  intro φ
  have he : (fun y => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => -f z)
      (fun z => -G z) φ.val y) =
      (fun y => -PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f G φ.val y) := by
    funext y
    exact PParabolic.Equation.Internal.Comparison.weakIntegrand_neg_value_gradient p f G φ.val y
  change (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => -f z)
      (fun z => -G z) φ.val y) = 0
  rw [he, integral_neg, heq φ, neg_zero]

/-- The sign bijection, envelope identity, and interior parabolicity. -/
theorem _root_.PParabolic.Perron.Internal.PotentialTheory.perron_interior_negation_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hUne : U.Nonempty) (hU : IsOpen U)
    (hUbdd : Bornology.IsBounded U) (f : ContinuousMap (frontier U) ℝ) :
    (∀ v : PParabolic.Space n × ℝ → EReal, v ∈ PParabolic.Perron.Internal.PotentialTheory.lowerPerronClass hn p U f ↔
      (fun z => -v z) ∈ PParabolic.Perron.Internal.PotentialTheory.upperPerronClass hn p U (-f)) ∧
    (∀ z, PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U f z = -PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p U (-f) z) ∧
    (∃ H : PParabolic.Space n × ℝ → ℝ, PParabolic.IsPParabolic p U H ∧
      ∀ z ∈ U, (H z : EReal) = PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hn p U f z) ∧
    (∃ H : PParabolic.Space n × ℝ → ℝ, PParabolic.IsPParabolic p U H ∧
      ∀ z ∈ U, (H z : EReal) = PParabolic.Perron.Internal.PotentialTheory.lowerPerronEnvelope hn p U f z) := by
  have upper {m : ℕ} (hm : 2 ≤ m) (q : PParabolic.Exponent)
      (hq : (2 * (m : ℝ) / ((m : ℝ) + 1) < q.val ∧ q.val < 2) ∨ 2 < q.val)
      (V : Set (PParabolic.Space m × ℝ)) (hVne : V.Nonempty) (hV : IsOpen V)
      (hVbdd : Bornology.IsBounded V) (g : ContinuousMap (frontier V) ℝ) :
      ∃ H : PParabolic.Space m × ℝ → ℝ, PParabolic.IsPParabolic q V H ∧
        ∀ z ∈ V, (H z : EReal) = PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hm q V g z := by
    obtain ⟨_, hpara, hident⟩ := PParabolic.Perron.Internal.PotentialTheory.d9b_upper_d9a (by omega) q V hVne hV hVbdd g
    exact ⟨fun z => (PParabolic.Perron.Internal.PotentialTheory.upperPerronEnvelope hm q V g z).toReal, hpara, hident⟩
  refine ⟨?_, PParabolic.Perron.Internal.PotentialTheory.perron_literal_duality hn p U f, upper hn p hp U hUne hU hUbdd f, ?_⟩
  · intro v
    constructor
    · rintro ⟨hv, ⟨c,hc⟩,hb⟩
      refine ⟨hv, ⟨-c, ?_⟩, ?_⟩
      · intro z hz
        simpa only [EReal.coe_neg] using EReal.neg_le_neg_iff.mpr (hc z hz)
      · intro ζ
        change (-f ζ : ℝ) ≤ Filter.liminf (fun z => -v z) (𝓝[U] (ζ : PParabolic.Space n × ℝ))
        rw [show (fun z => -v z) = -v from rfl, EReal.liminf_neg, EReal.coe_neg]
        exact EReal.neg_le_neg_iff.mpr (hb ζ)
    · rintro ⟨hv, ⟨c,hc⟩,hb⟩
      refine ⟨?_, ⟨-c, ?_⟩, ?_⟩
      · change PParabolic.IsSuperparabolic p U (fun z => -v z)
        exact hv
      · intro z hz
        have hh := EReal.neg_le_neg_iff.mpr (hc z hz)
        simpa only [EReal.coe_neg, neg_neg] using hh
      · intro ζ
        have hh := hb ζ
        change (-f ζ : ℝ) ≤ Filter.liminf (fun z => -v z) (𝓝[U] (ζ : PParabolic.Space n × ℝ)) at hh
        rw [show (fun z => -v z) = -v from rfl, EReal.liminf_neg, EReal.coe_neg] at hh
        exact EReal.neg_le_neg_iff.mp hh
  · obtain ⟨H,hH,hident⟩ := upper hn p hp U hUne hU hUbdd (-f)
    refine ⟨fun z => -H z, ⟨hH.1.neg, Wiener.PotentialTheory.weak_solution_neg_pci hH.2⟩, ?_⟩
    intro z hz
    rw [PParabolic.Perron.Internal.PotentialTheory.perron_literal_duality hn p U f z, ← hident z hz, EReal.coe_neg]

end Wiener.PotentialTheory
