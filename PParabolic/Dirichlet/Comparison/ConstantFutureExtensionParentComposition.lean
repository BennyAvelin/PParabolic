/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.Comparison.ConstantFutureExtension
import PParabolic.Supersolutions.Majorants
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
namespace Wiener.Comparison
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal


private theorem weak_solution_negate_eus3 {n : ℕ} {p : PParabolic.Exponent}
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

private theorem pparabolic_negate_eus3 {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {f : PParabolic.Space n × ℝ → ℝ}
    (hf : PParabolic.IsPParabolic p U f) :
    PParabolic.IsPParabolic p U (fun z => -f z) :=
  ⟨hf.1.neg, weak_solution_negate_eus3 hf.2⟩


/-- Assuming `hv` is subparabolic on the negative-time part of `Θ` and `hb`
bounds it there, the constant extension is subparabolic and satisfies the
stated comparisons on boxes crossing time zero. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.constant_future_extension_parent_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (hbounded : Bornology.IsBounded Θ)
    (v : PParabolic.Space n × ℝ → EReal) (m M : ℝ)
    (hv : PParabolic.IsSubparabolic p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) v)
    (hb : ∀ z ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ, (m : EReal) ≤ v z ∧ v z ≤ (M : EReal)) :
    PParabolic.IsSubparabolic p Θ (PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m) ∧
    ((∀ (lo hi : PParabolic.Space n) (s t : ℝ), (∀ i, lo i < hi i) → s < 0 → 0 < t →
      closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) ⊆ Θ →
      ∀ H : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn H (closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t)) →
        PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) H →
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s t,
          PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m z ≤ (H z : EReal)) →
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox lo hi s t, z.2 < 0 → v z ≤ (H z : EReal)) ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox lo hi s t, z.2 = 0 →
          PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m z ≤ (H z : EReal)) ∧
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox lo hi s t, 0 < z.2 → m ≤ H z)) ∧
    (∀ (lo hi : PParabolic.Space n) (t : ℝ), (∀ i, lo i < hi i) → 0 < t →
      closure (PParabolic.Analysis.Comparison.comparisonBox lo hi 0 t) ⊆ Θ →
      ∀ H : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn H (closure (PParabolic.Analysis.Comparison.comparisonBox lo hi 0 t)) →
        PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox lo hi 0 t) H →
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi 0 t,
          PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m z ≤ (H z : EReal)) →
        ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox lo hi 0 t, m ≤ H z)) := by
  have hparent := PParabolic.Supersolutions.Internal.Comparison.constant_future_extension_joining_and_boundary p Θ hΘ hbounded
    v m M hv hb
  refine ⟨hparent.2.2.1, ⟨?_, ?_⟩⟩
  · intro lo hi s t hlohi hs ht hbox H hHcont hHpara hbd
    have hcompact : IsCompact (closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t)) := by
      rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure lo hi (lt_trans hs ht)]
      exact (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).prod isCompact_Icc
    have hPast := PParabolic.Dirichlet.Internal.Comparison.constant_future_extension_past_e1_use_source hn p hp Θ hΘ v m M hv hb
      lo hi s t hlohi hs ht hbox hcompact H hHcont hHpara hbd
    let Hneg : PParabolic.Space n × ℝ → ℝ := fun z => -H z
    have hHnegCont : ContinuousOn Hneg (closure (PParabolic.Analysis.Comparison.comparisonBox lo hi s t)) := hHcont.neg
    have hHnegPara : PParabolic.IsPParabolic p
        (PParabolic.Analysis.Comparison.comparisonBox lo hi s t) Hneg := Wiener.Comparison.pparabolic_negate_eus3 hHpara
    have hbdneg : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi s t,
        (Hneg z : EReal) ≤ -PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m z := by
      intro z hz
      have he := EReal.neg_le_neg_iff.mpr (hbd z hz)
      simpa only [Hneg, EReal.coe_neg] using he
    have hCross := PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_compare_crossing_box p Θ hΘ v m M hv hb
      lo hi s t hlohi hs (le_of_lt ht) hbox Hneg hHnegCont hHnegPara hbdneg
    have hExt (z : PParabolic.Space n × ℝ) (hz : z ∈ PParabolic.Analysis.Comparison.comparisonBox lo hi s t) :
        PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m z ≤ (H z : EReal) := by
      have he := EReal.neg_le_neg_iff.mp (by
        simpa only [Hneg, EReal.coe_neg] using hCross z hz)
      exact he
    refine ⟨hPast, ?_, ?_⟩
    · intro z hz hz0
      exact hExt z hz
    · intro z hz hzt
      have hvalue : PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m z = (m : EReal) := by
        simp [PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension, not_lt_of_gt hzt, ne_of_gt hzt]
      have he := hExt z hz
      rw [hvalue] at he
      exact EReal.coe_le_coe_iff.mp he
  · intro lo hi t hlohi ht hbox H hHcont hHpara hbd
    let Hneg : PParabolic.Space n × ℝ → ℝ := fun z => -H z
    have hHnegCont : ContinuousOn Hneg (closure (PParabolic.Analysis.Comparison.comparisonBox lo hi 0 t)) := hHcont.neg
    have hHnegPara : PParabolic.IsPParabolic p
        (PParabolic.Analysis.Comparison.comparisonBox lo hi 0 t) Hneg := Wiener.Comparison.pparabolic_negate_eus3 hHpara
    have hbdneg : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi 0 t,
        (Hneg z : EReal) ≤ -PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m z := by
      intro z hz
      have he := EReal.neg_le_neg_iff.mpr (hbd z hz)
      simpa only [Hneg, EReal.coe_neg] using he
    have hFuture := PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_compare_future_box p Θ hΘ v m M hb
      lo hi 0 t ht (by norm_num) hbox Hneg hHnegCont hHnegPara hbdneg
    intro z hz
    have hzpos : 0 < z.2 := hz.2.1
    have he := EReal.neg_le_neg_iff.mp (by
      simpa only [Hneg, EReal.coe_neg] using hFuture z hz)
    have hExt : PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m z ≤ (H z : EReal) := he
    have hvalue : PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m z = (m : EReal) := by
      simp [PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension, not_lt_of_gt hzpos, ne_of_gt hzpos]
    exact EReal.coe_le_coe_iff.mp (hvalue ▸ hExt)

end Wiener.Comparison
