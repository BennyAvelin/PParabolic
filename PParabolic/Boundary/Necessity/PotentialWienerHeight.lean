/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.PotentialWienerDefinitions
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open scoped BigOperators
open Set Wiener Wiener.Sufficiency Wiener.Capacity Wiener.Comparison
namespace Wiener.Necessity

private theorem divergence_iff_not_summable (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries f ↔ ¬ Summable f := by
  classical
  unfold PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
  constructor
  · intro hdiv hsum
    apply hdiv
    refine ⟨∑' j, f j, ?_⟩
    rintro _ ⟨N,rfl⟩
    exact hsum.sum_le_tsum _ (fun i _ => hf i)
  · intro hsum hbounded
    obtain ⟨C,hC⟩ := hbounded
    apply hsum
    apply summable_of_sum_range_le hf (c := f 0 + C)
    intro N
    have hsub : Finset.range N ⊆ insert 0 (Finset.Icc 1 N) := by
      intro j hj
      simp only [Finset.mem_range] at hj
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hf j)
    have hn : 0 ∉ Finset.Icc 1 N := by simp
    rw [Finset.sum_insert hn] at hle
    exact hle.trans (add_le_add (le_refl (f 0)) (hC ⟨N,rfl⟩))

private theorem series_divergence_eventual_le (x y : ℕ → ℝ)
    (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j)
    (h : ∀ᶠ j in Filter.atTop, x j ≤ y j) :
    PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries x →
      PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries y := by
  intro hdiv hydiv
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.1 h
  have hxtail := (PParabolic.Analysis.Internal.Selection.divergesNonnegativeSeries_tail_iff x
    (fun j _ => hx j) k).1 hdiv
  apply hxtail
  obtain ⟨B, hB⟩ := hydiv
  refine ⟨B, ?_⟩
  rintro _ ⟨N, rfl⟩
  have hle : (∑ j ∈ Finset.Icc (k+1) N, x j) ≤ ∑ j ∈ Finset.Icc 1 N, y j := by
    calc
      _ ≤ ∑ j ∈ Finset.Icc (k+1) N, y j := by
        apply Finset.sum_le_sum
        intro j hj
        exact hk j (by have := (Finset.mem_Icc.mp hj).1; omega)
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          simp only [Finset.mem_Icc] at hj ⊢
          omega
        · intro j _ _
          exact hy j
  exact hle.trans (hB ⟨N, rfl⟩)

private theorem series_divergence_positive_scale (x : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j)
    (c : ℝ) (hc : 0 < c) :
    PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (fun j => c * x j) ↔
      PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries x := by
  rw [divergence_iff_not_summable _ (fun j => mul_nonneg hc.le (hx j)),
    divergence_iff_not_summable _ hx]
  constructor
  · intro h hs
    exact h (hs.mul_left c)
  · intro h hs
    apply h
    have h' := hs.mul_left c⁻¹
    simpa only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using h'

theorem _root_.PParabolic.Boundary.Internal.Necessity.potential_height_monotone {n : ℕ} (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) (j : ℕ) :
    PParabolic.capacitaryPotential p (PParabolic.Boundary.Internal.Necessity.potentialTestData p Θ hΘ a ha j) ⟨0, PParabolic.Boundary.Internal.Necessity.potential_origin_mem p Θ hΘ a ha j⟩ ≤
      PParabolic.capacitaryPotential p (PParabolic.Boundary.Internal.Necessity.potentialTestData p Θ hΘ b hb j) ⟨0, PParabolic.Boundary.Internal.Necessity.potential_origin_mem p Θ hΘ b hb j⟩ := by
  let da := PParabolic.Boundary.Internal.Necessity.potentialTestData p Θ hΘ a ha j
  let db := PParabolic.Boundary.Internal.Necessity.potentialTestData p Θ hΘ b hb j
  have hψ : ∀ z, PParabolic.Capacity.obstacle da z ≤ PParabolic.Capacity.obstacle db z := by
    intro z
    by_cases hz : z ∈ PParabolic.potentialTestSet p Θ j
    · simpa [PParabolic.Capacity.obstacle, da, db, PParabolic.Boundary.Internal.Necessity.potentialTestData, hz] using hab
    · simp [PParabolic.Capacity.obstacle, da, db, PParabolic.Boundary.Internal.Necessity.potentialTestData, hz]
  have hraw (z : PParabolic.Space n × ℝ) :
      PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation da) (PParabolic.Capacity.obstacle da) z ≤
        PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation da) (PParabolic.Capacity.obstacle db) z := by
    unfold PParabolic.Supersolutions.Comparison.pointwiseReduction
    apply le_iInf
    intro v
    have hv : v.val ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.Capacity.continuation da) (PParabolic.Capacity.obstacle da) := by
      refine ⟨v.property.1, ?_⟩
      intro y hy
      exact ⟨(v.property.2 y hy).1,
        (EReal.coe_le_coe_iff.mpr (hψ y)).trans (v.property.2 y hy).2⟩
    exact iInf_le (fun w : PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.Capacity.continuation da) (PParabolic.Capacity.obstacle da) => w.val z) ⟨v.val,hv⟩
  have hh (z : PParabolic.Space n × ℝ) :
      PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.Capacity.continuation da) (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation da) (PParabolic.Capacity.obstacle da)) z ≤
      PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.Capacity.continuation da) (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Capacity.continuation da) (PParabolic.Capacity.obstacle db)) z := by
    unfold PParabolic.Analysis.Comparison.lowerRegularization PParabolic.Analysis.Internal.Comparison.ballInfimum
    exact iSup_mono fun r => iInf_mono fun y => hraw y.val
  exact hh 0

theorem _root_.PParabolic.Boundary.Internal.Necessity.potential_term_nonneg {n : ℕ} (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (a : ℝ) (ha : 0 < a) (j : ℕ) :
    0 ≤ PParabolic.potentialWienerTerm p Θ hΘ a ha j := by
  unfold PParabolic.potentialWienerTerm
  exact div_nonneg (EReal.toReal_nonneg (PParabolic.Boundary.Internal.Necessity.potential_value_bounds p Θ hΘ a ha j).1) ha.le

theorem _root_.PParabolic.Boundary.Internal.Necessity.potential_height_scaled_term_monotone {n : ℕ} (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≤ b) (j : ℕ) :
    a * PParabolic.potentialWienerTerm p Θ hΘ a ha j ≤ b * PParabolic.potentialWienerTerm p Θ hΘ b hb j := by
  have horder := PParabolic.Boundary.Internal.Necessity.potential_height_monotone p Θ hΘ a b ha hb hab j
  have hA := PParabolic.Boundary.Internal.Necessity.potential_value_bounds p Θ hΘ a ha j
  have hB := PParabolic.Boundary.Internal.Necessity.potential_value_bounds p Θ hΘ b hb j
  have hbot : PParabolic.capacitaryPotential p (PParabolic.Boundary.Internal.Necessity.potentialTestData p Θ hΘ a ha j) ⟨0, PParabolic.Boundary.Internal.Necessity.potential_origin_mem p Θ hΘ a ha j⟩ ≠ ⊥ := by
    intro he; rw [he] at hA; simp at hA
  have htop : PParabolic.capacitaryPotential p (PParabolic.Boundary.Internal.Necessity.potentialTestData p Θ hΘ b hb j) ⟨0, PParabolic.Boundary.Internal.Necessity.potential_origin_mem p Θ hΘ b hb j⟩ ≠ ⊤ := by
    intro he; rw [he] at hB; simp at hB
  have h := EReal.toReal_le_toReal horder hbot htop
  simpa only [PParabolic.potentialWienerTerm, mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ hb.ne'] using h

theorem _root_.PParabolic.Boundary.Internal.Necessity.potential_height_countable {n : ℕ} (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ) :
    (∀ a b (ha : 0 < a) (hb : 0 < b), a ≤ b → ∀ j,
      PParabolic.capacitaryPotential p (PParabolic.Boundary.Internal.Necessity.potentialTestData p Θ hΘ a ha j) ⟨0, PParabolic.Boundary.Internal.Necessity.potential_origin_mem p Θ hΘ a ha j⟩ ≤
        PParabolic.capacitaryPotential p (PParabolic.Boundary.Internal.Necessity.potentialTestData p Θ hΘ b hb j) ⟨0, PParabolic.Boundary.Internal.Necessity.potential_origin_mem p Θ hΘ b hb j⟩) ∧
    ((∀ a (ha : 0 < a), PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.potentialWienerTerm p Θ hΘ a ha)) ↔
      ∀ k : ℕ, ∀ hk : 0 < k, PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries
        (PParabolic.potentialWienerTerm p Θ hΘ (1/(k:ℝ)) (by positivity))) := by
  refine ⟨fun a b ha hb hab j => PParabolic.Boundary.Internal.Necessity.potential_height_monotone p Θ hΘ a b ha hb hab j, ?_⟩
  constructor
  · intro h k hk
    exact h _ (by positivity)
  · intro h a ha
    obtain ⟨k, hk⟩ := exists_nat_gt (1/a)
    have hk0 : 0 < k := by
      have hpos : (0 : ℝ) < 1/a := by positivity
      exact_mod_cast (lt_trans hpos hk)
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
    have hka : 1/(k:ℝ) ≤ a := by
      apply (div_le_iff₀ hkR).2
      have h' : 1 < (k:ℝ)*a := (div_lt_iff₀ ha).1 hk
      nlinarith
    let b : ℝ := 1/(k:ℝ)
    have hb : 0 < b := by dsimp [b]; positivity
    have hsmall : PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.potentialWienerTerm p Θ hΘ b hb) := by
      exact h k hk0
    have hscaled := (Wiener.Necessity.series_divergence_positive_scale (PParabolic.potentialWienerTerm p Θ hΘ b hb)
      (PParabolic.Boundary.Internal.Necessity.potential_term_nonneg p Θ hΘ b hb) b hb).2 hsmall
    have hbig := Wiener.Necessity.series_divergence_eventual_le
      (fun j => b * PParabolic.potentialWienerTerm p Θ hΘ b hb j)
      (fun j => a * PParabolic.potentialWienerTerm p Θ hΘ a ha j)
      (fun j => mul_nonneg hb.le (PParabolic.Boundary.Internal.Necessity.potential_term_nonneg p Θ hΘ b hb j))
      (fun j => mul_nonneg ha.le (PParabolic.Boundary.Internal.Necessity.potential_term_nonneg p Θ hΘ a ha j))
      (Filter.Eventually.of_forall (PParabolic.Boundary.Internal.Necessity.potential_height_scaled_term_monotone p Θ hΘ b a hb ha hka)) hscaled
    exact (Wiener.Necessity.series_divergence_positive_scale (PParabolic.potentialWienerTerm p Θ hΘ a ha)
      (PParabolic.Boundary.Internal.Necessity.potential_term_nonneg p Θ hΘ a ha) a ha).1 hbig

end Wiener.Necessity
end
