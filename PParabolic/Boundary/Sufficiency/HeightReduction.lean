/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Series.SeriesDivergence
public import PParabolic.Capacity.API.IntrinsicWienerMeasure
import PParabolic.Capacity.CompactCapacity
import PParabolic.GeneralReference.Continuation.CapacitaryMeasureContinuation
import PParabolic.GeneralReference.Capacity.ParabolicCapacityEqSup
import PParabolic.GeneralReference.Capacity.ParabolicCapacityOfBall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Monotonicity in obstacle height and reduction to reciprocal integer heights.-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace PParabolic.Boundary.Internal.Sufficiency

private theorem parabolicCapacity_mono_height {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d e : GeneralReference.CapacityDatum n)
    (hQ : d.toReferenceCylinder = e.toReferenceCylinder)
    (hK : d.compactSet = e.compactSet) (hh : d.height ≤ e.height) :
    GeneralReference.parabolicCapacity hn p hp d ≤ GeneralReference.parabolicCapacity hn p hp e := by
  obtain ⟨ed, -, hd⟩ := GeneralReference.parabolicCapacity_eq_sup hn p hp d
  obtain ⟨ee, he1, he⟩ := GeneralReference.parabolicCapacity_eq_sup hn p hp e
  rw [hd]
  refine sSup_le ?_
  rintro m ⟨ν, hν, rfl⟩
  cases d
  cases e
  simp only at hQ hK hh
  subst hQ hK
  apply he1
  obtain ⟨hs, u, hu, h1, h2, h3⟩ := hν
  exact ⟨hs, u, fun z hz => ⟨(hu z hz).1, (hu z hz).2.trans hh⟩, h1, h2, h3⟩

private theorem capc_a_mono_height {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (T : IntrinsicData n p)
    (a₁ a₂ : ℝ) (h₁ : 0 < a₁) (h₁₂ : a₁ ≤ a₂) (j : ℕ) (q : ℝ) (hq : 0 < q) :
    Capacity.Internal.Legacy.Sufficiency.capc_a hn p hp T a₁ h₁ j q hq ≤
      Capacity.Internal.Legacy.Sufficiency.capc_a hn p hp T a₂ (h₁.trans_le h₁₂) j q hq := by
  have h₁eq : Capacity.Internal.Legacy.Sufficiency.capc_a hn p hp T a₁ h₁ j q hq =
      (GeneralReference.parabolicCapacity hn p hp
        (GeneralReference.ofBall (Capacity.Sufficiency.intrinsicCapacityData T a₁ h₁ j q hq))).toReal := by
    rw [GeneralReference.parabolicCapacity_ofBall]
    rfl
  have h₂eq : Capacity.Internal.Legacy.Sufficiency.capc_a hn p hp T a₂
      (h₁.trans_le h₁₂) j q hq =
      (GeneralReference.parabolicCapacity hn p hp
        (GeneralReference.ofBall
          (Capacity.Sufficiency.intrinsicCapacityData T a₂ (h₁.trans_le h₁₂) j q hq))).toReal := by
    rw [GeneralReference.parabolicCapacity_ofBall]
    rfl
  rw [h₁eq, h₂eq]
  exact ENNReal.toReal_mono
    (GeneralReference.capacitaryMeasure_continuation hn p hp _).2.2.2.2.ne
    (parabolicCapacity_mono_height hn p hp _ _ rfl rfl h₁₂)

private theorem omega_a_mono_height {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (T : IntrinsicData n p)
    (a₁ a₂ : ℝ) (h₁ : 0 < a₁) (h₁₂ : a₁ ≤ a₂) (j : ℕ) :
    Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a₁ h₁ j ≤
      Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a₂ (h₁.trans_le h₁₂) j := by
  unfold Capacity.Internal.Legacy.Sufficiency.omega_a
  apply csSup_le_csSup
  · refine ⟨a₂, ?_⟩
    rintro x (⟨-, hx, hxa, -⟩ | hx)
    · exact hxa
    · rw [mem_singleton_iff.mp hx]
      linarith
  · exact ⟨0, Or.inr rfl⟩
  · rintro x (⟨hj, hx, hxa, hcap⟩ | hx)
    · refine Or.inl ⟨hj, hx, hxa.trans h₁₂, ?_⟩
      exact lt_of_lt_of_le hcap
        (capc_a_mono_height hn p hp T a₁ a₂ h₁ h₁₂ j x hx)
    · exact Or.inr hx

private theorem divergence_of_pointwise_le {f g : ℕ → ℝ}
    (hle : ∀ j, f j ≤ g j)
    (hdiv : PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries f) :
    PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries g := by
  unfold PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries at hdiv ⊢
  intro hbounded
  apply hdiv
  obtain ⟨B, hB⟩ := hbounded
  refine ⟨B, ?_⟩
  rintro _ ⟨N, rfl⟩
  exact (Finset.sum_le_sum (fun j _ => hle j)).trans (hB ⟨N, rfl⟩)

/-- Each intrinsic Wiener term is
nondecreasing in the obstacle height, and positive-index partial-sum divergence at
every positive height is equivalent to divergence at each reciprocal positive
integer height (forthcoming revision of arXiv:2610.26466, `rem:countable-height`). -/
theorem intrinsic_height_reduction {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (T : IntrinsicData n p) :
    (∀ (a₁ a₂ : ℝ) (ha₁ : 0 < a₁) (ha₁₂ : a₁ ≤ a₂), ∀ j : ℕ, 1 ≤ j →
      intrinsicWienerTerm hn p hp T a₁ ha₁ j ≤
        intrinsicWienerTerm hn p hp T a₂ (ha₁.trans_le ha₁₂) j) ∧
    ((∀ (a : ℝ) (ha : 0 < a),
        Analysis.Internal.Selection.DivergesNonnegativeSeries
          (intrinsicWienerTerm hn p hp T a ha)) ↔
      ∀ (k : ℕ) (hk : 1 ≤ k),
        Analysis.Internal.Selection.DivergesNonnegativeSeries
          (intrinsicWienerTerm hn p hp T (1 / (k : ℝ)) (by positivity))) := by
  constructor
  · intro a₁ a₂ ha₁ ha₁₂ j hj
    change Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a₁ ha₁ j ≤
      Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a₂ (ha₁.trans_le ha₁₂) j
    exact omega_a_mono_height hn p hp T a₁ a₂ ha₁ ha₁₂ j
  · constructor
    · intro hdiv k hk
      exact hdiv (1 / (k : ℝ)) (by positivity)
    · intro hcount a ha
      obtain ⟨k, hk⟩ := exists_nat_gt (1/a)
      have hk0 : 0 < k := by
        have hpos : (0 : ℝ) < 1/a := by positivity
        exact_mod_cast (lt_trans hpos hk)
      have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
      have hka : 1/(k:ℝ) ≤ a := by
        apply (div_le_iff₀ hkR).2
        have h' : 1 < (k:ℝ)*a := (div_lt_iff₀ ha).1 hk
        nlinarith
      have hsmall : Analysis.Internal.Selection.DivergesNonnegativeSeries
          (intrinsicWienerTerm hn p hp T (1/(k:ℝ)) (by positivity)) := hcount k hk0
      have hle : ∀ j : ℕ,
          intrinsicWienerTerm hn p hp T (1/(k:ℝ)) (by positivity) j ≤
            intrinsicWienerTerm hn p hp T a ha j := by
        intro j
        change Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T
            (1/(k:ℝ)) (by positivity) j ≤
          Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j
        exact omega_a_mono_height hn p hp T (1/(k:ℝ)) a (by positivity) hka j
      exact divergence_of_pointwise_le hle hsmall

end PParabolic.Boundary.Internal.Sufficiency
end
