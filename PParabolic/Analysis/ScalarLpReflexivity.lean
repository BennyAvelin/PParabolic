/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
Portions adapted from CoarseGraining (https://github.com/scottnarmstrong/CoarseGraining)
by Scott Armstrong, Tuomo Kuusi et al., Apache-2.0; see licenses/CoarseGraining-APACHE-2.0.txt.
-/

module

public import PParabolic.Analysis.LpDuality.Representation
public import Mathlib.Analysis.Normed.Module.DoubleDual
namespace Wiener
end Wiener
namespace Wiener.LpDuality
end Wiener.LpDuality


/-! Canonical scalar Lp bidual surjectivity on the original finite measure. -/

public section

open MeasureTheory
open scoped ENNReal

namespace Wiener.LpDuality

/-- Every element of the real scalar Lp bidual is canonical evaluation at an
actual Lp element, for every finite measure and every local exponent above one. -/
theorem _root_.PParabolic.Analysis.Internal.LpDuality.surjective_inclusionInDoubleDual {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (p : PParabolic.Exponent) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ p.q μ)) := by
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let Q : Lp ℝ p.dual.q μ →L[ℝ] StrongDual ℝ (Lp ℝ p.q μ) :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p.dual.q p.q
  intro B
  have hrepr := PParabolic.Analysis.Internal.LpDuality.exists_integral_representation p.dual (B.comp Q)
  change ∃ v : Lp ℝ p.dual.dual.q μ,
    (∀ h : Lp ℝ p.dual.q μ, (B.comp Q) h = ∫ x, v x * h x ∂μ) ∧
      ‖v‖ ≤ ‖B.comp Q‖ at hrepr
  rw [show p.dual.dual.q = p.q from congrArg PParabolic.Exponent.q p.dual_dual] at hrepr
  obtain ⟨v, hv, _⟩ := hrepr
  refine ⟨v, ?_⟩
  apply ContinuousLinearMap.ext
  intro L
  obtain ⟨(g : Lp ℝ p.dual.q μ), hg, _⟩ := PParabolic.Analysis.Internal.LpDuality.exists_integral_representation p L
  have hL : L = Q g := by
    apply ContinuousLinearMap.ext
    intro h
    exact (hg h).trans
      (ContinuousLinearMap.lpPairing_eq_integral
        (ContinuousLinearMap.mul ℝ ℝ) g h).symm
  rw [NormedSpace.dual_def, hg v, hL]
  have hB := hv g
  change B (Q g) = ∫ x, v x * g x ∂μ at hB
  rw [hB]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => mul_comm _ _

/-- Canonical evaluation has a unique preimage, with exactly the bidual norm.
The norm and uniqueness use Mathlib's canonical double-dual isometry. -/
private theorem exists_unique_inclusionInDoubleDual_eq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (p : PParabolic.Exponent)
    (B : StrongDual ℝ (StrongDual ℝ (Lp ℝ p.q μ))) :
    ∃! v : Lp ℝ p.q μ,
      NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ p.q μ) v = B ∧ ‖v‖ = ‖B‖ := by
  obtain ⟨v, hv⟩ := PParabolic.Analysis.Internal.LpDuality.surjective_inclusionInDoubleDual μ p B
  refine ⟨v, ⟨hv, ?_⟩, ?_⟩
  · calc
      ‖v‖ = ‖NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ p.q μ) v‖ :=
        ((NormedSpace.inclusionInDoubleDualLi ℝ (E := Lp ℝ p.q μ)).norm_map v).symm
      _ = ‖B‖ := congrArg norm hv
  · intro w hw
    exact (NormedSpace.inclusionInDoubleDualLi ℝ (E := Lp ℝ p.q μ)).injective
      (hw.1.trans hv.symm)

end Wiener.LpDuality
