/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.FunctionSpaces.TimeDependent.SourceTruncatedChainRule
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.Evolution

theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.positivePart_chain_rule_source
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (_hl : PParabolic.Analysis.HasLipschitzBoundary D)
    {b T : ℝ} (hbt : b < T) (J : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb)
    (z : PParabolic.FunctionSpaces.Evolution.HPath D b T) (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior z τ) (J.toValue v) * deriv φ τ.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = -(∫ τ : PParabolic.FunctionSpaces.Evolution.Time b T, d τ v * φ τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hshared : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      J.toValue (w τ) = Lp.posPart (PParabolic.FunctionSpaces.Evolution.HPath.interior z τ)) :
    Integrable (fun τ => d τ (w τ)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    ∃ Φ : ℝ → ℝ,
      AbsolutelyContinuousOnInterval Φ b T ∧
      (∀ τ : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, Φ τ.val = PParabolic.Analysis.Internal.Analysis.positivePartEnergy (z τ) 0) ∧
      (∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, HasDerivAt Φ (d τ (w τ)) τ.val) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        PParabolic.Analysis.Internal.Analysis.positivePartEnergy (z t) 0-PParabolic.Analysis.Internal.Analysis.positivePartEnergy (z s) 0 =
          ∫ τ, d τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have hshared' : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      J.toValue (w τ) = Lp.posPart (PParabolic.FunctionSpaces.Evolution.HPath.interior z τ - (0 : PParabolic.FunctionSpaces.ValueLp D)) := by
    filter_upwards [hshared] with τ hτ
    simpa using hτ
  obtain ⟨Φ, _, hpair, hAC, _, hderiv, hincrements, hpoint⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.source_truncated_chain_rule (n := n) (hn := hn) (p := p) (D := D)
      (ho := ho) (hb := hb) (b := b) (T := T) hbt J z (0 : PParabolic.FunctionSpaces.ValueLp D) (d := d) (w := w)
      hd hw hweak hshared'
  have henergy_increment : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy (z t) 0-PParabolic.Analysis.Internal.Analysis.positivePartEnergy (z s) 0 =
        ∫ τ, d τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
    intro s t hst
    rw [← hpoint t, ← hpoint s]
    exact hincrements s t hst
  exact ⟨memLp_one_iff_integrable.mp hpair, Φ, hAC, hpoint,
    hderiv, henergy_increment⟩

end Wiener.Evolution
end
