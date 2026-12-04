/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Homogeneous truncation estimates from the general-parameter inequality. -/
module

public import PParabolic.FunctionSpaces.ParabolicSobolev.Data.TruncationGraphRepresentative

@[expose] public section

open MeasureTheory Set

namespace Wiener

/-- Global homogeneous truncation for every piecewise-affine function, together with the
source pair and both strict-mask formulas. -/
private theorem homogeneous_truncation {n : ℕ} (p : PParabolic.Exponent)
    (z : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p) (β : ℝ → ℝ)
    (hβcontinuous : Continuous β) (hβzero : β 0 = 0)
    (hβpiece : ∃ S : Finset ℝ, ∀ a b : ℝ, a < b →
      (∀ c ∈ S, c ∉ Ioo a b) →
      ∃ m k : ℝ, ∀ t ∈ Icc a b, β t = m * t + k)
    (κ : ℝ → ℝ) :
    ∃ S : Finset ℝ,
      (∃ w : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p,
        (w.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume]
          (fun x => β (z.val.fst x)) ∧
        (w.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume]
          (fun x => (if z.val.fst x ∈ S then κ (z.val.fst x)
            else deriv β (z.val.fst x)) • z.val.snd x)) ∧
      (∀ c : ℝ, ∀ᵐ x ∂volume,
        z.val.fst x = c → z.val.snd x = 0) ∧
      (∀ c : ℝ, 0 ≤ c →
        PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ (fun x => max (z.val.fst x - c) 0)
          (fun x => (PParabolic.FunctionSpaces.SobolevTruncation.levelGradient c
            (z.val.fst : PParabolic.Space n → ℝ) (fun y => z.val.snd y) x).toVec)) ∧
      (∀ ε : ℝ, 0 < ε →
        PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ
          (fun x => max (-1) (min 1 (z.val.fst x / ε)))
          (fun x => (ε⁻¹ •
            ({y | |z.val.fst y| < ε}.indicator z.val.snd) x).toVec)) := by
  obtain ⟨S, _, _, _, _, _, _, hgraph, _, _, hlevels, hpositive, hclipped⟩ :=
    PParabolic.FunctionSpaces.Internal.homtrunc_A4 p z β hβcontinuous hβzero hβpiece κ
  exact ⟨S, hgraph, hlevels,
    (fun c hc => (hpositive c hc).2.2),
    (fun ε hε => (hclipped ε hε).2.2)⟩

end Wiener
