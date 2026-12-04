/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Compactness.Diagonal
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement
namespace Wiener.Replacement.Compactness
end Wiener.Replacement.Compactness


/-! Extraction of common limits from finite arrays and an original rough Lp shift.
The hypotheses specify the compactness bounds; compactness, the limit, its
distributional derivative, energy path, and initial trace are constructed. -/

public section
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.Replacement.Compactness
open Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

/-- Actual extraction and energy-path construction, ready to consume the
finite-chain hypotheses. Both closed endpoints are retained.
The returned CommonLimits contains every strong and weak convergence on ONE
strict subsequence, including the unaveraged B(a,grad w) flux. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.Compactness.exists_common_limits_with_energy_path
    (hp2 : 2 < p.val) (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (w : (j : ℕ) → Fin (j + 1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (a : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n) (ha : MemLp a p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (A B E J : ℝ)
    (hV : ∀ j, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1) * ∑ k, ‖w j k‖ ^ p.val ≤ A)
    (hD : ∀ j, (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (Nat.succ_pos j)
      (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j)) t‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ B)
    (hH : ∀ j k, ‖PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j) k‖ ^ 2 ≤ E)
    (hJ : ∀ j, (∑ k : Fin (j + 1), ‖PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j) k.succ -
      PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j) k.castSucc‖ ^ 2) ≤ J) :
    ∃ L : PParabolic.Existence.Internal.Replacement.Compactness.CommonLimits hp hbt w (ha.toLp a) E, ∃ W : PParabolic.FunctionSpaces.Evolution.HPath D b T,
      (fun t => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (L.profile t)) hp)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] W.interior ∧
      W (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0 ∧ (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ‖W t‖ ≤ Real.sqrt E) ∧
      Integrable (fun t => L.derivative t (L.profile t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp W (fun t => L.derivative t) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        (1/2 : ℝ) * ‖W t‖^2 - (1/2 : ℝ) * ‖W s‖^2 =
          ∫ τ, L.derivative τ (L.profile τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p W = L.value ∧
      (∀ K : StrongDual ℝ (PParabolic.FunctionSpaces.ValueLp D),
        Tendsto (fun j => K (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w (L.index j)) (Fin.last (L.index j + 1))))
          atTop (𝓝 (K (W (PParabolic.FunctionSpaces.Evolution.terminalTime hbt))))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ‖W (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)‖ ^ 2 ≤
        ‖PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w (L.index j)) (Fin.last (L.index j + 1))‖ ^ 2 + ε) := by
  obtain ⟨L⟩ := PParabolic.Existence.Internal.Replacement.Compactness.nonempty_commonLimits hp2 hp hbt w (ha.toLp a) A B E J hV hD hH hJ
  exact ⟨L, L.exists_energy_path hH⟩

end Wiener.Replacement.Compactness
