/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Compactness.CommonLimits
public import PParabolic.Existence.Rothe.Variational.EulerEnergyLimits
public import PParabolic.Existence.Rothe.Variational.EulerTerminalWeakLimit
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement
namespace Wiener.Replacement.Compactness
end Wiener.Replacement.Compactness
namespace Wiener.Replacement.Compactness.CommonLimits
end Wiener.Replacement.Compactness.CommonLimits


/-! Continuous H energy path, initial zero and terminal weak H convergence
from the actually extracted common limits. No flux-average bridge is used. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.Replacement.Compactness
open Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T E : ℝ}
  {hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val} {hbt : b < T}
  {w : (j : ℕ) → Fin (j + 1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
  {a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)}

/-- The extracted raw V profile and original dual derivative produce the
closed H representative, all closed-pair energies and both endpoint traces. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.Compactness.CommonLimits.exists_energy_path (L : PParabolic.Existence.Internal.Replacement.Compactness.CommonLimits hp hbt w a E)
    (hH : ∀ j k, ‖PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j) k‖ ^ 2 ≤ E) :
    ∃ W : PParabolic.FunctionSpaces.Evolution.HPath D b T,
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
  let N := fun j => L.index j + 1
  let hN := fun j => Nat.succ_pos (L.index j)
  let q := fun j => PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w (L.index j))
  have hstrong : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (hN j) (q j)))
      atTop (𝓝 L.value) := L.strong_affine
  have hzero : Tendsto (fun j => q j 0) atTop (𝓝 0) := by
    simp only [q, PParabolic.Existence.Internal.Replacement.Compactness.valueKnots_zero]
    exact tendsto_const_nhds
  obtain ⟨W, hW, _⟩ := PParabolic.Existence.Internal.Evolution.existsUnique_energy_path_of_affine_mesh_limits hp hbt N hN q 0
    L.value L.profile L.derivative hzero hstrong L.weak_derivative L.shared_values
    (Real.sqrt E) L.value_bound
  obtain ⟨hshare, hinit, hbound, hint, hdist, henergy⟩ := hW
  have hclass : PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p W = L.value := by
    apply Lp.ext
    filter_upwards [PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp_coeFn p W, hshare, L.shared_values] with t h1 h2 h3
    exact h1.trans (h2.symm.trans h3)
  have hs : Tendsto (fun j => PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (hN j) (q j)))
      atTop (𝓝 (PParabolic.FunctionSpaces.Internal.Evolution.closedPathTimeLp p W)) := by
    rw [hclass]
    exact hstrong
  have hd : ∀ K : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
      Tendsto (fun j => K (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivativeTimeLp hp hbt (hN j) (q j)))
        atTop (𝓝 (K ((Lp.memLp L.derivative).toLp (fun t => L.derivative t)))) := by
    simpa only [Lp.toLp_coeFn] using L.weak_derivative
  obtain ⟨hweak, _, hlsc⟩ := PParabolic.Existence.Internal.Evolution.terminal_weak_and_norm_sq_le_of_affine_limits hp hbt N hN q W
    (Lp.memLp L.derivative) hdist hs hd (Real.sqrt E)
    (fun j => Real.le_sqrt_of_sq_le (hH (L.index j) (Fin.last (L.index j + 1))))
  exact ⟨W, hshare, hinit, hbound, hint, hdist, henergy, hclass, hweak, hlsc⟩

end Wiener.Replacement.Compactness
