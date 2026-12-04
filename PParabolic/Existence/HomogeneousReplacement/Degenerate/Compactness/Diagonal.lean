/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Compactness.IntegratedEquation
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Compactness.WeakPairing
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement
namespace Wiener.Replacement.Compactness
end Wiener.Replacement.Compactness
namespace Wiener.Replacement.Compactness.CommonLimits
end Wiener.Replacement.Compactness.CommonLimits


/-! The original forcing work converges by strong cell averaging and weak original
V convergence; terminal weak H gives the diagonal upper bound. The finite
equation and finite-energy hypotheses are explicit inputs to the argument. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.Replacement.Compactness
open Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T E : ℝ}
  {hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val} {hbt : b < T}
  {w : (j : ℕ) → Fin (j + 1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
  {a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)}

/-- Actual original forcing work, without a hypothesized work limit. -/
private theorem CommonLimits.forcing_work_tendsto (L : PParabolic.Existence.Internal.Replacement.Compactness.CommonLimits hp hbt w a E)
    (r : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) (A : ℝ)
    (hV : ∀ j, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1) * ∑ k, ‖w j k‖ ^ p.val ≤ A)
    (S : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ]
      Lp ℝ p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) :
    Tendsto (fun j => ∫ xt, PParabolic.Existence.Internal.Replacement.Compactness.averageDensity p.dual hb hbt (Nat.succ_pos (L.index j)) r xt *
      S (PParabolic.Existence.Internal.Replacement.Compactness.stepV hbt (Nat.succ_pos (L.index j)) (w (L.index j))) xt ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)
      atTop (𝓝 (∫ xt, r xt * S L.profile xt ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let B := (ContinuousLinearMap.mul ℝ ℝ).lpPairing (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) p.dual.q p.q
  have hx : Tendsto (fun j => PParabolic.Existence.Internal.Replacement.Compactness.averageDensity p.dual hb hbt (Nat.succ_pos (L.index j)) r)
      atTop (𝓝 r) := (PParabolic.Existence.Internal.Replacement.FluxAverage.tendsto_averageLp p.dual hbt r).comp L.strictMono.tendsto_atTop
  have hy : ∀ K : StrongDual ℝ (Lp ℝ p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)),
      Tendsto (fun j => K (S (PParabolic.Existence.Internal.Replacement.Compactness.stepV hbt (Nat.succ_pos (L.index j)) (w (L.index j)))))
        atTop (𝓝 (K (S L.profile))) := fun K => L.weak_profile (K.comp S)
  have hbound (j : ℕ) : ‖S (PParabolic.Existence.Internal.Replacement.Compactness.stepV hbt (Nat.succ_pos (L.index j)) (w (L.index j)))‖ ≤
      ‖S‖ * A ^ p.val⁻¹ :=
    (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (PParabolic.Existence.Internal.Replacement.Compactness.norm_stepV_le hbt (Nat.succ_pos (L.index j)) (w (L.index j)) (hV (L.index j))) (norm_nonneg S))
  have h := PParabolic.Existence.Internal.Replacement.Compactness.tendsto_bilinear_of_strong_weak_of_bound B _ _ r (S L.profile) hx hy
    (‖S‖ * A ^ p.val⁻¹) hbound
  simpa only [B, ContinuousLinearMap.lpPairing_eq_integral, ContinuousLinearMap.mul_apply'] using h

/-- Internal energy calculus after the separately proved linearized equation.
The path, zero initial value, terminal weak convergence and forcing work limit
are all produced inside this proof. -/
private theorem CommonLimits.diagonal_of_linearized_and_discrete_energy
    (L : PParabolic.Existence.Internal.Replacement.Compactness.CommonLimits hp hbt w a E) (r : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (A : ℝ) (hV : ∀ j, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1) * ∑ k, ‖w j k‖ ^ p.val ≤ A)
    (hH : ∀ j k, ‖PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j) k‖ ^ 2 ≤ E)
    (S : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ]
      Lp ℝ p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hS : ∀ v, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      S v (x, t) = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v t)) hp x))
    (hlinear : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      L.derivative t v + (∫ x, inner ℝ (L.flux (x, t)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, r (x, t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D)
    (hfinite : ∀ j,
      (1/2 : ℝ) * ‖PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j) (Fin.last (j + 1))‖ ^ 2 +
        (∫ xt, inner ℝ (PParabolic.Existence.Internal.Replacement.Compactness.shiftedFluxClass a (PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hbt (Nat.succ_pos j) (w j)) xt)
          (PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hbt (Nat.succ_pos j) (w j) xt) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤
        ∫ xt, PParabolic.Existence.Internal.Replacement.Compactness.averageDensity p.dual hb hbt (Nat.succ_pos j) r xt *
          S (PParabolic.Existence.Internal.Replacement.Compactness.stepV hbt (Nat.succ_pos j) (w j)) xt ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      (∫ xt, inner ℝ (PParabolic.Existence.Internal.Replacement.Compactness.shiftedFluxClass a
        (PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hbt (Nat.succ_pos (L.index j)) (w (L.index j))) xt)
        (PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hbt (Nat.succ_pos (L.index j)) (w (L.index j)) xt)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤
      (∫ xt, inner ℝ (L.flux xt) (L.gradient L.profile xt) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) + ε := by
  obtain ⟨W, _, hzero, _, _, _, henergy, _, _, hlsc⟩ := L.exists_energy_path hH
  obtain ⟨_, _, _, hall⟩ := PParabolic.Existence.Internal.Replacement.Compactness.integrated_linear_equation hp L.derivative L.flux r
    L.gradient L.gradient_sections S hS hlinear L.profile
  have hfull : PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    have hslice : PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = univ := by
      ext t
      exact iff_of_true ⟨t.property.1, t.property.2.le⟩ (mem_univ t)
    simp only [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure, hslice, Measure.restrict_univ]
  have hraw := henergy (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) hbt.le
  rw [hzero, hfull, norm_zero, zero_pow (by omega : (2 : ℕ) ≠ 0), mul_zero, sub_zero] at hraw
  have hlimit : (1/2 : ℝ) * ‖W (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)‖ ^ 2 +
      (∫ xt, inner ℝ (L.flux xt) (L.gradient L.profile xt) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      0 + ∫ xt, r xt * S L.profile xt ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
    rw [hraw, zero_add]
    exact hall
  have hlower : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
      (1/2 : ℝ) * ‖W (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)‖ ^ 2 ≤
        (1/2 : ℝ) * ‖PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w (L.index j)) (Fin.last (L.index j + 1))‖ ^ 2 + δ := by
    intro δ hδ
    filter_upwards [hlsc (2 * δ) (by linarith only [hδ])] with j hj
    linarith only [hj]
  exact PParabolic.Analysis.Internal.EnergyDiagonal.eventually_energy_le_of_limit_identity
    (fun j => (hfinite (L.index j)).trans_eq (zero_add _).symm)
    (tendsto_const_nhds (x := (0 : ℝ))) ((Wiener.Replacement.Compactness.CommonLimits.forcing_work_tendsto (L := L) r A hV S)) hlower hlimit

/-- Source-level generic composition: the limiting equation, energy path,
initial/terminal traces and work convergence are NOT hypotheses. The inputs
are the literal finite averaged equations and finite product energy inequality
of this same family, besides its source compactness budgets. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.Compactness.CommonLimits.diagonal_of_discrete_equations
    (L : PParabolic.Existence.Internal.Replacement.Compactness.CommonLimits hp hbt w a E) (r : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (A : ℝ) (hV : ∀ j, PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T (j + 1) * ∑ k, ‖w j k‖ ^ p.val ≤ A)
    (hH : ∀ j k, ‖PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j) k‖ ^ 2 ≤ E)
    (S : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ]
      Lp ℝ p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hS : ∀ v, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      S v (x, t) = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (v t)) hp x))
    (heq : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ j, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb hp hbt (Nat.succ_pos j) (PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j)) t v +
        (∫ x, inner ℝ (PParabolic.Existence.Internal.Replacement.Compactness.averageDensity p.dual hb hbt (Nat.succ_pos j)
          (PParabolic.Existence.Internal.Replacement.Compactness.shiftedFluxClass a (PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hbt (Nat.succ_pos j) (w j))) (x, t))
          (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, PParabolic.Existence.Internal.Replacement.Compactness.averageDensity p.dual hb hbt (Nat.succ_pos j) r (x, t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D)
    (hfinite : ∀ j,
      (1/2 : ℝ) * ‖PParabolic.Existence.Internal.Replacement.Compactness.valueKnots hp (w j) (Fin.last (j + 1))‖ ^ 2 +
        (∫ xt, inner ℝ (PParabolic.Existence.Internal.Replacement.Compactness.shiftedFluxClass a (PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hbt (Nat.succ_pos j) (w j)) xt)
          (PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hbt (Nat.succ_pos j) (w j) xt) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤
        ∫ xt, PParabolic.Existence.Internal.Replacement.Compactness.averageDensity p.dual hb hbt (Nat.succ_pos j) r xt *
          S (PParabolic.Existence.Internal.Replacement.Compactness.stepV hbt (Nat.succ_pos j) (w j)) xt ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      (∫ xt, inner ℝ (PParabolic.Existence.Internal.Replacement.Compactness.shiftedFluxClass a
        (PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hbt (Nat.succ_pos (L.index j)) (w (L.index j))) xt)
        (PParabolic.Existence.Internal.Replacement.Compactness.jointGradient hbt (Nat.succ_pos (L.index j)) (w (L.index j)) xt)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤
      (∫ xt, inner ℝ (L.flux xt) (L.gradient L.profile xt) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) + ε := by
  have hlinear := L.linearized_equation_of_discrete_equations r A hV heq
  apply (Wiener.Replacement.Compactness.CommonLimits.diagonal_of_linearized_and_discrete_energy (L := L) r A hV hH S hS ?_ hfinite)
  filter_upwards [hlinear] with t ht
  exact fun v => (ht v).2.2

end Wiener.Replacement.Compactness
