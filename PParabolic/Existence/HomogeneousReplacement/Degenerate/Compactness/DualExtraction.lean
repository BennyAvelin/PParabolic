/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Compactness.DualRepresentation
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Compactness.StrongWeak
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement
namespace Wiener.Replacement.Compactness
end Wiener.Replacement.Compactness


/-! Weak extraction of the original finite V-star step profiles from their
original uniform Lpprime budget. Spatial densities are produced internally,
not supplied by a limiting equation or the shifted-flux averaging bridge. -/

public section
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.Replacement.Compactness
open Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

/-- The actual original-dual class of the finite slope array. -/
@[expose] def _root_.PParabolic.Existence.Internal.Replacement.Compactness.stepDual (hbt : b < T) {K : ℕ} (hK : 0 < K)
    (d : Fin K → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) :
    Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
  (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt hK d p.dual.q).toLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt hK d)

theorem _root_.PParabolic.Existence.Internal.Replacement.Compactness.exists_stepDual_weak_subsequence (hbt : b < T)
    (N : ℕ → ℕ) (hN : ∀ j, 0 < N j)
    (d : (j : ℕ) → Fin (N j) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) (B : ℝ)
    (hB : ∀ j, (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (hN j) (d j) t‖ ^ p.conjugate
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ B) :
    ∃ (v : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (σ : ℕ → ℕ),
      StrictMono σ ∧
      ∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
        Tendsto (fun j => L (PParabolic.Existence.Internal.Replacement.Compactness.stepDual hbt (hN (σ j)) (d (σ j)))) atTop (𝓝 (L v)) := by
  classical
  obtain ⟨C, hC, hrep⟩ := PParabolic.Existence.Internal.Replacement.Compactness.exists_dual_density_constant
    (hn := hn) (p := p) (ho := ho) (hb := hb)
  have hex (j : ℕ) (k : Fin (N j)) := hrep (d j k)
  choose q hq using hex
  let Q := fun j => (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (hN j) (q j) p.dual.q).toLp
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (hN j) (q j))
  have hbudget (j : ℕ) : (∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (hN j) (q j) t‖ ^ p.conjugate
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ C ^ p.conjugate * B := by
    calc
      _ ≤ ∫ t, C ^ p.conjugate * ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (hN j) (d j) t‖ ^ p.conjugate
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
        apply integral_mono (PParabolic.FunctionSpaces.Internal.Evolution.integrable_norm_rpow_uniformStepProfile hbt (hN j) (q j) _)
          ((PParabolic.FunctionSpaces.Internal.Evolution.integrable_norm_rpow_uniformStepProfile hbt (hN j) (d j) _).const_mul _)
        intro t
        have h := Real.rpow_le_rpow (norm_nonneg _)
          (hq j (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt (hN j) t)).1 p.dual.pos.le
        rw [Real.mul_rpow hC (norm_nonneg _)] at h
        exact h
      _ = C ^ p.conjugate * ∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (hN j) (d j) t‖ ^ p.conjugate
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB j) (Real.rpow_nonneg hC _)
  have hnorm (j : ℕ) : ‖Q j‖ ≤ (C ^ p.conjugate * B) ^ p.conjugate⁻¹ := by
    rw [Lp.norm_toLp]
    have h := PParabolic.Equation.Internal.eLpNorm_le_of_integral_norm_rpow_le p.dual
      (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (hN j) (q j) p.dual.q) (hbudget j)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
      (ENNReal.toReal_ofReal (Real.rpow_nonneg
        ((integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _).trans (hbudget j)) _))
  obtain ⟨e, _, _⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp hb b T (E := PParabolic.HilbertVec n) p.dual
  obtain ⟨F, σ, hσ, hF⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTime_weak_subsequence hb b T p.dual
    (fun j => e.symm (Q j)) ⟨(C ^ p.conjugate * B) ^ p.conjugate⁻¹,
      fun j => by rw [e.symm.norm_map]; exact hnorm j⟩
  let LF := PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual (hn := hn) (p := p) (ho := ho) (hb := hb)
  let AF := (LF.compLpL p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).comp e.toLinearIsometry.toContinuousLinearMap
  have hclass (j : ℕ) : AF (e.symm (Q j)) = PParabolic.Existence.Internal.Replacement.Compactness.stepDual hbt (hN j) (d j) := by
    change LF.compLpL p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (e (e.symm (Q j))) = _
    rw [e.apply_symm_apply]
    apply Lp.ext
    filter_upwards [LF.coeFn_compLpL (Q j),
      (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (hN j) (q j) p.dual.q).coeFn_toLp,
      (PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (hN j) (d j) p.dual.q).coeFn_toLp] with t h1 h2 h3
    change (LF.compLpL p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (Q j)) t =
      ((PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (hN j) (d j) p.dual.q).toLp
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (hN j) (d j))) t
    rw [h1, h2, h3]
    exact (hq j (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt (hN j) t)).2
  refine ⟨AF F, σ, hσ, ?_⟩
  intro L
  have h := hF (L.comp AF)
  change Tendsto (fun j => L (AF (e.symm (Q (σ j))))) atTop (𝓝 (L (AF F))) at h
  simpa only [hclass] using h

end Wiener.Replacement.Compactness
