/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Discrete.Equation
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement


/-! A single original-data family of actual V witnesses, common H knots,
closed affine paths, canonical distributional derivatives and unaveraged fluxes.
The constants are fixed by p before dimension, domain, time and source data. -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Wiener.Replacement

/-- Discrete Euler profiles constructed from the original data, with zero initial
datum. The estimates hold on the same arrays for every `N`, without assuming
a solution, an estimate, a force-average identity, or a compactness conclusion. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.exists_givenEuler_profile_family (p : PParabolic.Exponent) :
    ∃ C E : ℝ, 0 ≤ C ∧ 0 ≤ E ∧
    ∀ {n : ℕ} (hn : 2 ≤ n) (hp : 2 < p.val)
      {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
      {b T M : ℝ} (hbt : b < T)
      (a : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
      (_ha : MemLp a p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
      (f : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
      (hf : AEStronglyMeasurable (fun xt : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f xt.1 xt.2)
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
      (hbound : ∀ᵐ xt ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, |f xt.1 xt.2| ≤ M),
    ∃ (F : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
      (u : (N : ℕ) → Fin (N + 1 + 1) → PParabolic.FunctionSpaces.ValueLp D)
      (w : (N : ℕ) → Fin (N + 1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb),
      ‖F‖ ≤ PParabolic.FunctionSpaces.DirichletSpace.reactionDualConstant hn p ho hb *
        ‖(PParabolic.Existence.Internal.Replacement.givenForcing_memLp p hb hf hbound).toLp
          (fun xt : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f xt.1 xt.2)‖ ∧
      (∫ τ, ‖F τ‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
        (PParabolic.FunctionSpaces.DirichletSpace.reactionDualConstant hn p ho hb) ^ p.conjugate *
          |M| ^ p.conjugate * (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T).real Set.univ ∧
      (∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        Integrable (fun x => f x τ * v.scalarLp x) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
        F τ v = ∫ x, f x τ * v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
      (∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        Integrable (fun x => f x τ * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp) x))
          (PParabolic.FunctionSpaces.spatialMeasure D) ∧
        F τ v = ∫ x, f x τ * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp) x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
      (∀ (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val < t.val),
        PParabolic.Existence.Internal.Replacement.stepLoad (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap
          (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)) (PParabolic.Existence.Internal.Replacement.cellForcingLp hb hf hbound s t hst) =
          (t.val - s.val)⁻¹ • ∫ τ, F τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      ∀ N : ℕ,
        u N 0 = 0 ∧
        (∀ k, u N k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w N k)) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp))) ∧
        (∀ k, PParabolic.Existence.Internal.Replacement.SatisfiesGivenCellEuler hn p hp ho hb
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt (Nat.succ_pos N) k.castSucc)
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt (Nat.succ_pos N) k.succ)
          (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hbt (Nat.succ_pos N) k)
          (a := a) (f := f) (u N k.castSucc) (w N k)) ∧
        (∀ j, ‖u N j‖ ^ 2 ≤
          2 * C * ∫ τ, ‖F τ‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        (∑ k : Fin (N + 1), ‖u N k.succ - u N k.castSucc‖ ^ 2) ≤
          2 * C * ∫ τ, ‖F τ‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T ∧
        (∫ τ, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos N) (w N) τ‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
          (2 * C / PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p) *
            ∫ τ, ‖F τ‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T ∧
        (∫ τ, ‖PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb
          (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp) hbt (Nat.succ_pos N) (u N) τ‖ ^ p.conjugate
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ E *
          ((∫ xt, ‖a xt‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) +
            (2 * C / PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p) *
              (∫ τ, ‖F τ‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
            ∫ τ, ‖F τ‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        (∫ xt, ‖PParabolic.Existence.Internal.Replacement.shiftedStepProductFlux hbt (Nat.succ_pos N) a (w N) xt‖ ^ p.conjugate
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤ E *
          ((∫ xt, ‖a xt‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) +
            (2 * C / PParabolic.Equation.Internal.Replacement.shiftCoercivityConstant p) *
              (∫ τ, ‖F τ‖ ^ p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
        MemLp (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos N) (w N)) p.q
          (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        MemLp (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)
          hbt (Nat.succ_pos N) (u N)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        MemLp (PParabolic.Existence.Internal.Replacement.shiftedStepProductFlux hbt (Nat.succ_pos N) a (w N)) p.dual.q
          (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
        (∀ τ, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos N) (w N) τ))
          (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)) =
            PParabolic.Existence.Internal.Evolution.eulerHStepProfile hbt (Nat.succ_pos N) (u N) τ) ∧
        PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb
          (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)
          (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (Nat.succ_pos N) (u N))
          (PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)
            hbt (Nat.succ_pos N) (u N)) ∧
        PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (Nat.succ_pos N) (u N) (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0 ∧
        PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (Nat.succ_pos N) (u N) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) =
          u N (Fin.last (N + 1)) ∧
        (∀ (τ : PParabolic.FunctionSpaces.Evolution.Time b T) (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb),
          PParabolic.FunctionSpaces.Internal.Evolution.affineDualDerivative hn p ho hb (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)
              hbt (Nat.succ_pos N) (u N) τ v +
            PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt (Nat.succ_pos N)
              (fun σ => ∫ x, inner ℝ (PParabolic.Existence.Internal.Replacement.shiftedStepProductFlux hbt (Nat.succ_pos N) a (w N) (x, σ))
                (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) τ =
            -PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt (Nat.succ_pos N)
              (fun σ => ∫ x, f x σ * v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D) τ) ∧
        ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (ψ : ℝ → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Set.Ioo b T →
          -(∫ τ, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior
              (PParabolic.FunctionSpaces.Internal.Evolution.affinePath hbt (Nat.succ_pos N) (u N)) τ)
              ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp))) * deriv ψ τ.val
                ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
            (∫ τ, PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt (Nat.succ_pos N)
              (fun σ => ∫ x, inner ℝ (PParabolic.Existence.Internal.Replacement.shiftedStepProductFlux hbt (Nat.succ_pos N) a (w N) (x, σ))
                (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) τ * ψ τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
            -(∫ τ, PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt (Nat.succ_pos N)
              (fun σ => ∫ x, f x σ * v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D) τ * ψ τ.val
                ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  classical
  obtain ⟨C, hC, hY⟩ := PParabolic.Existence.Internal.Replacement.exists_shifted_young_constant p
  obtain ⟨E, hE, hP⟩ := PParabolic.Existence.Internal.Replacement.exists_discrete_power_constant p
  refine ⟨C, E, hC, hE, ?_⟩
  intro n hn hp D ho hb b T M hbt a ha f hf hbound
  obtain ⟨F, hFnorm, hFphys, hFcell⟩ := PParabolic.Existence.Internal.Replacement.exists_givenForcingDual hn p hp ho hb hf hbound
  have hfinite (N : ℕ) : ∃ (u : Fin (N + 1 + 1) → PParabolic.FunctionSpaces.ValueLp D)
      (w : Fin (N + 1) → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb),
      u 0 = 0 ∧
      (∀ k, u k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w k)) (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp))) ∧
      (∀ k, PParabolic.Existence.Internal.Replacement.SatisfiesGivenCellEuler hn p hp ho hb
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt (Nat.succ_pos N) k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt (Nat.succ_pos N) k.succ)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_castSucc_lt_succ hbt (Nat.succ_pos N) k)
        (a := a) (f := f) (u k.castSucc) (w k)) := by
    obtain ⟨u, hu, _⟩ := PParabolic.Existence.Internal.Replacement.exists_unique_givenFiniteEulerChain hn p hp ho hb hbt
      (Nat.succ_pos N) a f ha hf hbound 0
    choose w huw heq using hu.2
    exact ⟨u, w, hu.1, huw, heq⟩
  choose u w hu0 huw heq using hfinite
  refine ⟨F, u, w, hFnorm, PParabolic.Existence.Internal.Replacement.givenForcingDual_energy_le hn p ho hb hf hbound F hFnorm,
    hFphys, (PParabolic.Existence.Internal.Replacement.givenForcingDual_toValueLp hn p ho hb F hFphys).mono
      (fun _ hτ v => hτ v (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)), hFcell, fun N => ?_⟩
  have hbud := PParabolic.Existence.Internal.Replacement.givenFiniteEuler_budgets hn p hp ho hb hbt (Nat.succ_pos N) ha hf hbound
    C E hC hE hY hP F hFcell (u N) (w N) (hu0 N) (huw N) (heq N)
  refine ⟨hu0 N, huw N, heq N, hbud.1, hbud.2.1, ?_, ?_, ?_,
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_uniformStepProfile hbt (Nat.succ_pos N) (w N) p.q,
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_affineDualDerivative hn p ho hb (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp)
      hbt (Nat.succ_pos N) (u N) p.dual.q,
    PParabolic.Existence.Internal.Replacement.memLp_shiftedStepProductFlux hbt (Nat.succ_pos N) ha (w N), ?_,
    PParabolic.FunctionSpaces.Internal.Evolution.hasDistributionalTimeDerivative_affinePath hn p ho hb
      (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp) hbt (Nat.succ_pos N) (u N), ?_,
    PParabolic.FunctionSpaces.Internal.Evolution.affinePath_terminal hbt (Nat.succ_pos N) (u N),
    PParabolic.Existence.Internal.Replacement.givenFiniteEuler_time_equation hn p hp ho hb hbt (Nat.succ_pos N) ha hf hbound
      F (hFphys.mono fun _ hτ v => (hτ v).2) hFcell (u N) (w N) (huw N) (heq N),
    PParabolic.Existence.Internal.Replacement.givenFiniteEuler_finite_test hn p hp ho hb hbt (Nat.succ_pos N) ha hf hbound
      F (hFphys.mono fun _ hτ v => (hτ v).2) hFcell (u N) (w N) (huw N) (heq N)⟩
  · rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile]
    exact hbud.2.2.1
  · change (∫ τ, ‖PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hbt (Nat.succ_pos N)
      (PParabolic.FunctionSpaces.Internal.Evolution.affineDualSlopes hn p ho hb (PParabolic.Existence.Internal.Replacement.replacement_sobolev_threshold hn p hp) b T (u N)) τ‖ ^
        p.conjugate ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ _
    rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_uniformStepProfile]
    exact hbud.2.2.2
  · exact (PParabolic.Existence.Internal.Replacement.integral_shiftedStepProductFlux_le hbt (Nat.succ_pos N) E hP ha (w N)).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hbud.2.2.1) hE)
  · intro τ
    exact (huw N (PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt (Nat.succ_pos N) τ)).symm
  · rw [PParabolic.FunctionSpaces.Internal.Evolution.affinePath_initial, hu0 N]

end Wiener.Replacement
end
