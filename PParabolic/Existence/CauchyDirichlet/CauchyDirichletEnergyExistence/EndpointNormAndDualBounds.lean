/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.Endpoint
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyLimsup
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EndpointSlopeBridge
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.EndpointEReal
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! The endpoint weak-limit estimates give the endpoint norm and weak-equation conclusions for the source sequence. -/
@[expose] public section
open MeasureTheory Set Filter Wiener Wiener.Evolution
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- Assuming `hEnd` gives the endpoint convergence data for the affine sequence, there is a
path with the same limit, weak equation, and terminal norm lower bound. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_full_endpoint_supplies_m2 {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ} (hab : a < b)
    (z0 : ∀ N : ℕ, Fin (N + 2) → PParabolic.MixedGraph p hD)
    (σ : ℕ → ℕ) (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (d : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hEnd : letI : NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
      letI : NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD
      letI : NormedAddCommGroup ((@Lp (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))) :=
        @Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
          (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) ⟨p.q_one_lt.le⟩
      letI : NormedSpace ℝ ((@Lp (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))) :=
        @Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
          (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) ℝ inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) ⟨p.q_one_lt.le⟩
      let M := fun j => σ j + 1
      let hM : ∀ j, 0 < M j := fun j => Nat.succ_pos (σ j)
      let z := fun j => z0 (σ j)
      ∃ C : ℝ, ∃ U : PParabolic.FunctionSpaces.Evolution.HPath D a b,
        (∀ j t, ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j) (z j) t)‖ ≤ C) ∧
        (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun t => PParabolic.FunctionSpaces.Evolution.HPath.interior U t) ∧
        (∀ j (v : PParabolic.MixedGraph p hD) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b),
          inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j) (z j) t))
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) =
          ∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivative p hD hab (hM j) (z j) τ v
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) ∧
        (∀ (v : PParabolic.MixedGraph p hD) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b),
          Tendsto (fun j => ∫ τ, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivative p hD hab (hM j) (z j) τ v
            ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) atTop
            (𝓝 (∫ τ, d τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t))) ∧
        (∀ L : (@ContinuousLinearMap ℝ ℝ inferInstance inferInstance (RingHom.id ℝ) (@Lp (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) inferInstance inferInstance ℝ inferInstance inferInstance (@NormedSpace.toModule ℝ (@Lp (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) inferInstance (@NormedAddCommGroup.toSeminormedAddCommGroup _ (@Lp.instNormedAddCommGroup (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) ⟨p.q_one_lt.le⟩)) (@Lp.instNormedSpace (PParabolic.FunctionSpaces.Evolution.Time a b) (PParabolic.MixedGraph p hD) inferInstance p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) (PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD) ℝ inferInstance (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace p hD) ⟨p.q_one_lt.le⟩)) inferInstance),
          Tendsto (fun j => L (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphTimeLp p hD hab (hM j) (z j))) atTop
            (𝓝 (L (hu.toLp u)))) ∧
        (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
          Tendsto (fun j => ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
            PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j)
              (fun k => inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z j k))
                (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * φ t.val
                  ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) atTop
            (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t)
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b))) ∧
        (∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
          Tendsto (fun j => ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
            PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (hM j)
              (fun k => inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z j k))
                (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * deriv φ t.val
                  ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) atTop
            (𝓝 (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior U t)
              (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b))) ∧
        U (PParabolic.FunctionSpaces.Evolution.initialTime hab) = 0 ∧
        (∀ L : PParabolic.FunctionSpaces.ValueLp D →L[ℝ] ℝ, Tendsto (fun j => L (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
          (z j (Fin.last (M j))))) atTop (𝓝 (L (U (PParabolic.FunctionSpaces.Evolution.terminalTime hab))))) ∧
        ‖U (PParabolic.FunctionSpaces.Evolution.terminalTime hab)‖ ^ 2 ≤
          liminf (fun j => ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z j (Fin.last (M j)))‖ ^ 2) atTop) :
    ∃ U : PParabolic.FunctionSpaces.Evolution.HPath D a b, ((fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) ∧
      U (PParabolic.FunctionSpaces.Evolution.initialTime hab) = 0 ∧
      (∀ (j : ℕ) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) (v : PParabolic.MixedGraph p hD),
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
          (PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hab (Nat.zero_lt_succ (σ j)) (z0 (σ j)) t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) =
        ∫ τ, (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (σ j + 1))⁻¹ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z0 (σ j) k.succ - z0 (σ j) k.castSucc)))) τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) ∧
      (∀ (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) (v : PParabolic.MixedGraph p hD),
        Tendsto (fun j => ∫ τ, (PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j))
          (fun k => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (σ j + 1))⁻¹ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z0 (σ j) k.succ - z0 (σ j) k.castSucc)))) τ v
          ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t) atTop
          (𝓝 (∫ τ, d τ v ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hab) t))) ∧
      (∀ L : StrongDual ℝ (PParabolic.FunctionSpaces.ValueLp D),
        Tendsto (fun j => L (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z0 (σ j) (Fin.last (σ j + 1))))) atTop (𝓝 (L (U (PParabolic.FunctionSpaces.Evolution.terminalTime hab))))) ∧
      ((‖U (PParabolic.FunctionSpaces.Evolution.terminalTime hab)‖ ^ 2 : ℝ) : EReal) ≤
        liminf (fun j => ((‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z0 (σ j) (Fin.last (σ j + 1)))‖ ^ 2 : ℝ) : EReal)) atTop := by
  obtain ⟨_C, U, _hbound, hrep, hidentity, hpointwise, _haffine,
    _hsmooth, _hderivsmooth, hzero, hterminal, _hreal⟩ := hEnd
  refine ⟨U, hrep, hzero, ?_, ?_, hterminal, ?_⟩
  · intro j t v
    have hs := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_endpoint_slope_eq p hD hab (σ j) (z0 (σ j))
    have he := hidentity j v t
    rw [hs] at he
    exact he
  · intro t v
    have hh := hpointwise v t
    have hs : ∀ j, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12AffineGraphDerivative p hD hab (Nat.zero_lt_succ (σ j)) (z0 (σ j)) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile hab (Nat.zero_lt_succ (σ j)) (fun k =>
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b (σ j + 1))⁻¹ • PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z0 (σ j) k.succ - z0 (σ j) k.castSucc))) :=
      fun j => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_endpoint_slope_eq p hD hab (σ j) (z0 (σ j))
    simpa only [hs] using hh
  · exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_weak_dual_norm_sq_ereal_liminf _ _ hterminal
end Wiener.Resolutivity.Dirichlet
end
