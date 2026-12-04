/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyLiftCombined
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.LiftTimeIntegral
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.MintyLiftCancellation
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

/-! The separately integrated lifted source equation. -/
@[expose] public section
open MeasureTheory Wiener.Evolution
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
/-- The actual lifted source equation holds with its separate time integrals. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_minty_lift_separated {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (d flux : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hflux : MemLp flux p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hbalance : (fun t => d t + flux t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F))
    (hident : PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12WeakFluxFunctional p hD flux hflux = PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ActualFluxTimeDual hn p hD hDb F (hu.toLp u))
    (v : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    Integrable (fun t => ∫ x, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x + (u t).val.fst.val.snd x))
      ((v t).val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
    Integrable (fun t => ∫ x, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivative F t x * (v t).val.fst.val.fst x
      ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
    (∫ t, d t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
    (∫ t, (∫ x, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x + (u t).val.fst.val.snd x))
        ((v t).val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
    -(∫ t, (∫ x, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivative F t x * (v t).val.fst.val.fst x
      ∂PParabolic.FunctionSpaces.spatialMeasure D) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  let P : PParabolic.FunctionSpaces.Evolution.Time a b → ℝ := fun t => ∫ x, inner ℝ
    (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x + (u t).val.fst.val.snd x))
    ((v t).val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D
  let T : PParabolic.FunctionSpaces.Evolution.Time a b → ℝ := fun t => ∫ x,
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivative F t x * (v t).val.fst.val.fst x ∂PParabolic.FunctionSpaces.spatialMeasure D
  have hT : Integrable T (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_lift_time_pairing_integrable hn p hD hDb F v hv
  have hb := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_actual_shiftedFlux_memLp hn p hD hDb F u hu
  obtain ⟨_c, _C, _hc, _hC, hdata⟩ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_operator_data.{0} hn p
  have hq := (hdata D hD hDb a b F).2.2.2.1
  have hBi := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hb hv
  have hQi := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hq hv
  have hcombo : Integrable (fun t => P t + T t) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    apply (hBi.sub hQi).congr
    filter_upwards with t
    exact PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_minty_lift_pointwise_cancel hn p hD hDb F t (u t) (v t)
  have hP : Integrable P (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    apply (hcombo.sub hT).congr
    filter_upwards with t
    simp only [Pi.sub_apply, add_sub_cancel_right]
  refine ⟨hP, hT, ?_⟩
  have he := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_minty_lift_combined hn p hD hDb F u hu d flux hd hflux hbalance hident v hv
  change (∫ t, d t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) + (∫ t, P t + T t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) = 0 at he
  rw [integral_add hP hT] at he
  change (∫ t, d t (v t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) + (∫ t, P t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
    -(∫ t, T t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
  linarith only [he]
end Wiener.Resolutivity.Dirichlet
end
