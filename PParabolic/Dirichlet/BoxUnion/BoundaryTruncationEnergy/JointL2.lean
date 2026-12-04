/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
import PParabolic.FunctionSpaces.TimeDependent.HPathJointRepresentatives
import Mathlib.Tactic
import PParabolic.Equation.Evolution.Equation
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal
namespace Wiener.Resolutivity.Dirichlet

private theorem scalar_fubini_at_index {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ}
    (hD : Bornology.IsBounded D) (r : PParabolic.Exponent) (q : ENNReal) [Fact (1 ≤ q)] (hr : r.q = q) :
    ∃ e : Lp ℝ q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≃ₗᵢ[ℝ]
        Lp (Lp ℝ q (PParabolic.FunctionSpaces.spatialMeasure D)) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      ∀ g, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (g t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => e.symm g (x, t) := by
  subst q
  obtain ⟨e, _, he⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp hD b T (E := ℝ) r
  exact ⟨e, he⟩

/-- A Bochner L² path has a jointly measurable spatial representative with
sections equal to that same path almost everywhere. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_joint_L2_representative {n : ℕ} {D : Set (PParabolic.Space n)}
    (hDb : Bornology.IsBounded D) {b T : ℝ}
    (v : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D))
    (hv : MemLp v 2 (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃ V : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ,
      MemLp V 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (v t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => V (x,t) := by
  let two : PParabolic.Exponent := ⟨2, by norm_num⟩
  obtain ⟨e, he⟩ := Wiener.Resolutivity.Dirichlet.scalar_fubini_at_index (b := b) (T := T) hDb two 2 (by norm_num [two, PParabolic.Exponent.q])
  let V := e.symm (hv.toLp v)
  refine ⟨V, Lp.memLp V, ?_⟩
  filter_upwards [he (hv.toLp v), hv.coeFn_toLp] with t ht hv'
  rw [hv'] at ht
  exact ht

end Wiener.Resolutivity.Dirichlet
end
