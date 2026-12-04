/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.TimeDual
import PParabolic.Equation.Weak.Basic.Adapters
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open MeasureTheory Set Filter Wiener.Evolution Wiener.LocalEnergy.Weak
open scoped ENNReal Topology ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- Smooth-time scalar tests on a dense set identify integrable dual profiles
on the original time interval, simultaneously as functionals. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dual_time_profiles_ae_eq_of_spanning_tests {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {a b : ℝ}
    (f g : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ V)
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) (hg : Integrable g (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (S : Set V) (hS : Dense ((Submodule.span ℝ S : Submodule ℝ V) : Set V))
    (htest : ∀ v ∈ S, ∀ (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, φ t.val * f t v ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, φ t.val * g t v ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :
    f =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] g := by
  apply PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dual_time_profiles_ae_eq_of_tests f g hf hg
  intro v φ hφ hc hs
  have hm : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => φ t.val) ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff).2
    exact (hφ.continuous.memLp_of_hasCompactSupport hc).restrict _
  have hfi : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => φ t.val • f t) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    hf.smul_of_top_right hm
  have hgi : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => φ t.val • g t) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    hg.smul_of_top_right hm
  let F : StrongDual ℝ V := ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, φ t.val • f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b
  let G : StrongDual ℝ V := ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, φ t.val • g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b
  have hF (w : V) : F w = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, φ t.val * f t w ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    rw [show F w = (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, φ t.val • f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) w from rfl,
      ContinuousLinearMap.integral_apply hfi]
    rfl
  have hG (w : V) : G w = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, φ t.val * g t w ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    rw [show G w = (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, φ t.val • g t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) w from rfl,
      ContinuousLinearMap.integral_apply hgi]
    rfl
  have heqOn (w : V) (hw : w ∈ Submodule.span ℝ S) : F w = G w := by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      rw [hF,hG]
      exact htest w hw φ hφ hc hs
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | smul c x _ hx => simp only [map_smul, hx]
  have heq (w : V) : F w = G w :=
    closure_minimal (s := (Submodule.span ℝ S : Set V)) (t := {w | F w = G w})
      (fun x hx => heqOn x hx) (isClosed_eq F.continuous G.continuous) (hS w)
  exact (hF v).symm.trans ((heq v).trans (hG v))
end Wiener.Resolutivity.Dirichlet
