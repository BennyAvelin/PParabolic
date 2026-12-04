/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.EulerUniformGradient
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceGraphGradientBound
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! Geometry-only uniform Poincaré estimates for Euler graph spaces. -/

@[expose] public section
noncomputable section
namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

/-- Poincaré constants are chosen from the domain before the evolution data. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.eulerUniformGraphPoincare {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (center : PParabolic.Space n) (radius : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : PParabolic.RotheData n p),
      d.center = center → d.radius = radius → ∀ v : d.V,
      ‖PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v‖ ≤
        C * ‖PParabolic.Existence.Internal.Existence.Rothe.gradientMap d v‖ := by
  letI : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt hn)⟩
  have hb : Bornology.IsBounded (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain center radius) := by
    rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataDomain_eq_translate_ball]
    exact (LipschitzWith.mk_one (fun x y : PParabolic.Space n => by simp)).isBounded_image
      (PParabolic.Analysis.isBounded_euclideanBall radius)
  obtain ⟨C, hC, hP⟩ := PParabolic.FunctionSpaces.ZeroTraceClass.exists_value_poincare_constant p
    (D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain center radius) (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen center radius) hb
  refine ⟨C, hC, ?_⟩
  intro d hc hr v
  subst center
  subst radius
  rw [PParabolic.Existence.Internal.Existence.Rothe.gradientMap_apply]
  change ‖v.val.fst.val.fst‖ ≤ C * ‖v.val.fst.val.snd‖
  exact hP v.val.fst

end Wiener.Existence.Rothe
end
