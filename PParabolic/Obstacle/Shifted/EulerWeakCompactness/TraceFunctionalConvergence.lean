/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.TimeDependent.AffineProfiles
import Mathlib.Analysis.InnerProductSpace.Dual
import PParabolic.Existence.Rothe.Legacy.RotheTracesBase
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open Filter
open scoped Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle

/-- The same bounded closed-time paths converge against every Hilbert dual
functional when their observations on a dense range converge. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_trace_functional_convergence
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ} (J : V →L[ℝ] H) (hJ : DenseRange J)
    (A : ℕ → C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, H))
    (Uclosed : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, H)) (B : ℝ)
    (hbound : ∀ j t, ‖A j t‖ ≤ B)
    (hpoint : ∀ (v : V) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T),
      Tendsto (fun j => inner ℝ (A j t) (J v)) atTop
        (𝓝 (inner ℝ (Uclosed t) (J v)))) :
    ∀ (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T) (L : StrongDual ℝ H),
      Tendsto (fun j => L (A j t)) atTop (𝓝 (L (Uclosed t))) := by
  intro t L
  let w : H := (InnerProductSpace.toDual ℝ H).symm L
  have hL (z : H) : L z = inner ℝ z w :=
    ((real_inner_comm _ _).trans InnerProductSpace.toDual_symm_apply).symm
  have hDense : ∀ v : V,
      Tendsto (fun j => inner ℝ (A j t) (J v)) atTop
        (𝓝 (inner ℝ (Uclosed t) (J v))) := fun v => hpoint v t
  have hAll := PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_tendsto_inner_of_dense_range J hJ
    (fun j => A j t) (Uclosed t) B (fun j => hbound j t) hDense w
  have hTerms : (fun j => L (A j t)) = (fun j => inner ℝ (A j t) w) :=
    funext fun j => hL (A j t)
  rw [hTerms, hL (Uclosed t)]
  exact hAll

end Wiener.Resolutivity.Obstacle
end
