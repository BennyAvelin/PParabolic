/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Operator.Euler.Equation
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.FunctionSpaces.Sobolev.WeakGradient

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace PParabolic.Elliptic

/-- A continuous local Sobolev solution of the elliptic `p`-Laplace equation.

Source (manuscript, `sec:g-rough-sec`), with the flux convention
(manuscript, `eq:pde`) and the elliptic convention in BBGP, Theorem 3.9. -/
def IsPHarmonic {n : ℕ} (p : Exponent) (D : Set (Space n)) (_hD : IsOpen D)
    (u : Space n → ℝ) : Prop :=
  ContinuousOn u D ∧
    ∃ G : Space n → Space n,
      (∀ K : Set (Space n), IsCompact K → K ⊆ D →
        MemLp u p.q (volume.restrict K) ∧
          MemLp (fun x => HilbertVec.ofVec (G x)) p.q (volume.restrict K)) ∧
      FunctionSpaces.HasWeakGradientOn D u G ∧
      ∀ φ : Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ D →
        (∫ x in D, inner ℝ (Equation.pFlux p (HilbertVec.ofVec (G x)))
          (FunctionSpaces.smoothSpatialGradient φ x)) = 0

end PParabolic.Elliptic
