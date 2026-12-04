/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

import PParabolic.Elliptic.Dirichlet.AffineSolutions

public import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.AffineLoadFunctional
public import PParabolic.Analysis.MinimizingSequence
public import PParabolic.Existence.Rothe.Variational.StepFunctional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped ContDiff Topology

namespace PParabolic.Internal.TierE

set_option linter.style.haveILetI false in
/-- For the fixed
affine functional on the actual Dirichlet space, produce one minimizer and
the affine `W1pFunction` witness associated with that same element. -/
theorem te_e2a_minimize {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (g : PParabolic.Space n → ℝ) (hg : ContDiff ℝ ∞ g) (f : ℝ) :
    ∃ a : Lp (PParabolic.HilbertVec n) p.q (volume.restrict D),
    ∃ Lf : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb →L[ℝ] ℝ,
    ∃ J : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb → ℝ,
      (∀ z, Lf z = f * ∫ x in D,
        PParabolic.FunctionSpaces.DirichletSpace.scalarLp z x) ∧
      (∀ z, J z =
        ‖a + PParabolic.FunctionSpaces.DirichletSpace.gradientLinearIsometry z‖ ^ p.val /
          p.val - Lf z) ∧
      (∀ᵐ x ∂volume.restrict D,
        a x = PParabolic.HilbertVec.ofVec
          (fun i => fderiv ℝ g x
            (PParabolic.FunctionSpaces.Internal.basisVec i))) ∧
      ∃ z : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb,
        (∀ w, J z ≤ J w) ∧
        ∃ b : PParabolic.FunctionSpaces.W1pFunction D p.q,
          PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b ∧
          b.toFun =ᵐ[volume.restrict D]
            (fun x => g x +
              PParabolic.FunctionSpaces.DirichletSpace.scalarLp z x) ∧
          (fun x => PParabolic.HilbertVec.ofVec (b.grad x)) =ᵐ[volume.restrict D]
            (fun x =>
              (a + PParabolic.FunctionSpaces.DirichletSpace.gradientLinearIsometry z) x) := @PParabolic.Elliptic.Internal.Comparison.exists_affine_dirichlet_minimizer n hn p hp hpn D hD hDb g hg f


end PParabolic.Internal.TierE

end
