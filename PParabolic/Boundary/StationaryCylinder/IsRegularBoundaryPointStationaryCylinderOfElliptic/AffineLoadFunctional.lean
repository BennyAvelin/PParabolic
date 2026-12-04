/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

import PParabolic.Elliptic.Dirichlet.AffineSolutions

public import PParabolic.Elliptic.EllipticBoundaryCaps
public import PParabolic.Analysis.ConjugateExponent
public import Mathlib.MeasureTheory.Function.Holder

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped ContDiff

namespace PParabolic.Internal.TierE

set_option linter.style.haveILetI false in
/-- On the actual
Dirichlet space, fix the physical gradient lift of `g`, the library gradient
isometry, and the continuous scalar load `f ∫_D v`. The returned data are the affine power functional and the matching affine `W1pFunction` value and physical gradient for each Dirichlet element. -/
theorem te_e2a_functional {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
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
          (fun i => fderiv ℝ g x (PParabolic.FunctionSpaces.Internal.basisVec i))) ∧
      (∀ z : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb,
        ∃ b : PParabolic.FunctionSpaces.W1pFunction D p.q,
          PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b ∧
          b.toFun =ᵐ[volume.restrict D]
            (fun x => g x + PParabolic.FunctionSpaces.DirichletSpace.scalarLp z x) ∧
          (fun x => PParabolic.HilbertVec.ofVec (b.grad x)) =ᵐ[volume.restrict D]
            (fun x => (a +
              PParabolic.FunctionSpaces.DirichletSpace.gradientLinearIsometry z) x)) := @PParabolic.Elliptic.Internal.Comparison.exists_affine_dirichlet_functional n hn p D hD hDb g hg f


end PParabolic.Internal.TierE

end
