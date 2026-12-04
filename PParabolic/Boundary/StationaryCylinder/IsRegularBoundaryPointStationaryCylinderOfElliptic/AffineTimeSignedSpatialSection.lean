/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import PParabolic.Elliptic.Dirichlet.StationaryLift

public import PParabolic.Elliptic.EllipticBoundaryCaps
public import PParabolic.Equation.Weak.Renormalized.SpatialDistribution

@[expose] public section
noncomputable section

namespace PParabolic.Internal.TierE

/-- Each time section of a
compact smooth cylinder test has a single chosen witness with its literal
value and physical gradient, and its support lies in the spatial projection
of the joint support. -/
theorem te_e2a_lift_section {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q)
    {a c : ℝ} (_hac : a < c)
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Set.Ioo a c)) :
    ∃ slice : ℝ → PParabolic.FunctionSpaces.W10pFunction D p.q,
      (∀ t x, (slice t).toFun x = φ.val (x, t)) ∧
      (∀ t x, PParabolic.HilbertVec.ofVec ((slice t).grad x) =
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x, t)) ∧
      ∀ t, tsupport ((slice t).toFun) ⊆ Prod.fst '' tsupport φ.val := @PParabolic.Elliptic.Internal.Comparison.exists_w10p_of_smooth_strip_test_section n p D hD hDb b a c _hac φ


end PParabolic.Internal.TierE
