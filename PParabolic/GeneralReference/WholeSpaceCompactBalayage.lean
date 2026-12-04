/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Analysis.Geometry.ComparisonGeometry
public import PParabolic.Supersolutions.Classes

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set
open scoped BigOperators Topology

namespace PParabolic.GeneralReference

/-- The compact balayage on full spacetime in the singular Wiener range. -/
def wholeSpaceCompactBalayage {n : ℕ} (_hn : 2 ≤ n)
    (p : Exponent) (_hp : IsWienerExponent n p) (_hp₂ : p.val < 2)
    (K : Set (Space n × ℝ)) (_hK : IsCompact K) (a : ℝ) (_ha : 0 < a)
    (z : Space n × ℝ) : EReal :=
  Analysis.Comparison.lowerRegularization univ
    (Supersolutions.Comparison.pointwiseReduction p univ (K.indicator fun _ => a)) z

end PParabolic.GeneralReference
