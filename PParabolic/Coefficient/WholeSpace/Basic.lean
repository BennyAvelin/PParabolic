/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Capacity.Coefficient.Definitions

/-!
Defines `ambientCompactBalayage` as the lower-regularized reduction of a
constant-height indicator obstacle on a prescribed set.
The whole-space argument compares this quantity with centered-ball exhaustion
for compact obstacles.
-/

@[expose] public section

open Set

namespace PParabolic.Coefficient.Internal

/-- The whole-space lower regularization of the pointwise reduction of the height obstacle. -/
noncomputable def ambientCompactBalayage {n : ℕ} (p : Exponent) (A : StructureOperator n)
    (K : Set (Space n × ℝ)) (a : ℝ) : Space n × ℝ → EReal :=
  Analysis.Comparison.lowerRegularization univ
    (pointwiseReduction p A univ (K.indicator fun _ => a))

end PParabolic.Coefficient.Internal
