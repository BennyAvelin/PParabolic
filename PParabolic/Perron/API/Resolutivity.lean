/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.Vocabulary
public import PParabolic.Perron.Resolutivity

/-! Perron resolutivity on bounded open sets in positive spatial dimension. -/

@[expose] public section

open Set

namespace PParabolic

/-- Every continuous boundary datum on a nonempty bounded open set is resolutive. -/
theorem isResolutive {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (Θ : Set (Space n × ℝ)) (hne : Θ.Nonempty) (hΘ : IsOpen Θ)
    (hb : Bornology.IsBounded Θ) (f : C(frontier Θ, ℝ)) :
    IsResolutive p Θ f := by
  simpa only [IsResolutive] using
    (Perron.Internal.Legacy.PotentialTheory.perron_resolutivity hn p Θ hne hΘ hb f)

end PParabolic
