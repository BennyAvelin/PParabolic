/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Elliptic.UpperPerronClass

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace PParabolic.Elliptic

/-- Elliptic boundary regularity by attainment of every continuous real datum
by the upper Perron solution.

Source (manuscript, `sec:g-rough-sec`) and
(manuscript, `prop:g-rough-divergence`), using the regularity definition in
Kilpeläinen–Malý, §5.3 (p. 157). -/
noncomputable def IsRegularBoundaryPoint {n : ℕ} (p : Exponent) (D : Set (Space n))
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (x : frontier D) : Prop :=
  ∀ f : ContinuousMap (frontier D) ℝ,
    Tendsto
      (fun y : Space n => ⨅ v : upperPerronClass p D hD hDb (fun z => (f z : EReal)), v.val y)
      (𝓝[D] (x : Space n)) (𝓝 (f x : EReal))

end PParabolic.Elliptic
