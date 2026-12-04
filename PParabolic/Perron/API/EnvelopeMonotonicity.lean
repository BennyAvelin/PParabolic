/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Perron.Perron.EnvelopeDatumMonotonicity

/-! Monotonicity of the upper and lower Perron envelopes in the boundary datum. -/

@[expose] public section

open Set

namespace PParabolic

/-- Increasing the boundary datum increases the upper Perron envelope. -/
theorem upperPerronEnvelope_mono {n : ℕ} (p : Exponent) (U : Set (Space n × ℝ))
    (f g : C(frontier U, ℝ)) (hfg : ∀ ζ, f ζ ≤ g ζ) (z : Space n × ℝ) :
    upperPerronEnvelope p U f z ≤ upperPerronEnvelope p U g z :=
  (Perron.Internal.PotentialTheory.perron_literal_monotonicity p U f g hfg z).1

/-- Increasing the boundary datum increases the lower Perron envelope. -/
theorem lowerPerronEnvelope_mono {n : ℕ} (p : Exponent) (U : Set (Space n × ℝ))
    (f g : C(frontier U, ℝ)) (hfg : ∀ ζ, f ζ ≤ g ζ) (z : Space n × ℝ) :
    lowerPerronEnvelope p U f z ≤ lowerPerronEnvelope p U g z :=
  (Perron.Internal.PotentialTheory.perron_literal_monotonicity p U f g hfg z).2

end PParabolic
