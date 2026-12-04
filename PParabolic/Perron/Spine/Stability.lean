/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Perron.EnvelopeOrderAndFiniteness
import PParabolic.Perron.Perron.EnvelopeDatumMonotonicity
import PParabolic.Perron.Perron.EnvelopeTranslation
import PParabolic.Perron.Perron.UniformEnvelopeStability
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory

public section
noncomputable section

namespace Wiener.PotentialTheory

open Set Wiener

/-- Both Perron envelopes contract in the uniform norm of the boundary data,
with full-range stability. -/
theorem _root_.PParabolic.Perron.Internal.PotentialTheory.perron_both_envelopes_uniform_stability {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘne : Θ.Nonempty) (hΘopen : IsOpen Θ)
    (hΘbdd : Bornology.IsBounded Θ) (f g : C(frontier Θ, ℝ)) :
    (∀ f₁ f₂ : C(frontier Θ, ℝ),
      (∀ ζ : frontier Θ, f₁ ζ ≤ f₂ ζ) →
      ∀ z : PParabolic.Space n × ℝ,
        PParabolic.upperPerronEnvelope p Θ f₁ z ≤ PParabolic.upperPerronEnvelope p Θ f₂ z ∧
        PParabolic.lowerPerronEnvelope p Θ f₁ z ≤ PParabolic.lowerPerronEnvelope p Θ f₂ z) ∧
    (∀ f₁ : C(frontier Θ, ℝ), ∀ c : ℝ, ∀ z : PParabolic.Space n × ℝ,
      PParabolic.upperPerronEnvelope p Θ (f₁ + ContinuousMap.const (frontier Θ) c) z =
        PParabolic.upperPerronEnvelope p Θ f₁ z + (c : EReal) ∧
      PParabolic.lowerPerronEnvelope p Θ (f₁ + ContinuousMap.const (frontier Θ) c) z =
        PParabolic.lowerPerronEnvelope p Θ f₁ z + (c : EReal)) ∧
    (∀ z ∈ Θ,
      PParabolic.upperPerronEnvelope p Θ f z ≠ ⊥ ∧ PParabolic.upperPerronEnvelope p Θ f z ≠ ⊤ ∧
      PParabolic.lowerPerronEnvelope p Θ f z ≠ ⊥ ∧ PParabolic.lowerPerronEnvelope p Θ f z ≠ ⊤) ∧
    (∀ z ∈ Θ,
      PParabolic.upperPerronEnvelope p Θ g z ≠ ⊥ ∧ PParabolic.upperPerronEnvelope p Θ g z ≠ ⊤ ∧
      PParabolic.lowerPerronEnvelope p Θ g z ≠ ⊥ ∧ PParabolic.lowerPerronEnvelope p Θ g z ≠ ⊤) ∧
    sSup (Set.range fun z : Θ =>
      |(PParabolic.upperPerronEnvelope p Θ f z).toReal -
        (PParabolic.upperPerronEnvelope p Θ g z).toReal|) ≤
      sSup (Set.range fun ζ : frontier Θ => |f ζ - g ζ|) ∧
    sSup (Set.range fun z : Θ =>
      |(PParabolic.lowerPerronEnvelope p Θ f z).toReal -
        (PParabolic.lowerPerronEnvelope p Θ g z).toReal|) ≤
      sSup (Set.range fun ζ : frontier Θ => |f ζ - g ζ|) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f₁ f₂ hfg z
    simpa only [PParabolic.upperPerronEnvelope, PParabolic.upperPerronClass,
      PParabolic.lowerPerronEnvelope, PParabolic.lowerPerronClass] using
      (PParabolic.Perron.Internal.PotentialTheory.perron_literal_monotonicity p Θ f₁ f₂ hfg z)
  · intro f₁ c z
    simpa only [PParabolic.upperPerronEnvelope, PParabolic.upperPerronClass,
      PParabolic.lowerPerronEnvelope, PParabolic.lowerPerronClass] using
      (PParabolic.Perron.Internal.PotentialTheory.perron_literal_add_constant p Θ f₁ c z)
  · exact PParabolic.Perron.Internal.PotentialTheory.perron_uniform_stability_full_range_source hn p Θ hΘne hΘopen hΘbdd f g

end Wiener.PotentialTheory
