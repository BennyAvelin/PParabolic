/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Comparison estimates for the source data. -/
module
public import PParabolic.Perron.Perron.EnvelopeOrderAndFiniteness
import PParabolic.Perron.Perron.LowerPerronInterior
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument

public section
noncomputable section
open Set Wiener Wiener.PotentialTheory Wiener.LocalEnergy.Weak
open scoped Topology
namespace Wiener.Resolutivity.Argument

local syntax "RN214fD9bOutput[" term "," term "," term "," term "]" : term
local macro_rules
  | `(RN214fD9bOutput[$_n,$p,$U,$f]) => `(
      (∀ z ∈ $U,
        _root_.PParabolic.lowerPerronEnvelope $p $U $f z ≠ ⊥ ∧
        _root_.PParabolic.lowerPerronEnvelope $p $U $f z ≠ ⊤) ∧
      _root_.PParabolic.IsPParabolic $p $U
        (fun z => (_root_.PParabolic.lowerPerronEnvelope $p $U $f z).toReal) ∧
      ∀ z ∈ $U,
        (((_root_.PParabolic.lowerPerronEnvelope $p $U $f z).toReal : ℝ) : EReal) =
          _root_.PParabolic.lowerPerronEnvelope $p $U $f z
    )

/-- For a nonempty bounded open set and continuous boundary data, the lower Perron envelope is
finite, defines a continuous weak solution in the set, and agrees with its real-valued
representative. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.apply_D9b_to_source_boundary {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hUne : U.Nonempty) (hU : IsOpen U)
    (hUbdd : Bornology.IsBounded U)
    (F : PParabolic.Space n × ℝ → ℝ) (hFcont : ContinuousOn F (closure U)) :
    let f : C(frontier U, ℝ) :=
      ⟨fun ζ => F ζ.1, continuousOn_iff_continuous_domRestrict.mp
        (hFcont.mono frontier_subset_closure)⟩
    RN214fD9bOutput[n,p,U,f] := by
  intro f
  exact PParabolic.Perron.Internal.PotentialTheory.lower_perron_interior_full_range_source
    hn p U hUne hU hUbdd f

end Wiener.Resolutivity.Argument
