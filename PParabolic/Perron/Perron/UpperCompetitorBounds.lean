/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Perron.EnvelopeOrderAndFiniteness
import PParabolic.Perron.Perron.BoundedOpenComparison
import PParabolic.Perron.Perron.ConstantClassMembers
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory

public section
noncomputable section

open Filter Set Wiener Wiener.Comparison
open scoped Topology

namespace Wiener.PotentialTheory

/-- For the source datum, compare its constant lower member with each actual
upper Perron member by the full-range bounded-domain comparison theorem. -/
theorem _root_.PParabolic.Perron.Internal.PotentialTheory.upper_perron_competitor_lower_bound_source {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘne : Θ.Nonempty) (hΘopen : IsOpen Θ)
    (hΘbdd : Bornology.IsBounded Θ) (f : C(frontier Θ, ℝ)) :
    ∃ m : ℝ,
      (∃ ζ : frontier Θ, f ζ = m) ∧
      (∀ ζ : frontier Θ, m ≤ f ζ) ∧
      (fun _ : PParabolic.Space n × ℝ => (m : EReal)) ∈ PParabolic.lowerPerronClass p Θ f ∧
      ∀ v ∈ PParabolic.upperPerronClass p Θ f, ∀ z ∈ Θ, (m : EReal) ≤ v z := by
  classical
  obtain ⟨m, _M, hmat, hmle, _hMatt, _hMle, _hupperNonempty,
      _hlowerNonempty, _henvelopeBounds⟩ :=
    PParabolic.Perron.Internal.PotentialTheory.perron_order_finiteness_full_range_source hn p Θ hΘne hΘopen hΘbdd f
  obtain ⟨m₀, _M₀, hmat₀, hm₀le, _hMatt₀, _hM₀le, hconstantLower,
    _hconstantUpper⟩ :=
      PParabolic.Perron.Internal.PotentialTheory.perron_constant_class_members p Θ hΘne hΘopen hΘbdd f
  have hle : m ≤ m₀ := by
    rcases hmat₀ with ⟨ζ, hζ⟩
    rw [← hζ]
    exact hmle ζ
  have hge : m₀ ≤ m := by
    rcases hmat with ⟨ζ, hζ⟩
    rw [← hζ]
    exact hm₀le ζ
  have hmEq : m = m₀ := le_antisymm hle hge
  change (fun _ : PParabolic.Space n × ℝ => (m₀ : EReal)) ∈ PParabolic.lowerPerronClass p Θ f at hconstantLower
  have hconstantLowerM :
      (fun _ : PParabolic.Space n × ℝ => (m : EReal)) ∈ PParabolic.lowerPerronClass p Θ f := by
    simpa [hmEq] using hconstantLower
  refine ⟨m, hmat, hmle, hconstantLowerM, ?_⟩
  intro v hv z hz
  change PParabolic.IsSuperparabolic p Θ v ∧
      (∃ c : ℝ, ∀ z ∈ Θ, (c : EReal) ≤ v z) ∧
      ∀ ζ : frontier Θ,
        Filter.liminf (fun z : PParabolic.Space n × ℝ => v z)
          (𝓝[Θ] (ζ : PParabolic.Space n × ℝ)) ≥ (f ζ : EReal) at hv
  rcases hv with ⟨hvSuper, ⟨c, hc⟩, hvBoundary⟩
  change PParabolic.IsSubparabolic p Θ (fun _ : PParabolic.Space n × ℝ => (m : EReal)) ∧
      (∃ c₀ : ℝ, ∀ y ∈ Θ,
        (fun _ : PParabolic.Space n × ℝ => (m : EReal)) y ≤ (c₀ : EReal)) ∧
      ∀ ζ : frontier Θ,
        Filter.limsup (fun y : PParabolic.Space n × ℝ => (m : EReal))
          (𝓝[Θ] (ζ : PParabolic.Space n × ℝ)) ≤ (f ζ : EReal) at hconstantLowerM
  have hboundary : ∀ ζ : frontier Θ,
      Filter.limsup (fun y : PParabolic.Space n × ℝ => (m : EReal))
        (𝓝[Θ] (ζ : PParabolic.Space n × ℝ)) ≤
          Filter.liminf (fun y : PParabolic.Space n × ℝ => v y)
            (𝓝[Θ] (ζ : PParabolic.Space n × ℝ)) := by
    intro ζ
    exact (hconstantLowerM.2.2 ζ).trans (hvBoundary ζ)
  have hboundary' : ∀ ζ ∈ frontier Θ,
      Filter.limsup (fun y : PParabolic.Space n × ℝ => (m : EReal)) (𝓝[Θ] ζ) ≤
        Filter.liminf (fun y : PParabolic.Space n × ℝ => v y) (𝓝[Θ] ζ) := by
    intro ζ hζ
    exact hboundary ⟨ζ, hζ⟩
  exact PParabolic.Perron.Internal.Resolutivity.Perron.d1_comparison_on_bounded_open_set
    hn p Θ hΘopen hΘne hΘbdd v (fun _ : PParabolic.Space n × ℝ => (m : EReal))
    hvSuper hconstantLowerM.1 ⟨c, hc⟩ hconstantLowerM.2.1 hboundary' z hz

end Wiener.PotentialTheory
