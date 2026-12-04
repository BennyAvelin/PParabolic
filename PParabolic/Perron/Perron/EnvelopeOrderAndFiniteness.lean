/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Classes
import PParabolic.Perron.Perron.ConstantClassMembers
import PParabolic.Perron.Perron.BoundedOpenComparison
public import PParabolic.Perron.Perron
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory

public section
noncomputable section

namespace Wiener.PotentialTheory

open Filter Set Wiener Wiener.Comparison
open scoped Topology

/-- Full-range Perron order and finiteness, using the full-range
Perron comparison theorem on the same domain. -/
theorem _root_.PParabolic.Perron.Internal.PotentialTheory.perron_order_finiteness_full_range_source {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘne : Θ.Nonempty) (hΘopen : IsOpen Θ)
    (hΘbdd : Bornology.IsBounded Θ) (f : C(frontier Θ, ℝ)) :
    ∃ m M : ℝ,
      (∃ ζ : frontier Θ, f ζ = m) ∧ (∀ ζ : frontier Θ, m ≤ f ζ) ∧
      (∃ ζ : frontier Θ, f ζ = M) ∧ (∀ ζ : frontier Θ, f ζ ≤ M) ∧
      Nonempty (PParabolic.upperPerronClass p Θ f) ∧
      Nonempty (PParabolic.lowerPerronClass p Θ f) ∧
      ∀ z ∈ Θ,
        (m : EReal) ≤ PParabolic.lowerPerronEnvelope p Θ f z ∧
        PParabolic.lowerPerronEnvelope p Θ f z ≤ PParabolic.upperPerronEnvelope p Θ f z ∧
        PParabolic.upperPerronEnvelope p Θ f z ≤ (M : EReal) ∧
        PParabolic.lowerPerronEnvelope p Θ f z ≠ ⊥ ∧
        PParabolic.lowerPerronEnvelope p Θ f z ≠ ⊤ ∧
        PParabolic.upperPerronEnvelope p Θ f z ≠ ⊥ ∧
        PParabolic.upperPerronEnvelope p Θ f z ≠ ⊤ := by
  classical
  obtain ⟨m, M, hmat, hmle, hMatt, hMle, hmClass, hMClass⟩ :=
    PParabolic.Perron.Internal.PotentialTheory.perron_constant_class_members p Θ hΘne hΘopen hΘbdd f
  change (fun _ : PParabolic.Space n × ℝ => (m : EReal)) ∈ PParabolic.lowerPerronClass p Θ f at hmClass
  change (fun _ : PParabolic.Space n × ℝ => (M : EReal)) ∈ PParabolic.upperPerronClass p Θ f at hMClass
  have hcompare : ∀ v ∈ PParabolic.lowerPerronClass p Θ f,
      ∀ u ∈ PParabolic.upperPerronClass p Θ f, ∀ z ∈ Θ, v z ≤ u z := by
    intro v hv u hu z hz
    rcases hv with ⟨hvsub, ⟨cv, hcv⟩, hvb⟩
    rcases hu with ⟨husup, ⟨cu, hcu⟩, hub⟩
    have hboundary : ∀ ζ ∈ frontier Θ,
        Filter.limsup v (𝓝[Θ] ζ) ≤ Filter.liminf u (𝓝[Θ] ζ) := by
      intro ζ hζ
      let ζ' : frontier Θ := ⟨ζ, hζ⟩
      exact (hvb ζ').trans (hub ζ')
    exact PParabolic.Perron.Internal.Resolutivity.Perron.d1_comparison_on_bounded_open_set
      hn p Θ hΘopen hΘne hΘbdd u v husup hvsub ⟨cu, hcu⟩ ⟨cv, hcv⟩
      hboundary z hz
  have hbounds : ∀ z ∈ Θ,
      (m : EReal) ≤ PParabolic.lowerPerronEnvelope p Θ f z ∧
      PParabolic.lowerPerronEnvelope p Θ f z ≤ PParabolic.upperPerronEnvelope p Θ f z ∧
      PParabolic.upperPerronEnvelope p Θ f z ≤ (M : EReal) := by
    intro z hz
    have hlow : (m : EReal) ≤ PParabolic.lowerPerronEnvelope p Θ f z := by
      change (m : EReal) ≤ ⨆ v : PParabolic.lowerPerronClass p Θ f, v.1 z
      exact le_iSup (fun v : PParabolic.lowerPerronClass p Θ f => v.1 z)
        ⟨fun _ => (m : EReal), hmClass⟩
    have hmid : PParabolic.lowerPerronEnvelope p Θ f z ≤ PParabolic.upperPerronEnvelope p Θ f z := by
      change (⨆ v : PParabolic.lowerPerronClass p Θ f, v.1 z) ≤
        ⨅ u : PParabolic.upperPerronClass p Θ f, u.1 z
      apply iSup_le
      intro v
      apply le_iInf
      intro u
      exact hcompare v.1 v.2 u.1 u.2 z hz
    have hup : PParabolic.upperPerronEnvelope p Θ f z ≤ (M : EReal) := by
      change (⨅ u : PParabolic.upperPerronClass p Θ f, u.1 z) ≤ (M : EReal)
      exact iInf_le (fun u : PParabolic.upperPerronClass p Θ f => u.1 z)
        ⟨fun _ => (M : EReal), hMClass⟩
    exact ⟨hlow, hmid, hup⟩
  refine ⟨m, M, hmat, hmle, hMatt, hMle,
    ⟨fun _ => (M : EReal), hMClass⟩,
    ⟨fun _ => (m : EReal), hmClass⟩, ?_⟩
  intro z hz
  obtain ⟨hlow, hmid, hup⟩ := hbounds z hz
  have hlowBot : PParabolic.lowerPerronEnvelope p Θ f z ≠ ⊥ :=
    ne_of_gt ((EReal.bot_lt_coe m).trans_le hlow)
  have hlowTop : PParabolic.lowerPerronEnvelope p Θ f z ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top M) (hmid.trans hup)
  have hupBot : PParabolic.upperPerronEnvelope p Θ f z ≠ ⊥ :=
    ne_of_gt ((EReal.bot_lt_coe m).trans_le (hlow.trans hmid))
  have hupTop : PParabolic.upperPerronEnvelope p Θ f z ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top M) hup
  exact ⟨hlow, hmid, hup, hlowBot, hlowTop, hupBot, hupTop⟩

end Wiener.PotentialTheory
