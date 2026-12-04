/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Supersolutions.Classes
import PParabolic.Obstacle.Resolutivity.Dirichlet.ContinuousDirichletBoxUnion
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Perron
end Wiener.Resolutivity.Perron

public section
noncomputable section

open Set Wiener Wiener.LocalEnergy.Weak
open scoped Topology

namespace Wiener.Resolutivity.Perron

/-- The continuous Dirichlet interface on the Perron block, obtained by
composition with the Dirichlet-block theorem. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Perron.dd6_continuous_dirichlet_interface
    {n N : ℕ} (_hn : 1 ≤ n) (p : PParabolic.Exponent)
    (lo hi : Fin N → PParabolic.Space n)
    (_hbox : ∀ j i, lo j i < hi j i)
    (_hfaces : ∀ i, Function.Injective (fun q : Fin N × Bool =>
      if q.2 then hi q.1 i else lo q.1 i))
    (a b : ℝ) (_hab : a < b) :
      let D : Set (PParabolic.Space n) :=
        ⋃ j : Fin N, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
      let P : Set (PParabolic.Space n × ℝ) :=
        (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b)
      let K : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a b
      let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a b
      ∀ f : PParabolic.Space n × ℝ → ℝ, ContinuousOn f P →
        (∃ u : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn u K ∧ PParabolic.IsWeakSolution p U u ∧
          (∀ z ∈ P, u z = f z) ∧
          (∀ v : PParabolic.Space n × ℝ → ℝ, ContinuousOn v K →
            PParabolic.IsWeakSolution p U v → (∀ z ∈ P, v z = f z) →
            ∀ z ∈ K, u z = v z)) ∧
        (∀ g : PParabolic.Space n × ℝ → ℝ, ContinuousOn g P →
          (∀ z ∈ P, f z ≤ g z) →
          ∀ u v : PParabolic.Space n × ℝ → ℝ,
            (ContinuousOn u K ∧ PParabolic.IsWeakSolution p U u ∧
              (∀ z ∈ P, u z = f z)) →
            (ContinuousOn v K ∧ PParabolic.IsWeakSolution p U v ∧
              (∀ z ∈ P, v z = g z)) →
            ∀ z ∈ K, u z ≤ v z) := by
  classical
  dsimp only
  intro f hcont
  let D : Set (PParabolic.Space n) :=
    ⋃ j : Fin N, PParabolic.Analysis.Comparison.spatialBox (lo j) (hi j)
  let P : Set (PParabolic.Space n × ℝ) :=
    (closure D ×ˢ ({a} : Set ℝ)) ∪ (frontier D ×ˢ Icc a b)
  let K : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a b
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a b
  have hInterface :=
    PParabolic.Obstacle.Internal.Legacy.Resolutivity.Dirichlet.existsUnique_continuous_dirichlet_box_union
      _hn p lo hi _hbox _hfaces D (by rfl) a b _hab
  have hfSub : Continuous (fun z : {z : PParabolic.Space n × ℝ // z ∈ P} => f z.val) := by
    change Continuous (P.domRestrict f)
    exact hcont.domRestrict
  rcases hInterface.1 (fun z : {z : PParabolic.Space n × ℝ // z ∈ P} => f z.val) hfSub with
    ⟨uF, huFC, huFW, huFB, huFU⟩
  have huUnique : ∀ v : PParabolic.Space n × ℝ → ℝ, ContinuousOn v K →
      PParabolic.IsWeakSolution p U v → (∀ z ∈ P, v z = f z) →
      ∀ z ∈ K, uF z = v z := by
    intro v hvC hvW hvB z hz
    exact (huFU v hvC hvW (fun z hz => hvB z hz) z hz).symm
  refine ⟨?_, ?_⟩
  · refine ⟨uF, huFC, huFW, huFB, ?_⟩
    intro v hvC hvW hvB z hz
    exact huUnique v hvC hvW hvB z hz
  · intro g hg hfg u v hu hv
    have hgSub : Continuous (fun z : {z : PParabolic.Space n × ℝ // z ∈ P} => g z.val) := by
      change Continuous (P.domRestrict g)
      exact hg.domRestrict
    have hfgSub : ∀ z : {z : PParabolic.Space n × ℝ // z ∈ P}, f z.val ≤ g z.val :=
      fun z => hfg z.val z.property
    rcases hInterface.1 (fun z : {z : PParabolic.Space n × ℝ // z ∈ P} => g z.val) hgSub with
      ⟨uG, huGC, huGW, huGB, huGU⟩
    rcases hInterface.2 (fun z : {z : PParabolic.Space n × ℝ // z ∈ P} => f z.val)
        (fun z : {z : PParabolic.Space n × ℝ // z ∈ P} => g z.val) hfSub hgSub hfgSub with
      ⟨uF', uG', ⟨huF'C, huF'W, huF'B⟩, ⟨huG'C, huG'W, huG'B⟩, hOrder⟩
    have hF'Eq : ∀ z ∈ K, uF' z = uF z := by
      intro z hz
      exact huFU uF' huF'C huF'W (fun z hz => huF'B z hz) z hz
    have hG'Eq : ∀ z ∈ K, uG' z = uG z := by
      intro z hz
      exact huGU uG' huG'C huG'W (fun z hz => huG'B z hz) z hz
    have huEq : ∀ z ∈ K, u z = uF z := by
      intro z hz
      exact huFU u hu.1 hu.2.1 (fun z hz => hu.2.2 z hz) z hz
    have hvEq : ∀ z ∈ K, v z = uG z := by
      intro z hz
      exact huGU v hv.1 hv.2.1 (fun z hz => hv.2.2 z hz) z hz
    intro z hz
    calc
      u z = uF z := huEq z hz
      _ = uF' z := (hF'Eq z hz).symm
      _ ≤ uG' z := hOrder z hz
      _ = uG z := hG'Eq z hz
      _ = v z := (hvEq z hz).symm

end Wiener.Resolutivity.Perron
end
