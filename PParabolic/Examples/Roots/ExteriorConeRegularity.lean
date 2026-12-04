/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Perron
public import PParabolic.Capacity.IntrinsicCapacity
import PParabolic.Examples.Flat.Domains
import PParabolic.Examples.Flat.FlatDivergence
import PParabolic.Boundary.Necessity.IntrinsicWienerCriterion
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples
open Wiener Wiener.PotentialTheory Wiener.Sufficiency Wiener.Selection Filter
open scoped Topology

/-- An exterior circular cone at `0` with half-angle `α ∈ (0, π/2]` gives a
regular origin for `D × (-1,1)` in both exponent ranges. -/
theorem _root_.PParabolic.Examples.Internal.Legacy.Examples.exterior_cone_regular {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (hpn : 2 < p.val → p.val < n)
    (D : Set (PParabolic.Space n)) (hDo : IsOpen D) (hDb : Bornology.IsBounded D)
    (hD0 : (0 : PParabolic.Space n) ∈ frontier D)
    (e : PParabolic.Space n) (he : PParabolic.spatialLength e = 1) (α r₀ : ℝ) (hα : 0 < α) (hα2 : α ≤ Real.pi / 2)
    (hr₀ : 0 < r₀)
    (hcone : ∀ x : PParabolic.Space n, PParabolic.spatialLength x < r₀ →
      Real.cos α * PParabolic.spatialLength x ≤ ∑ i, x i * e i → x ∉ D) :
    let Θ : Set (PParabolic.Space n × ℝ) := {z | z.1 ∈ D ∧ -1 < z.2 ∧ z.2 < 1}
    IsOpen Θ ∧ Bornology.IsBounded Θ ∧ (0 : PParabolic.Space n × ℝ) ∈ frontier Θ ∧
      ∀ ζ : frontier Θ, (ζ : PParabolic.Space n × ℝ) = 0 → PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ζ := by
  dsimp only
  let Θ : Set (PParabolic.Space n × ℝ) := {z | z.1 ∈ D ∧ -1 < z.2 ∧ z.2 < 1}
  obtain ⟨hopen, hbounded, hzero⟩ := PParabolic.Examples.Internal.Examples.flat_cone_domain_basic D hDo hDb hD0
  have hpGeom :
      (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨
        (2 < p.val ∧ p.val < n) :=
    hp.elim Or.inl (fun h => Or.inr ⟨h, hpn h⟩)
  obtain ⟨L, Cstar, c₀, η, hL, hC, hLs, _hc, _hc1, _hη, _hη4,
      _hrec, happly⟩ :=
    PParabolic.Boundary.Internal.Legacy.Necessity.intrinsic_wiener_criterion hn p hp
  let T : PParabolic.IntrinsicData n p := ⟨Θ, L, Cstar, hopen, hbounded, hzero, hL, hC, hLs⟩
  have hdiv := PParabolic.Examples.Internal.Examples.flat_cone_divergence hn p hpGeom D hDo hDb hD0 e he α r₀
    hα hα2 hr₀ hcone T rfl
  have hdivall : ∀ a : ℝ, ∀ ha : 0 < a,
      PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha) := by
    intro a ha
    exact (hdiv a ha).2
  have hreg0 : PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ⟨0, hzero⟩ :=
    ((happly Θ hopen hbounded hzero).1).mpr hdivall
  refine ⟨hopen, hbounded, hzero, ?_⟩
  intro ζ hz
  have hζ : ζ = ⟨0, hzero⟩ := by
    apply Subtype.ext
    exact hz
  rw [hζ]
  exact hreg0

end Wiener.Examples
