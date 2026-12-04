/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.LocalCylinder
import PParabolic.Supersolutions.Majorants
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
namespace Wiener.Resolutivity.Dirichlet
open Set MeasureTheory Wiener
open scoped ENNReal

/-- The coordinate cube `K_r(x)`. -/
@[expose] def _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube {n : ℕ} (x : PParabolic.Space n) (r : ℝ) : Set (PParabolic.Space n) :=
  PParabolic.Analysis.Comparison.spatialBox (fun i => x i-r) (fun i => x i+r)

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube_iff {n : ℕ} (x y : PParabolic.Space n) (r : ℝ) :
    y ∈ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r ↔ ∀ i, |y i-x i| < r := by
  change (∀ i, x i-r < y i ∧ y i < x i+r) ↔ _
  simp only [abs_lt]
  constructor
  · intro h i
    have ⟨hlo,hhi⟩ := h i
    constructor <;> linarith
  · intro h i
    have ⟨hlo,hhi⟩ := h i
    constructor <;> linarith

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.volume_cube {n : ℕ} (x : PParabolic.Space n) {r : ℝ} (hr : 0 < r) :
    volume (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r) = ENNReal.ofReal ((2*r)^n) := by
  have hpi : PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r = Set.univ.pi (fun i : Fin n => Ioo (x i-r) (x i+r)) := by
    ext y
    simp [PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube, PParabolic.Analysis.Comparison.spatialBox, Set.mem_pi]
  rw [hpi, volume_pi_pi]
  simp only [Real.volume_Ioo, show ∀ i : Fin n, x i+r-(x i-r)=2*r by intro i; ring,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (ENNReal.ofReal_pow (by positivity : 0 ≤ 2*r) n).symm
end Wiener.Resolutivity.Dirichlet
