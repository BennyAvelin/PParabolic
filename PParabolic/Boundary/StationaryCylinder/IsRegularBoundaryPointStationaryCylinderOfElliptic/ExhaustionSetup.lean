/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import PParabolic.Analysis.Geometry.ComparisonGeometry
public import PParabolic.Elliptic.Dirichlet.AffineLoad
public import PParabolic.Elliptic.Explicit.SquaredRadialDatum
public import PParabolic.Elliptic.IsPHarmonic

import PParabolic.Elliptic.Dirichlet.AffineSolutions
import PParabolic.Boundary.StationaryCylinder.IsRegularBoundaryPointStationaryCylinderOfElliptic.ComponentGluing

/-! Setup of finite harmonic stages for the stationary-cylinder boundary proof. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set
open MeasureTheory
open scoped Topology

namespace PParabolic.Internal.TierE.IsRegularBoundaryPointStationaryCylinderOfElliptic

/-- The fixed
finite-box stage of the owned exhaustion. -/
def stageDomain {n : ℕ} (N : ℕ → ℕ)
    (lo hi : (m : ℕ) → Fin (N m) → PParabolic.Space n) (m : ℕ) :
    Set (PParabolic.Space n) :=
  ⋃ j, PParabolic.Analysis.Comparison.spatialBox (lo m j) (hi m j)

/-- On the one
fixed exhaustion, choose one sequence of
zero-load affine witnesses, their continuous representatives and their
global extensions by the squared datum outside the corresponding stages. -/
theorem exists_squared_datum_harmonic_stages {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    (D : Set (PParabolic.Space n)) (hDb : Bornology.IsBounded D)
    (N : ℕ → ℕ)
    (lo hi : (m : ℕ) → Fin (N m) → PParabolic.Space n)
    (M : ℕ → ℕ) (C : (m : ℕ) → Fin (M m) → Set (PParabolic.Space n))
    (hclosure : ∀ m,
      closure (stageDomain N lo hi m) ⊆ D)
    (hcomponents : ∀ m,
      stageDomain N lo hi m = ⋃ k, C m k ∧
        (∀ k, (C m k).Nonempty ∧ IsOpen (C m k) ∧
          Bornology.IsBounded (C m k) ∧ IsConnected (C m k) ∧
          PParabolic.Analysis.HasLipschitzBoundary (C m k)) ∧
        Pairwise (fun k l =>
          Disjoint (closure (C m k)) (closure (C m l)))) :
    ∃ (hopen : ∀ m, IsOpen (stageDomain N lo hi m))
      (b : (m : ℕ) →
        PParabolic.FunctionSpaces.W1pFunction (stageDomain N lo hi m) p.q)
      (h : (m : ℕ) → PParabolic.Space n → ℝ)
      (hExt : (m : ℕ) → PParabolic.Space n → ℝ),
      (∀ m, PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p
        (stageDomain N lo hi m) (PParabolic.Elliptic.squaredRadialDatum (n := n)) 0 (b m)) ∧
      (∀ m,
        h m =ᵐ[volume.restrict (stageDomain N lo hi m)]
          (b m).toFun ∧
        ContinuousOn (h m) (closure (stageDomain N lo hi m)) ∧
        (∀ x ∈ frontier (stageDomain N lo hi m),
          h m x = PParabolic.Elliptic.squaredRadialDatum x) ∧
        PParabolic.Elliptic.IsPHarmonic p
          (stageDomain N lo hi m)
          (hopen m) (h m)) ∧
      (∀ m x, x ∈ stageDomain N lo hi m → hExt m x = h m x) ∧
      (∀ m x, x ∉ stageDomain N lo hi m →
        hExt m x = PParabolic.Elliptic.squaredRadialDatum x) := by
  classical
  have hopen : ∀ m, IsOpen (stageDomain N lo hi m) := by
    intro m
    rw [(hcomponents m).1]
    exact isOpen_iUnion fun k => ((hcomponents m).2.1 k).2.1
  have hbounded : ∀ m, Bornology.IsBounded (stageDomain N lo hi m) := by
    intro m
    exact hDb.subset (subset_trans subset_closure (hclosure m))
  have hstage : ∀ m,
      ∃ b : PParabolic.FunctionSpaces.W1pFunction
          (stageDomain N lo hi m) p.q,
        ∃ h : PParabolic.Space n → ℝ,
          PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p
            (stageDomain N lo hi m)
            (PParabolic.Elliptic.squaredRadialDatum (n := n)) 0 b ∧
          h =ᵐ[volume.restrict (stageDomain N lo hi m)] b.toFun ∧
          ContinuousOn h (closure (stageDomain N lo hi m)) ∧
          (∀ x ∈ frontier (stageDomain N lo hi m),
            h x = PParabolic.Elliptic.squaredRadialDatum x) := by
    intro m
    exact (hcomponents m).1.symm ▸
      (PParabolic.Internal.TierE.IsRegularBoundaryPointStationaryCylinderOfElliptic.exists_glued_squared_datum_harmonic
        hn p hp hpn (C m)
        (fun k => ((hcomponents m).2.1 k).2.1)
        (fun k => ((hcomponents m).2.1 k).2.2.1)
        (fun k => ((hcomponents m).2.1 k).2.2.2.1)
        (fun k => ((hcomponents m).2.1 k).2.2.2.2)
        ((hcomponents m).2.2))
  choose b h hb hrep hcont hfrontier using hstage
  have hph : ∀ m,
      PParabolic.Elliptic.IsPHarmonic p
        (stageDomain N lo hi m) (hopen m) (h m) := by
    intro m
    exact (PParabolic.Elliptic.Internal.Comparison.is_p_harmonic_add_const_of_affine_zero_load
      p (hopen m) (hbounded m) (PParabolic.Elliptic.squaredRadialDatum (n := n))
      (b m) (hb m) (h m) ((hcont m).mono subset_closure) (hrep m)).1
  let hExt : (m : ℕ) → PParabolic.Space n → ℝ := fun m x =>
    if x ∈ stageDomain N lo hi m then h m x
    else PParabolic.Elliptic.squaredRadialDatum x
  refine ⟨hopen, b, h, hExt, hb, ?_, ?_⟩
  · intro m
    exact ⟨hrep m, hcont m, hfrontier m, hph m⟩
  · constructor
    · intro m x hx
      simp [hExt, hx]
    · intro m x hx
      simp [hExt, hx]

end PParabolic.Internal.TierE.IsRegularBoundaryPointStationaryCylinderOfElliptic

end
