/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument

@[expose] public section
noncomputable section
open Wiener Wiener.Resolutivity.Obstacle MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Argument
private theorem c30_energy_sections_path
    {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.ShiftedObstacleData n p) (q : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d)
    (ψ : PParabolic.Perron.Internal.Resolutivity.Argument.SourceObstacle d) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (Cen Cst : ℝ)
    (hF : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F)
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) :
    PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F q ψ a) ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.sourcePathIdentity (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F q ψ a) := by
  let d' := PParabolic.Perron.Internal.Resolutivity.Argument.withObstacleAndForce d q ψ
  let g := PParabolic.Perron.Internal.Resolutivity.Argument.sourceGeometryOfData d'
  let data := PParabolic.Perron.Internal.Resolutivity.Argument.sourceDatumOfData d'
  have h := hF.1 g data a
  have hsections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientSections p g (F.limit g data a).G := h.1
  have hpath : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourcePathAgreement p g (F.limit g data a).u
      (F.limit g data a).U := h.2.1
  have hzero : (F.limit g data a).U (PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos) = 0 := h.2.2.1
  have htime : g.T = d.T := rfl
  have hspace : g.D = d.D := rfl
  have hv : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueSections d (F.valueMap g) := by
    constructor
    intro v
    exact F.valueSections g v
  have hg : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections d (F.limit g data a).G := by
    constructor
    intro v
    filter_upwards [hsections v] with t ht
    filter_upwards [ht] with x hx
    have hmap := @PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap_apply n p d (v.1 t)
    have hpoint := congrArg (fun f : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) => f x) hmap
    exact hx.trans hpoint.symm
  have hp : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathAgreement d (F.limit g data a).u
      (F.limit g data a).U := by
    constructor
    exact hpath
  change Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d
    ⟨F.valueMap g, (F.limit g data a).G⟩) ∧
      (Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathAgreement d (F.limit g data a).u
        (F.limit g data a).U) ∧
        (F.limit g data a).U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0)
  exact ⟨⟨⟨hv, hg⟩⟩, ⟨⟨hp⟩, hzero⟩⟩

/-- Apply the same physical correction family to the fixed negative data and backgrounds. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.negative_c12a_finite_identities
    {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.ShiftedObstacleData n p)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) :
    ∀ j m,
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.sourcePathIdentity (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).2 ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.sourcePathIdentity (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).2 := by
  intro j m
  have hfinite := Wiener.Resolutivity.Argument.c30_energy_sections_path p d c.q (c.ψ (ns m)) F Cen Cst h30.1
    (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j)
  have hlimit := Wiener.Resolutivity.Argument.c30_energy_sections_path p d c.q (c.ψ (ns m)) F Cen Cst h30.1
    (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H)
  simpa [PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt, hW] using
    And.intro hfinite.1 (And.intro hfinite.2 (And.intro hlimit.1 hlimit.2))

end Wiener.Resolutivity.Argument
end
