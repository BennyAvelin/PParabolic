/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.IsPotentialRieszMeasure
public import PParabolic.GeneralReference.OfBall
public import PParabolic.GeneralReference.CapacitaryPotential

import PParabolic.GeneralReference.Obstacle.Balayage.BalayageOfBall.Proof
import PParabolic.GeneralReference.Capacity.CapacitaryPotentialCharacterization.Proof

/-! Finite ball Riesz measure compatibility construction. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.CapacitaryMeasureOfBall

/-- The old finite ball measure realizes the selected reference capacitary
potential on the literally identical finite cylinder, with the old balayage
as its ambient real representative. -/
theorem old_measure_riesz_adapter {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p) (d : PParabolic.CapacityDatum n) :
    PParabolic.GeneralReference.IsPotentialRieszMeasure p
      (PParabolic.GeneralReference.cylinder
        (PParabolic.GeneralReference.ofBall d).toReferenceCylinder)
      (fun z =>
        (PParabolic.GeneralReference.capacitaryPotential hn p hp
          (PParabolic.GeneralReference.ofBall d) z : EReal))
      (PParabolic.capacitaryMeasure hn p hp d) := by
  let Q := PParabolic.GeneralReference.cylinder
    (PParabolic.GeneralReference.ofBall d).toReferenceCylinder
  let u : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have hQopen : IsOpen Q := by
    change IsOpen
      (PParabolic.euclideanBall d.radius ×ˢ Set.Ioo d.bottom d.top)
    exact (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioo
  have hPotential :=
    (PParabolic.Internal.TierC.capacitaryPotential_characterization hn p hp
      (PParabolic.GeneralReference.ofBall d)
      (PParabolic.GeneralReference.capacitaryPotential hn p hp
        (PParabolic.GeneralReference.ofBall d))).2 rfl
  have hBalayage (z : Q) :
      PParabolic.GeneralReference.balayage p
          (PParabolic.GeneralReference.ofBall d).domain d.bottom
          (PParabolic.GeneralReference.compactObstacle
            (PParabolic.GeneralReference.ofBall d))
          ⟨z.val, z.property.1, z.property.2.1⟩ =
        PParabolic.balayage p d.radius d.bottom
          (PParabolic.Capacity.obstacle d) z.val := by
    exact PParabolic.Internal.TierC.balayage_ofBall p d
      ⟨z.val, z.property.1, z.property.2.1⟩
  have hIdent (z : Q) :
      ((PParabolic.GeneralReference.capacitaryPotential hn p hp
          (PParabolic.GeneralReference.ofBall d) z : ℝ) : EReal) =
        PParabolic.capacitaryPotential p d ⟨z.val, z.property⟩ := by
    calc
      _ = PParabolic.GeneralReference.balayage p
          (PParabolic.GeneralReference.ofBall d).domain d.bottom
          (PParabolic.GeneralReference.compactObstacle
            (PParabolic.GeneralReference.ofBall d))
          ⟨z.val, z.property.1, z.property.2.1⟩ := hPotential z
      _ = PParabolic.balayage p d.radius d.bottom
          (PParabolic.Capacity.obstacle d) z.val := hBalayage z
      _ = PParabolic.capacitaryPotential p d ⟨z.val, z.property⟩ := rfl
  have hchar :=
    PParabolic.Capacity.Internal.Sufficiency.compactReductionFiniteCylinderRieszMeasure_characterization
      hn p hp d
  dsimp only [PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure]
    at hchar
  rcases hchar with ⟨_, _, hCylinder, _, _, _, _⟩
  have hRiesz : PParabolic.IsRieszMeasure p Q u
      (PParabolic.capacitaryMeasure hn p hp d) := by
    exact hCylinder
  refine ⟨hQopen, ⟨u, ?_, hRiesz⟩⟩
  intro z
  have hfinite :
      PParabolic.capacitaryPotential p d ⟨z.val, z.property⟩ ≠ ⊤ := by
    rw [← hIdent z]
    exact EReal.coe_ne_top _
  have hfiniteBot :
      PParabolic.capacitaryPotential p d ⟨z.val, z.property⟩ ≠ ⊥ := by
    rw [← hIdent z]
    exact EReal.coe_ne_bot _
  calc
    ((u z.val : ℝ) : EReal) =
        (PParabolic.balayage p d.radius d.bottom
          (PParabolic.Capacity.obstacle d) z.val).toReal := rfl
    _ = PParabolic.capacitaryPotential p d ⟨z.val, z.property⟩ :=
      EReal.coe_toReal hfinite hfiniteBot
    _ = (PParabolic.GeneralReference.capacitaryPotential hn p hp
          (PParabolic.GeneralReference.ofBall d) z : ℝ) := (hIdent z).symm

end PParabolic.Internal.TierC.CapacitaryMeasureOfBall
