/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Capacity.API.ParabolicCapacity
public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.Supersolutions.API.RieszMeasureAndTruncation
public import PParabolic.FunctionSpaces.Sobolev.SobolevZero
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.GeneralReference.Capacity.CapacitaryPotentialCharacterization
public import PParabolic.GeneralReference.CapacitaryPotential
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Cylinder
public import PParabolic.GeneralReference.OfBall
public import PParabolic.GeneralReference.Obstacle.Balayage.BalayageOfBall.Proof

/-! Construction of `PParabolic.GeneralReference.capacitaryPotential_ofBall` for a centered ball. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff NNReal CompactlySupported

namespace PParabolic.Internal.TierC

/-- The characterization identifies the chosen real representative with the ball balayage once the finite-cylinder bounds make its real coercion exact. -/
theorem capacitaryPotential_ofBall {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : PParabolic.CapacityDatum n)
    (z : PParabolic.GeneralReference.cylinder
      (PParabolic.GeneralReference.ofBall d).toReferenceCylinder) :
    (PParabolic.GeneralReference.capacitaryPotential hn p hp
      (PParabolic.GeneralReference.ofBall d) z : EReal) =
      PParabolic.capacitaryPotential p d ⟨z.val, z.property⟩ := by
  let v : PParabolic.GeneralReference.cylinder
      (PParabolic.GeneralReference.ofBall d).toReferenceCylinder → ℝ :=
    fun w =>
      (PParabolic.capacitaryPotential p d
        ⟨w.val, by
          simpa only [PParabolic.GeneralReference.cylinder,
            PParabolic.GeneralReference.ofBall, PParabolic.Capacity.cylinder] using w.property⟩).toReal
  have hbounds := PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d
  have hrepresent : ∀ w, (v w : EReal) =
      PParabolic.GeneralReference.balayage p
        (PParabolic.GeneralReference.ofBall d).domain
        (PParabolic.GeneralReference.ofBall d).bottom
        (PParabolic.GeneralReference.compactObstacle
          (PParabolic.GeneralReference.ofBall d))
        ⟨w.val, w.property.1, w.property.2.1⟩ := by
    intro w
    have hwSpaceTime : w.val.1 ∈ PParabolic.euclideanBall d.radius ∧
        w.val.2 ∈ Ioo d.bottom d.top := by
      apply Set.mem_prod.mp
      simpa only [PParabolic.GeneralReference.cylinder,
        PParabolic.GeneralReference.ofBall, PParabolic.spaceTimeCylinder] using w.property
    have hwOld : w.val ∈ PParabolic.Capacity.cylinder d := by
      exact hwSpaceTime
    have hval := hbounds.2.2.2.2 ⟨w.val, hwOld⟩
    have htop : PParabolic.balayage p d.radius d.bottom
        (PParabolic.Capacity.obstacle d) w.val ≠ ⊤ := by
      simpa only [PParabolic.capacitaryPotential] using
        (ne_top_of_le_ne_top (EReal.coe_ne_top d.height) hval.2)
    have hbot : PParabolic.balayage p d.radius d.bottom
        (PParabolic.Capacity.obstacle d) w.val ≠ ⊥ := by
      simpa only [PParabolic.capacitaryPotential] using
        (ne_of_gt ((EReal.bot_lt_coe 0).trans_le hval.1))
    have hballEq := PParabolic.Internal.TierC.balayage_ofBall p d
      (⟨w.val, hwSpaceTime.1, hwSpaceTime.2.1⟩ :
        PParabolic.GeneralReference.continuation
          (PParabolic.GeneralReference.ofBall d).domain d.bottom)
    dsimp [v, PParabolic.capacitaryPotential]
    rw [EReal.coe_toReal htop hbot]
    simpa only [PParabolic.GeneralReference.ofBall,
      PParabolic.GeneralReference.compactObstacle,
      PParabolic.GeneralReference.cylinder, PParabolic.spaceTimeCylinder] using hballEq.symm
  have hv :=
    (PParabolic.GeneralReference.capacitaryPotential_characterization hn p hp
      (PParabolic.GeneralReference.ofBall d) v).1 hrepresent
  have hvz := congrFun hv z
  have hzOld : z.val ∈ PParabolic.Capacity.cylinder d := by
    have hzSpaceTime : z.val.1 ∈ PParabolic.euclideanBall d.radius ∧
        z.val.2 ∈ Ioo d.bottom d.top := by
      apply Set.mem_prod.mp
      simpa only [PParabolic.GeneralReference.cylinder,
        PParabolic.GeneralReference.ofBall, PParabolic.spaceTimeCylinder] using z.property
    exact hzSpaceTime
  have hzBounds := hbounds.2.2.2.2 ⟨z.val, hzOld⟩
  have hzTop : PParabolic.capacitaryPotential p d ⟨z.val, hzOld⟩ ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top d.height) hzBounds.2
  have hzBot : PParabolic.capacitaryPotential p d ⟨z.val, hzOld⟩ ≠ ⊥ :=
    ne_of_gt ((EReal.bot_lt_coe 0).trans_le hzBounds.1)
  change (PParabolic.capacitaryPotential p d ⟨z.val, hzOld⟩).toReal =
    PParabolic.GeneralReference.capacitaryPotential hn p hp
      (PParabolic.GeneralReference.ofBall d) z at hvz
  calc
    (PParabolic.GeneralReference.capacitaryPotential hn p hp
      (PParabolic.GeneralReference.ofBall d) z : EReal) =
        ((PParabolic.capacitaryPotential p d ⟨z.val, hzOld⟩).toReal : EReal) := by
          exact congrArg (fun x : ℝ => (x : EReal)) hvz.symm
    _ = PParabolic.capacitaryPotential p d ⟨z.val, z.property⟩ := by
      exact EReal.coe_toReal hzTop hzBot

end PParabolic.Internal.TierC
