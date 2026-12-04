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
public import PParabolic.GeneralReference.OfBall
public import PParabolic.GeneralReference.ContinuationPotential
public import PParabolic.GeneralReference.Continuation.ContinuationPotentialCharacterization
public import PParabolic.GeneralReference.Obstacle.Balayage.BalayageOfBall.Proof

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open PParabolic.GeneralReference

namespace PParabolic.Internal.TierC

/-- Identify the unique real continuation representative with the reduced continuation potential. -/
theorem continuationPotential_ofBall {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (d : PParabolic.CapacityDatum n)
    (z : continuation (ofBall d).domain d.bottom) :
    (continuationPotential hn p hp (ofBall d) z : EReal) =
      PParabolic.Capacity.reducedContinuation p d ⟨z.val, z.property⟩ := by
  let v : continuation (ofBall d).domain d.bottom → ℝ := fun w =>
    (PParabolic.Capacity.reducedContinuation p d ⟨w.val, w.property⟩).toReal
  have hbound (w : continuation (ofBall d).domain d.bottom) :
      0 ≤ PParabolic.Capacity.reducedContinuation p d ⟨w.val, w.property⟩ ∧
        PParabolic.Capacity.reducedContinuation p d ⟨w.val, w.property⟩ ≤ (d.height : EReal) :=
    (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).2.2.2.1
      ⟨w.val, w.property⟩
  have hreal (w : continuation (ofBall d).domain d.bottom) :
      (v w : EReal) = PParabolic.Capacity.reducedContinuation p d ⟨w.val, w.property⟩ := by
    change ((PParabolic.Capacity.reducedContinuation p d ⟨w.val, w.property⟩).toReal : EReal) = _
    apply EReal.coe_toReal
    · exact ne_top_of_le_ne_top (EReal.coe_ne_top d.height) (hbound w).2
    · exact ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hbound w).1)
  have hrep : ∀ w, (v w : EReal) =
      PParabolic.GeneralReference.balayage p (ofBall d).domain d.bottom
        (PParabolic.GeneralReference.compactObstacle (ofBall d)) w := by
    intro w
    calc
      (v w : EReal) = PParabolic.Capacity.reducedContinuation p d ⟨w.val, w.property⟩ := hreal w
      _ = PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) w.val := rfl
      _ = PParabolic.GeneralReference.balayage p (ofBall d).domain d.bottom
        (PParabolic.GeneralReference.compactObstacle (ofBall d)) w :=
        (PParabolic.Internal.TierC.balayage_ofBall p d w).symm
  have huniq :=
    (continuationPotential_characterization hn p hp (ofBall d) v).mp hrep
  have hz := congrFun huniq z
  calc
    (continuationPotential hn p hp (ofBall d) z : EReal) = (v z : EReal) :=
      congrArg (fun x : ℝ => (x : EReal)) hz.symm
    _ = PParabolic.Capacity.reducedContinuation p d ⟨z.val, z.property⟩ := hreal z

end PParabolic.Internal.TierC
