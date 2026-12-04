/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Cutoff.Product
public import PParabolic.Regularity.Entropy.Estimate.LocalGeometry
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser


/-! Strict interior domains for applying local energy up to source boundary radii. -/

@[expose] public section
noncomputable section
open Set
namespace Wiener.LocalEnergy.Moser

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorRadius (r R : ℝ) : ℝ := (r + 3 * R) / 4

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorBottom (a b : ℝ) : ℝ := (3 * a + b) / 4

private theorem cutoffInteriorRadius_lt {r R : ℝ} (hR : r < R) :
    PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorRadius r R < R := by
  dsimp [PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorRadius]
  linarith only [hR]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorRadius_pos {r R : ℝ} (hr : 0 ≤ r) (hR : r < R) :
    0 < PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorRadius r R := by
  dsimp [PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorRadius]
  linarith only [hr, hR]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.lt_cutoffInteriorBottom {a b : ℝ} (hab : a < b) :
    a < PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorBottom a b := by
  dsimp [PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorBottom]
  linarith only [hab]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorBottom_lt {a b : ℝ} (hab : a < b) :
    PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorBottom a b < b := by
  dsimp [PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorBottom]
  linarith only [hab]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.tsupport_spaceTimeCutoff_slice_interior {n : ℕ} {r R : ℝ}
    (hr : 0 ≤ r) (hR : r < R) (a b t : ℝ) :
    tsupport (fun x : PParabolic.Space n => PParabolic.Regularity.Internal.LocalEnergy.Moser.spaceTimeCutoff r R a b (x,t)) ⊆
      PParabolic.euclideanBall (PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorRadius r R) := by
  have hs : tsupport (fun x : PParabolic.Space n => PParabolic.Regularity.Internal.LocalEnergy.Moser.spaceTimeCutoff r R a b (x,t)) ⊆
      tsupport (PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff r R) := tsupport_mul_subset_left
  intro x hx
  have hmid := PParabolic.Regularity.Internal.LocalEnergy.Moser.tsupport_spatialCutoff_subset_midpoint hr hR (hs hx)
  change PParabolic.spatialLength x < PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorRadius r R
  change PParabolic.spatialLength x ≤ (r + R) / 2 at hmid
  dsimp [PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorRadius]
  linarith only [hmid, hR]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.closure_cutoffInteriorBall_subset {n : ℕ} {r R : ℝ} (hR : r < R) :
    closure (PParabolic.euclideanBall (n := n) (PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorRadius r R)) ⊆ PParabolic.euclideanBall R :=
  PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.closure_euclideanBall_subset (Wiener.LocalEnergy.Moser.cutoffInteriorRadius_lt hR)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.spaceTimeCutoff_bottom {n : ℕ} {r R a b : ℝ} (hab : a < b) (c : ℝ) :
    ∃ d : ℝ, PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorBottom a b < d ∧ ∀ x : PParabolic.Space n,
      ∀ t ∈ Ioo (PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorBottom a b) (min c d),
        PParabolic.Regularity.Internal.LocalEnergy.Moser.spaceTimeCutoff r R a b (x,t) = 0 := by
  refine ⟨(a + b) / 2, ?_, ?_⟩
  · dsimp [PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorBottom]
    linarith only [hab]
  · intro x t ht
    exact PParabolic.Regularity.Internal.LocalEnergy.Moser.spaceTimeCutoff_zero hab (ht.2.le.trans (min_le_right _ _))

end Wiener.LocalEnergy.Moser
