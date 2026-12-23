/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.Geometry.EuclideanBall
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Annular
end Wiener.LocalEnergy.Annular


/-! The fixed physical annuli and time intervals in sufficiency Step 3. -/

@[expose] public section
noncomputable section
open Set

namespace Wiener.LocalEnergy.Annular

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Annular.outerAnnulus (n : ℕ) : Set (PParabolic.Space n) :=
  {x | (19 / 16 : ℝ) < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < (29 / 16 : ℝ)}

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterAnnulus (n : ℕ) : Set (PParabolic.Space n) :=
  {x | (19 / 16 : ℝ) ≤ PParabolic.spatialLength x ∧ PParabolic.spatialLength x ≤ (29 / 16 : ℝ)}

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Annular.innerAnnulus (n : ℕ) : Set (PParabolic.Space n) :=
  {x | (3 / 2 : ℝ) < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < (7 / 4 : ℝ)}

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Annular.closedInnerAnnulus (n : ℕ) : Set (PParabolic.Space n) :=
  {x | (3 / 2 : ℝ) ≤ PParabolic.spatialLength x ∧ PParabolic.spatialLength x ≤ (7 / 4 : ℝ)}

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Annular.outerTime : Set ℝ := Ioo (-67 / 16) (-57 / 32)

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterTime : Set ℝ := Icc (-67 / 16) (-57 / 32)

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Annular.innerTime : Set ℝ := Ioo (-33 / 8) (-29 / 16)

def _root_.PParabolic.Regularity.Internal.LocalEnergy.Annular.closedInnerTime : Set ℝ := Icc (-33 / 8) (-29 / 16)

theorem _root_.PParabolic.Regularity.LocalEnergy.Annular.continuous_spatialLength (n : ℕ) : Continuous (PParabolic.spatialLength (n := n)) := by
  change Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x)
  simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
    (PParabolic.HilbertVec.ofVecL n).continuous.norm

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Annular.isOpen_outerAnnulus (n : ℕ) : IsOpen (PParabolic.Regularity.Internal.LocalEnergy.Annular.outerAnnulus n) :=
  isOpen_Ioo.preimage (PParabolic.Regularity.LocalEnergy.Annular.continuous_spatialLength n)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Annular.isCompact_closedOuterAnnulus (n : ℕ) : IsCompact (PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterAnnulus n) := by
  have hc : IsClosed (PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterAnnulus n) :=
    isClosed_Icc.preimage (PParabolic.Regularity.LocalEnergy.Annular.continuous_spatialLength n)
  have hb : Bornology.IsBounded (PParabolic.Regularity.Internal.LocalEnergy.Annular.closedOuterAnnulus n) :=
    (PParabolic.Analysis.isBounded_euclideanBall (n := n) 2).subset (fun x hx => by
      change PParabolic.spatialLength x < 2
      have h := hx.2
      linarith only [h])
  exact Metric.isCompact_of_isClosed_isBounded hc hb

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Annular.isCompact_closedInnerAnnulus (n : ℕ) : IsCompact (PParabolic.Regularity.Internal.LocalEnergy.Annular.closedInnerAnnulus n) := by
  apply (PParabolic.Regularity.Internal.LocalEnergy.Annular.isCompact_closedOuterAnnulus n).of_isClosed_subset
    (isClosed_Icc.preimage (PParabolic.Regularity.LocalEnergy.Annular.continuous_spatialLength n))
  intro x hx
  constructor <;> linarith only [hx.1, hx.2]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Annular.closedInnerAnnulus_subset_outerAnnulus (n : ℕ) :
    PParabolic.Regularity.Internal.LocalEnergy.Annular.closedInnerAnnulus n ⊆ PParabolic.Regularity.Internal.LocalEnergy.Annular.outerAnnulus n := by
  intro x hx
  constructor <;> linarith only [hx.1, hx.2]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Annular.closedInnerTime_subset_outerTime : PParabolic.Regularity.Internal.LocalEnergy.Annular.closedInnerTime ⊆ PParabolic.Regularity.Internal.LocalEnergy.Annular.outerTime := by
  intro t ht
  constructor <;> linarith only [ht.1, ht.2]

end Wiener.LocalEnergy.Annular
