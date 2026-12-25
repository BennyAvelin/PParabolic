/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.RotheSourceValidTime
public import PParabolic.Existence.Rothe.Legacy.RotheLpNemytskiiContinuity
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter
open scoped ENNReal Topology
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainVNormed PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainVSpace
attribute [local instance] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainDualNormed PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainDualSpace
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodGraphModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.V := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainVSpace d).toModule
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodGraphBounded {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    IsBoundedSMul ℝ d.V :=
  @NormedSpace.toIsBoundedSMul ℝ d.V inferInstance
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainVNormed d).toSeminormedAddCommGroup (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainVSpace d)
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodGraphDualModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ (StrongDual ℝ d.V) := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainDualSpace d).toModule
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodGraphDualBounded {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    IsBoundedSMul ℝ (StrongDual ℝ d.V) :=
  @NormedSpace.toIsBoundedSMul ℝ (StrongDual ℝ d.V) inferInstance
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainDualNormed d).toSeminormedAddCommGroup (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainDualSpace d)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodPrimalLpAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup (Lp d.V p.q (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeMeasure d)) :=
  @Lp.instNormedAddCommGroup (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RotheSourceGoodTime d) d.V inferInstance p.q
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeMeasure d) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainVNormed d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodPrimalLpSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ (Lp d.V p.q (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeMeasure d)) :=
  @Lp.instNormedSpace (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RotheSourceGoodTime d) d.V inferInstance p.q
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeMeasure d) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainVNormed d) ℝ inferInstance
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainVSpace d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDualLpAdd {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeMeasure d)) :=
  @Lp.instNormedAddCommGroup (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RotheSourceGoodTime d) (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeMeasure d) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainDualNormed d) ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDualLpSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeMeasure d)) :=
  @Lp.instNormedSpace (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RotheSourceGoodTime d) (StrongDual ℝ d.V) inferInstance p.dual.q
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeMeasure d) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainDualNormed d) ℝ inferInstance
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainDualSpace d) ⟨p.dual.q_one_lt.le⟩

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeB_memLp {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (u : Lp d.V p.q (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeMeasure d)) :
    MemLp (fun t => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeB d epsilon he t (u t))
      p.dual.q (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeMeasure d) := by
  let hG := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeB_growth n p d epsilon he
  let M : ℝ := Classical.choose hG
  have hM : 0 ≤ M := (Classical.choose_spec hG).1
  have hbound := (Classical.choose_spec hG).2
  have hconst : MemLp (fun _ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RotheSourceGoodTime d => M) p.dual.q
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeMeasure d) := memLp_const M
  have hcont : ∀ᵐ t ∂PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeMeasure d,
      Continuous (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeB d epsilon he t) :=
    ae_of_all _ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeB_continuous d epsilon he)
  have hmeas := PParabolic.Analysis.Internal.aestronglyMeas_nemytskii_of_aestronglyMeas_of_continuous_of_aestronglyMeas
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeB_measurable d epsilon he) hcont (Lp.memLp u).aestronglyMeasurable
  exact PParabolic.Analysis.Internal.memLp_nemytskii_of_growth_of_aestronglyMeasurable
    (zero_lt_one.trans_le p.q_one_lt.le) p.q_lt_top.ne p.dual.q_one_lt.le
    p.dual.q_lt_top.ne hconst hM hbound (Lp.memLp u) hmeas

/-- The source Nemytskii map on the full-measure validity-witnessed time domain. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeNemytskii {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) :
    Lp d.V p.q (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeMeasure d) →
      Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeMeasure d) :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheLpNemytskiiMap (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeB d epsilon he)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeB_memLp d epsilon he)

private theorem rotheSourceGoodTimeNemytskii_eq_landed {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeNemytskii d epsilon he =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheLpNemytskiiMap (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeB d epsilon he)
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeB_memLp d epsilon he) := rfl

/-- Source-time norm continuity follows from the Lp Nemytskii theorem. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeNemytskii_continuous {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) :
    Continuous (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeNemytskii d epsilon he) := by
  let hG := @PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeB_growth n p d epsilon he
  let M : ℝ := Classical.choose hG
  have hM : 0 ≤ M := (Classical.choose_spec hG).1
  have hbound := (Classical.choose_spec hG).2
  have hconst : MemLp (fun _ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RotheSourceGoodTime d => M) p.dual.q
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeMeasure d) := memLp_const M
  let a : Lp ℝ p.dual.q (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeMeasure d) :=
    hconst.toLp (fun _ => M)
  have ha : (a : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RotheSourceGoodTime d → ℝ) =ᵐ[PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeMeasure d]
      fun _ => M := hconst.coeFn_toLp
  have hb : ∀ᵐ t ∂PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeMeasure d, ∀ v : d.V,
      ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeB d epsilon he t v‖ ≤ |a t| +
        M * ‖v‖ ^ (p.q / p.dual.q).toReal := by
    filter_upwards [hbound, ha] with t ht hat
    intro v
    rw [hat]
    exact ht v
  exact @PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheLpNemytskiiMap_continuous
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.RotheSourceGoodTime d) d.V (StrongDual ℝ d.V) inferInstance
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainVNormed d) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainDualNormed d)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainVSpace d) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheGoodDomainDualSpace d)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeMeasure d) (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeFinite d)
    p.q p.dual.q ⟨p.q_one_lt.le⟩ ⟨p.dual.q_one_lt.le⟩
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeB d epsilon he)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeB_measurable d epsilon he)
    (ae_of_all _ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeB_continuous d epsilon he))
    p.q_one_lt.le p.q_lt_top.ne p.dual.q_one_lt.le p.dual.q_lt_top.ne
    a M hM hb (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.rotheSourceGoodTimeB_memLp d epsilon he)


end Wiener.Resolutivity.Obstacle
end
