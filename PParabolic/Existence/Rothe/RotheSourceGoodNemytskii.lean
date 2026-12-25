/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Rothe.RotheSourceValidTime
public import PParabolic.Existence.Rothe.Legacy.RotheLpNemytskiiContinuity
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Existence
end Wiener.Existence
namespace Wiener.Existence.Rothe
end Wiener.Existence.Rothe


/-! The source Nemytskii operator on the full-measure valid-time domain. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology Wiener.Existence.Rothe

namespace Wiener.Existence.Rothe

open Wiener.Resolutivity.Obstacle

attribute [local instance] PParabolic.Existence.Internal.Existence.Rothe.rotheGoodDomainVNormed PParabolic.Existence.Internal.Existence.Rothe.rotheGoodDomainVSpace
attribute [local instance] PParabolic.Existence.Internal.Existence.Rothe.rotheGoodDomainDualNormed PParabolic.Existence.Internal.Existence.Rothe.rotheGoodDomainDualSpace

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheGoodNemytskiiGraphModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ d.V := (PParabolic.Existence.Internal.Existence.Rothe.rotheGoodDomainVSpace d).toModule
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheGoodNemytskiiGraphBounded {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    IsBoundedSMul ℝ d.V :=
  @NormedSpace.toIsBoundedSMul ℝ d.V inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.rotheGoodDomainVNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Existence.Rothe.rotheGoodDomainVSpace d)
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheGoodNemytskiiGraphDualModule {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : Module ℝ (StrongDual ℝ d.V) :=
  (PParabolic.Existence.Internal.Existence.Rothe.rotheGoodDomainDualSpace d).toModule
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheGoodNemytskiiGraphDualBounded {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) : IsBoundedSMul ℝ (StrongDual ℝ d.V) := by
  letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.rotheGoodDomainDualNormed d
  letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.rotheGoodDomainDualSpace d
  exact @NormedSpace.toIsBoundedSMul ℝ (StrongDual ℝ d.V) inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.rotheGoodDomainDualNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Existence.Rothe.rotheGoodDomainDualSpace d)

local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheGoodNemytskiiPrimalLpAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    NormedAddCommGroup (Lp d.V p.q (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d)) :=
  @Lp.instNormedAddCommGroup (PParabolic.Existence.Internal.Existence.Rothe.RotheSourceGoodTime d) d.V inferInstance p.q
    (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d) (PParabolic.Existence.Internal.Existence.Rothe.rotheGoodDomainVNormed d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheGoodNemytskiiPrimalLpSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    NormedSpace ℝ (Lp d.V p.q (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d)) :=
  @Lp.instNormedSpace (PParabolic.Existence.Internal.Existence.Rothe.RotheSourceGoodTime d) d.V inferInstance p.q
    (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d) (PParabolic.Existence.Internal.Existence.Rothe.rotheGoodDomainVNormed d) ℝ inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.rotheGoodDomainVSpace d) ⟨p.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheGoodNemytskiiDualLpAdd {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    NormedAddCommGroup
      (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d)) :=
  letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.rotheGoodDomainDualNormed d
  @Lp.instNormedAddCommGroup (PParabolic.Existence.Internal.Existence.Rothe.RotheSourceGoodTime d) (StrongDual ℝ d.V) inferInstance
    p.dual.q (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d) (PParabolic.Existence.Internal.Existence.Rothe.rotheGoodDomainDualNormed d)
    ⟨p.dual.q_one_lt.le⟩
local instance _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheGoodNemytskiiDualLpSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) :
    NormedSpace ℝ
      (Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d)) :=
  letI : NormedAddCommGroup (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.rotheGoodDomainDualNormed d
  letI : NormedSpace ℝ (StrongDual ℝ d.V) := PParabolic.Existence.Internal.Existence.Rothe.rotheGoodDomainDualSpace d
  @Lp.instNormedSpace (PParabolic.Existence.Internal.Existence.Rothe.RotheSourceGoodTime d) (StrongDual ℝ d.V) inferInstance
    p.dual.q (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d) (PParabolic.Existence.Internal.Existence.Rothe.rotheGoodDomainDualNormed d)
    ℝ inferInstance (PParabolic.Existence.Internal.Existence.Rothe.rotheGoodDomainDualSpace d) ⟨p.dual.q_one_lt.le⟩

theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeB_memLp {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (u : Lp d.V p.q (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d)) :
    MemLp (fun t => PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeB d epsilon he t (u t))
      p.dual.q (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d) := by
  let hG := @PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeB_growth n p d epsilon he
  let M : ℝ := Classical.choose hG
  have hM : 0 ≤ M := (Classical.choose_spec hG).1
  have hbound := (Classical.choose_spec hG).2
  letI : IsFiniteMeasure (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d) :=
    PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeFinite d
  have hconst : MemLp (fun _ : PParabolic.Existence.Internal.Existence.Rothe.RotheSourceGoodTime d => M) p.dual.q
      (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d) := memLp_const M
  have hcont : ∀ᵐ t ∂PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d,
      Continuous (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeB d epsilon he t) :=
    ae_of_all _ (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeB_continuous d epsilon he)
  have hmeas := PParabolic.Analysis.Internal.aestronglyMeas_nemytskii_of_aestronglyMeas_of_continuous_of_aestronglyMeas
    (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeB_measurable d epsilon he) hcont (Lp.memLp u).aestronglyMeasurable
  exact PParabolic.Analysis.Internal.memLp_nemytskii_of_growth_of_aestronglyMeasurable
    (zero_lt_one.trans_le p.q_one_lt.le) p.q_lt_top.ne p.dual.q_one_lt.le
    p.dual.q_lt_top.ne hconst hM hbound (Lp.memLp u) hmeas

/-- The source Nemytskii map on the validity-witnessed full-measure time domain. -/
def _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeNemytskii {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) :
    Lp d.V p.q (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d) →
      Lp (StrongDual ℝ d.V) p.dual.q (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d) :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheLpNemytskiiMap
    (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeB d epsilon he)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeB_memLp d epsilon he)

/-- The source-time Nemytskii map is norm-continuous on the validity-witnessed time domain. -/
theorem _root_.PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeNemytskii_continuous {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.RotheData n p) (epsilon : ℝ) (he : 0 < epsilon) :
    Continuous (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeNemytskii d epsilon he) := by
  let hG := @PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeB_growth n p d epsilon he
  let M : ℝ := Classical.choose hG
  have hM : 0 ≤ M := (Classical.choose_spec hG).1
  have hbound := (Classical.choose_spec hG).2
  letI : IsFiniteMeasure (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d) :=
    PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeFinite d
  have hconst : MemLp (fun _ : PParabolic.Existence.Internal.Existence.Rothe.RotheSourceGoodTime d => M) p.dual.q
      (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d) := memLp_const M
  let a : Lp ℝ p.dual.q (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d) :=
    hconst.toLp (fun _ => M)
  have ha : (a : PParabolic.Existence.Internal.Existence.Rothe.RotheSourceGoodTime d → ℝ) =ᵐ[PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d]
      fun _ => M := hconst.coeFn_toLp
  have hb : ∀ᵐ t ∂PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d, ∀ v : d.V,
      ‖PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeB d epsilon he t v‖ ≤ |a t| +
        M * ‖v‖ ^ (p.q / p.dual.q).toReal := by
    filter_upwards [hbound, ha] with t ht hat
    intro v
    rw [hat]
    exact ht v
  exact @PParabolic.Existence.Internal.Resolutivity.Obstacle.rotheLpNemytskiiMap_continuous
    (PParabolic.Existence.Internal.Existence.Rothe.RotheSourceGoodTime d) d.V (StrongDual ℝ d.V) inferInstance
    (PParabolic.Existence.Internal.Existence.Rothe.rotheGoodDomainVNormed d) (PParabolic.Existence.Internal.Existence.Rothe.rotheGoodDomainDualNormed d)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheGoodDomainVSpace d) (PParabolic.Existence.Internal.Existence.Rothe.rotheGoodDomainDualSpace d)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeMeasure d) (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeFinite d)
    p.q p.dual.q ⟨p.q_one_lt.le⟩ ⟨p.dual.q_one_lt.le⟩
    (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeB d epsilon he)
    (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeB_measurable d epsilon he)
    (ae_of_all _ (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeB_continuous d epsilon he))
    p.q_one_lt.le p.q_lt_top.ne p.dual.q_one_lt.le p.dual.q_lt_top.ne
    a M hM hb (PParabolic.Existence.Internal.Existence.Rothe.rotheSourceGoodTimeB_memLp d epsilon he)

end Wiener.Existence.Rothe
end
