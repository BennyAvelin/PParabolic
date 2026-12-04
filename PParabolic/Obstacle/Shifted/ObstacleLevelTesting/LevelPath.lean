/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
import PParabolic.Obstacle.Shifted.ObstacleLevelTesting.DifferenceReps
public import PParabolic.Analysis.PositivePartEnergy
import PParabolic.FunctionSpaces.ParabolicSobolev.SourceGraph
import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergy
import Mathlib.Tactic
import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle
private theorem c9_traceSection {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)] (k : ℝ) (z v : PParabolic.MixedGraph p hD)
    (hv : (v.val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => max (z.val.snd x - k) 0)) :
    PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v = Lp.posPart
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z - PParabolic.Analysis.Internal.Analysis.constantThreshold (μ := PParabolic.FunctionSpaces.spatialMeasure D) k) := by
  apply Lp.ext
  let c : PParabolic.FunctionSpaces.ValueLp D := PParabolic.Analysis.Internal.Analysis.constantThreshold k
  have hprop := v.property
  have hp := Lp.coeFn_posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z - c)
  have hs := Lp.coeFn_sub (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z) c
  have hc : (c : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => k) :=
    PParabolic.Analysis.Internal.Analysis.coeFn_constantThreshold (μ := PParabolic.FunctionSpaces.spatialMeasure D) k
  filter_upwards [hv,hprop,hp,hs,hc] with x hx hxp hpx hsx hcx
  change v.val.snd x = (Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z - c)) x
  calc
    _ = v.val.fst.val.fst x := hxp.symm
    _ = max (z.val.snd x - k) 0 := hx
    _ = max ((PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z - c) x) 0 := by rw [hsx]; simp only [Pi.sub_apply,hcx]; rfl
    _ = (Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD z - c)) x := hpx.symm
private theorem c9_composePaths {α H : Type*} [MeasurableSpace α] (μ : Measure α)
    (a b c d e : α → H) (F : H → H)
    (h1 : a =ᵐ[μ] b) (h2 : b =ᵐ[μ] c) (h3 : ∀ᵐ x ∂μ, c x = F (d x))
    (h4 : d =ᵐ[μ] e) : a =ᵐ[μ] (fun x => F (e x)) := by
  filter_upwards [h1,h2,h3,h4] with x hx hy hz hw
  rw [hx,hy,hz,hw]
/-- The fixed continuous test representative is the level-positive part at every endpoint. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_level_path_identified {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (z v : d.X) (k : ℝ) (Z V : ℝ → d.H)
    (hZ : ContinuousOn Z (Icc 0 d.T)) (hV : ContinuousOn V (Icc 0 d.T))
    (hZae : Z =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T z : ℝ → d.H))
    (hVae : V =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T v : ℝ → d.H))
    (hv : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      (v.val t).val.fst.val.fst x = max ((z.val t).val.snd x - k) 0) :
    letI : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
      isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
    ∀ t, 0 ≤ t → t ≤ d.T →
      V t = Lp.posPart (Z t - PParabolic.Analysis.Internal.Analysis.constantThreshold (μ := PParabolic.FunctionSpaces.spatialMeasure d.D) k) := by
  let hD : IsOpen d.D := PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let c : d.H := PParabolic.Analysis.Internal.Analysis.constantThreshold (μ := PParabolic.FunctionSpaces.spatialMeasure d.D) k
  have hvsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (v.val t) =
        Lp.posPart (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z.val t) - c) :=
    hv.mono (fun t ht => Wiener.Resolutivity.Obstacle.c9_traceSection p hD k (z.val t) (v.val t) ht)
  have hvtime := PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_ae p hD d.T v
  have hztime := PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_ae p hD d.T z
  have hall : V =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T] (fun t => Lp.posPart (Z t - c)) :=
    @Wiener.Resolutivity.Obstacle.c9_composePaths ℝ d.H _ (PParabolic.FunctionSpaces.timeMeasure d.T) V
      (PParabolic.FunctionSpaces.Internal.sourceTimeInclusion p hD d.T v) (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (v.val t))
      (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (z.val t)) Z (fun a => Lp.posPart (a-c))
      hVae hvtime hvsec (Filter.EventuallyEq.trans hztime.symm hZae.symm)
  have hlevel : ContinuousOn (fun t => Lp.posPart (Z t - c)) (Icc 0 d.T) :=
    Lp.continuous_posPart.comp_continuousOn (hZ.sub continuousOn_const)
  let VP : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,d.H) := ⟨fun t => V t.val, hV.domRestrict⟩
  let LP : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,d.H) := ⟨fun t => Lp.posPart (Z t.val-c), hlevel.domRestrict⟩
  have htime := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_ae_time_of_real hall
  have hpaths : VP = LP := PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq d.T_pos VP LP htime
  intro t ht0 htT
  have h := congrArg (fun P : C(PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T,d.H) => P ⟨t,ht0,htT⟩) hpaths
  exact h
end Wiener.Resolutivity.Obstacle
end
