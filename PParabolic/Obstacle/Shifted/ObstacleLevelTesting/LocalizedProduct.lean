/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ObstacleLevelTesting
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9CutGraphNAG {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9CutGraphNS {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD
/-- Joint representatives of a localized test are the same localized joint fields. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_localized_joint_field {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (F : d.X → Lp E p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (T : d.V →L[ℝ] Lp E p.q (PParabolic.FunctionSpaces.spatialMeasure d.D))
    (hF : ∀ (z : d.X), ∀ᵐ r ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      F z (x,r) = T (z.val r) x)
    (v w : d.X) (t : ℝ)
    (hcut : ∀ᵐ r ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      w.val r = if r ∈ Ioo 0 t then v.val r else 0) :
    ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      F w y = if y.2 ∈ Ioo 0 t then F v y else 0 := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let ν := PParabolic.FunctionSpaces.timeMeasure d.T
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hsec : ∀ᵐ r ∂ν, ∀ᵐ x ∂μ,
      F w (x,r) = if r ∈ Ioo 0 t then F v (x,r) else 0 := by
    filter_upwards [hcut,hF v,hF w] with r hcut' hfv hfw
    by_cases hr : r ∈ Ioo 0 t
    · have hV : w.val r = v.val r := by simpa only [if_pos hr] using hcut'
      have hmap := congrArg T hV
      have hmapAE := Lp.ext_iff.mp hmap
      filter_upwards [hfv,hfw,hmapAE] with x hv hw hmap'
      simp only [if_pos hr]
      exact hw.trans (hmap'.trans hv.symm)
    · have hV : w.val r = 0 := by simpa only [if_neg hr] using hcut'
      have hmap0 : T (w.val r) = 0 := by rw [hV]; exact map_zero T
      have hmapAE := Lp.ext_iff.mp hmap0
      have hzero := Lp.coeFn_zero E p.q μ
      filter_upwards [hfw,hmapAE,hzero] with x hw hmap' hz
      simp only [if_neg hr]
      exact hw.trans (hmap'.trans hz)
  have hI : MeasurableSet {y : PParabolic.Space n × ℝ | y.2 ∈ Ioo 0 t} :=
    measurableSet_preimage measurable_snd measurableSet_Ioo
  have hm : MeasurableSet {y : PParabolic.Space n × ℝ |
      F w y = if y.2 ∈ Ioo 0 t then F v y else 0} := by
    apply measurableSet_eq_fun (Lp.stronglyMeasurable (F w)).measurable
    exact Measurable.piecewise hI (Lp.stronglyMeasurable (F v)).measurable measurable_const
  exact (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr hsec)
end Wiener.Resolutivity.Obstacle
end
