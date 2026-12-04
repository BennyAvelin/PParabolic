/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingDifference
import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
import PParabolic.Equation.Weak.Basic.Profiles
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Argument
open Wiener Wiener.Resolutivity.Obstacle MeasureTheory Filter Set
open scoped ENNReal Topology
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology

private theorem source_value_path_sections {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d) (hs : PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections u) (hp : PParabolic.Perron.Internal.Resolutivity.Argument.sourcePathIdentity u) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ ht : t ∈ Ioo 0 d.T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
        PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u (x,t) = u.path (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t,ht⟩) x := by
  have hsec := hs.some.value_sections.holds u.value
  have hinc := PParabolic.FunctionSpaces.Internal.sourceTimeInclusion_ae p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T u.value
  have hpath := hp.1.some.holds
  filter_upwards [hsec,hinc,hpath] with t htsec htinc htpath
  intro ht
  have htpath' : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolTimeInclusion d u.value t =
      u.path (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t,ht⟩) := by
    simpa only [dif_pos ht] using htpath
  have hident : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (u.value.1 t) = u.path (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t,ht⟩) := htinc.symm.trans htpath'
  filter_upwards [htsec,PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_graph_value_eq_pValue p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u.value.1 t)] with x hx hval
  exact hx.trans (hval.symm.trans (congrArg (fun v : PParabolic.FunctionSpaces.ValueLp d.D => v x) hident))

/-- The product L2 value norm is controlled by a bound for the same H paths. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.source_pair_l2_of_path_bound {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (u v : PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d) (hsu : PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections u) (hsv : PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections v)
    (hpu : PParabolic.Perron.Internal.Resolutivity.Argument.sourcePathIdentity u) (hpv : PParabolic.Perron.Internal.Resolutivity.Argument.sourcePathIdentity v)
    (hfinite : MemLp (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue v z)
      2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (S : ℝ) (hS : 0 ≤ S)
    (hbound : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T, ‖u.path t - v.path t‖ ≤ S) :
    (eLpNorm (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue v z)
      2 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ≤
        S * (PParabolic.FunctionSpaces.timeMeasure d.T).real Set.univ ^ (1 / (2 : ℝ)) := by
  let pairTimeFinite : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let pairSpaceFinite : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let r : PParabolic.Exponent := ⟨2,by norm_num⟩
  have hrq : r.q = 2 := by norm_num [PParabolic.Exponent.q,r]
  have hfq : MemLp (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue v z)
      r.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by rw [hrq]; exact hfinite
  let f := hfq.toLp (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue v z)
  obtain ⟨g,hg⟩ := PParabolic.FunctionSpaces.Internal.exists_iteratedLp_sections (μ := PParabolic.FunctionSpaces.spatialMeasure d.D)
    (ν := PParabolic.FunctionSpaces.timeMeasure d.T) (E := ℝ) r f
  have hfp := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hfq.coeFn_toLp
  have hgnorm : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ‖g t‖ ≤ S := by
    filter_upwards [hg,hfp,Wiener.Resolutivity.Argument.source_value_path_sections d u hsu hpu,
      Wiener.Resolutivity.Argument.source_value_path_sections d v hsv hpv,ae_restrict_mem measurableSet_Ioo]
      with t hgt hft hut hvt ht
    have heq : (g t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
        (fun x => (u.path (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t,ht⟩) -
          v.path (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t,ht⟩)) x) := by
      filter_upwards [hgt,hft,hut ht,hvt ht,Lp.coeFn_sub
        (u.path (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t,ht⟩))
        (v.path (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t,ht⟩))] with x hx hf hu hv hsub
      rw [hsub,Pi.sub_apply]
      exact hx.trans (hf.trans (congrArg₂ (fun a b : ℝ => a - b) hu hv))
    calc
      ‖g t‖ = (eLpNorm (g t) r.q (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal := Lp.norm_def _
      _ = (eLpNorm (u.path (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t,ht⟩) -
          v.path (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t,ht⟩)) 2 (PParabolic.FunctionSpaces.spatialMeasure d.D)).toReal := by
        rw [eLpNorm_congr_ae heq,hrq]
      _ = ‖u.path (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t,ht⟩) -
          v.path (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t,ht⟩)‖ := (Lp.norm_def _).symm
      _ ≤ S := hbound _
  have hnorm : ‖g‖ ≤ S * (PParabolic.FunctionSpaces.timeMeasure d.T).real Set.univ ^ (1 / (2 : ℝ)) := by
    let c := (Lp.const r.q (PParabolic.FunctionSpaces.timeMeasure d.T)) S
    have hn : ‖g‖ ≤ ‖c‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [hgnorm,Lp.coeFn_const r.q (PParabolic.FunctionSpaces.timeMeasure d.T) S] with t ht hc
      change c t = S at hc
      rw [hc,Real.norm_of_nonneg hS]
      exact ht
    have hc := Lp.norm_const' r.q (PParabolic.FunctionSpaces.timeMeasure d.T) S r.q_ne_zero r.q_lt_top.ne
    rw [PParabolic.Exponent.q_toReal] at hc
    change ‖c‖ = ‖S‖ * (PParabolic.FunctionSpaces.timeMeasure d.T).real Set.univ ^ (1 / (2 : ℝ)) at hc
    rw [Real.norm_of_nonneg hS] at hc
    exact hn.trans hc.le
  have heqnorm : ‖g‖ = ‖f‖ := PParabolic.FunctionSpaces.Internal.norm_eq_of_lp_sections r f g hg
  rw [heqnorm] at hnorm
  change ‖hfq.toLp (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue u z - PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue v z)‖ ≤ _ at hnorm
  rw [Lp.norm_toLp,hrq] at hnorm
  exact hnorm
end Wiener.Resolutivity.Argument
end
