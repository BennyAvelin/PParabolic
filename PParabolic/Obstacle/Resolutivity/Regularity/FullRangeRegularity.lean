/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- The full-range regularity theorem imports the fixed-top regularity result. -/
module
public import PParabolic.Regularity.Continuity.General.RegularityAssembly
import PParabolic.Regularity.Continuity.FixedTopFull
import PParabolic.Obstacle.Resolutivity.Regularity.LocalUniformStability
public import PParabolic.Obstacle.Penalty.ContinuousObstacleSource
public import PParabolic.Elliptic.EllipticBoundaryDecay.SingularClock
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Regularity
end Wiener.Resolutivity.Regularity

public section
noncomputable section

open Set MeasureTheory Filter
open Wiener.LocalEnergy.Weak
open Wiener.Resolutivity
open scoped Topology

namespace Wiener.Resolutivity.Regularity

private theorem continuousOn_eq_of_ae_eq_on_open {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {f g : PParabolic.Space n × ℝ → ℝ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hEq : f =ᵐ[volume.restrict U] g) : ∀ x ∈ U, f x = g x := by
  intro x hx
  by_contra hne
  have hneAbs : 0 < |f x-g x| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let d : ℝ := |f x-g x|/3
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨δf,hδf,hfclose⟩ := Metric.continuousAt_iff.mp
    (hf.continuousAt (hU.mem_nhds hx)) d hd
  obtain ⟨δg,hδg,hgclose⟩ := Metric.continuousAt_iff.mp
    (hg.continuousAt (hU.mem_nhds hx)) d hd
  let δ := min δf δg
  have hδ : 0 < δ := lt_min hδf hδg
  let S : Set (PParabolic.Space n × ℝ) := Metric.ball x δ ∩ U
  have hSopen : IsOpen S := Metric.isOpen_ball.inter hU
  have hSsubU : S ⊆ U := inter_subset_right
  have hnull : volume.restrict U {z | f z ≠ g z} = 0 := by
    have h0 := ae_iff.mp hEq
    simpa only [ne_eq, not_not] using h0
  have hSsubbad : S ⊆ {z | f z ≠ g z} := by
    intro z hz heq
    have hdist : dist z x < δ := Metric.mem_ball.mp hz.1
    have hclosef := hfclose (hdist.trans_le (min_le_left _ _))
    have hcloseg := hgclose (hdist.trans_le (min_le_right _ _))
    rw [Real.dist_eq] at hclosef hcloseg
    have hfx : |f x-f z| < d := by
      calc
        |f x-f z| = |f z-f x| := abs_sub_comm _ _
        _ = dist (f z) (f x) := by rw [Real.dist_eq]
        _ < d := hclosef
    have hgx : |g z-g x| < d := by
      calc
        |g z-g x| = dist (g z) (g x) := by rw [Real.dist_eq]
        _ < d := hcloseg
    have hdecomp : f x-g x = (f x-f z)+(g z-g x) := by rw [heq]; ring
    have htriangle : |f x-g x| ≤ |f x-f z|+|g z-g x| := by
      rw [hdecomp]
      exact abs_add_le _ _
    have hlt : |f x-g x| < d+d := lt_of_le_of_lt htriangle (add_lt_add hfx hgx)
    dsimp [d] at hlt
    linarith
  have hzero : volume S = 0 := by
    apply le_antisymm
    · calc
        volume S = volume.restrict U S := by
          rw [Measure.restrict_apply hSopen.measurableSet]
          rw [Set.inter_eq_left.mpr hSsubU]
        _ ≤ volume.restrict U {z | f z ≠ g z} := measure_mono hSsubbad
        _ = 0 := hnull
    · positivity
  exact hSopen.measure_ne_zero volume
    ⟨x,Metric.mem_ball_self hδ,hx⟩ hzero

/-- Full-range homogeneous regularity together with the local representative
and uniqueness clauses for arbitrary locally bounded source solutions. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Regularity.boundedHomogeneousRegularity_full_range {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) :
    PParabolic.Regularity.Internal.LocalEnergy.Weak.boundedHomogeneousRegularity n p ∧
    (∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ u : PParabolic.Space n × ℝ → ℝ, PParabolic.IsWeakSolution p U u →
      (∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ z ∂volume.restrict E, |u z| ≤ M) →
      ∃ v : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn v U ∧ v =ᵐ[volume.restrict U] u ∧ PParabolic.IsPParabolic p U v) ∧
    (∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ u v w : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn v U → v =ᵐ[volume.restrict U] u →
        ContinuousOn w U → w =ᵐ[volume.restrict U] u →
        ∀ x ∈ U, v x = w x) ∧
    (∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (v : ℕ → PParabolic.Space n × ℝ → ℝ) (f : PParabolic.Space n × ℝ → ℝ),
        (∀ j, PParabolic.IsPParabolic p U (v j)) →
        (∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
          TendstoUniformlyOn v f atTop E) →
        PParabolic.IsPParabolic p U f ∧
        ∃ (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
          (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (v j) (G j)) ∧
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U f H ∧
          ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
            Tendsto (fun j => eLpNorm (fun z => G j z-H z) p.q
              (volume.restrict K)) atTop (𝓝 0)) := by
  have hfix : PParabolic.Regularity.Internal.LocalEnergy.Weak.fixedTopIntervals n p := PParabolic.Regularity.Internal.Resolutivity.Regularity.fixedTopIntervals_full_range hn p
  have hreg : PParabolic.Regularity.Internal.LocalEnergy.Weak.boundedHomogeneousRegularity n p :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.boundedHomogeneousRegularity_of_fixedTopIntervals_general hn p hfix
  refine ⟨hreg, ?_⟩
  refine ⟨?_, ?_⟩
  · intro U hU u hu hLocalBound
    obtain ⟨vSeq, f, φ, hSeq, _hStrict, hf, hUniform⟩ :=
      hreg.2.2.1 U hU (fun _ : ℕ => u) (fun _ => hu) (by
        intro E hE hEU
        obtain ⟨M, hM0, hM⟩ := hLocalBound E hE hEU
        exact ⟨M, hM0, fun _ => hM⟩)
    have hSeqUnique (j : ℕ) : ∀ x ∈ U, vSeq j x = vSeq 0 x := by
      apply Wiener.Resolutivity.Regularity.continuousOn_eq_of_ae_eq_on_open hU
      · exact (hSeq j).2.1
      · exact (hSeq 0).2.1
      · exact (hSeq j).1.trans (hSeq 0).1.symm
    have hPointLimit (x : PParabolic.Space n × ℝ) (hx : x ∈ U) :
        Tendsto (fun j => vSeq (φ j) x) atTop (𝓝 (f x)) := by
      have hlim := hUniform {x} isCompact_singleton
        (Set.singleton_subset_iff.mpr hx)
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hev := (Metric.tendstoUniformlyOn_iff.mp hlim) ε hε
      filter_upwards [hev] with j hj
      simpa only [dist_comm] using hj x (by simp)
    have hfPoint (x : PParabolic.Space n × ℝ) (hx : x ∈ U) : f x = vSeq 0 x := by
      have hconst : Tendsto (fun _ : ℕ => vSeq 0 x) atTop (𝓝 (vSeq 0 x)) :=
        tendsto_const_nhds
      have hlimconst : Tendsto (fun _ : ℕ => vSeq 0 x) atTop (𝓝 (f x)) := by
        apply (hPointLimit x hx).congr'
        filter_upwards [] with j
        exact hSeqUnique (φ j) x hx
      exact tendsto_nhds_unique hlimconst hconst
    have hfAE : f =ᵐ[volume.restrict U] u := by
      filter_upwards [ae_restrict_mem hU.measurableSet, (hSeq 0).1] with x hx h0
      exact (hfPoint x hx).trans h0
    exact ⟨f, hf.1, hfAE, hf⟩
  · refine ⟨?_, ?_⟩
    · intro U hU u v w hv hV hw hW
      exact Wiener.Resolutivity.Regularity.continuousOn_eq_of_ae_eq_on_open hU hv hw (hV.trans hW.symm)
    · intro U hU v f hv hlim
      exact PParabolic.Obstacle.Internal.Resolutivity.dr10_stability_from_dr101 hn p U hU v f hv hlim

end Wiener.Resolutivity.Regularity
