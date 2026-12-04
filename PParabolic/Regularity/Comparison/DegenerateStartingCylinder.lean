/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Singular.Lower.PastRepresentative
import PParabolic.Regularity.Power.BallCaccioppoli
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Analysis.Geometry.ComparisonGeometry
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Comparison

theorem _root_.PParabolic.Regularity.Internal.Comparison.exists_degenerate_starting_cylinder {n : ℕ} (p : PParabolic.Exponent)
    (hp : 2 < p.val) (R0 b T F K cf M : ℝ)
    (hR0 : 0 < R0) (hF : 0 ≤ F) (hK : 0 < K) (hcf : 0 < cf)
    (hM : 0 ≤ M) (x : PParabolic.Space n) (hx : x ∈ PParabolic.euclideanBall R0)
    (t : ℝ) (ht : t ∈ Ioo b T)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) R0 ×ˢ Ioo b T), |u z| ≤ M) :
    ∃ R ω : ℝ, 0 < R ∧ 0 < ω ∧
      IsCompact (closure {y : PParabolic.Space n | PParabolic.spatialLength (y - x) < 8 * R}) ∧
      closure {y : PParabolic.Space n | PParabolic.spatialLength (y - x) < 8 * R} ⊆ PParabolic.euclideanBall R0 ∧
      F * R ^ p.val ≤ cf * ω ^ (p.val - 1) ∧ 2 * M ≤ ω ∧
      let H := K * ω ^ (2 - p.val) * R ^ p.val
      0 < H ∧ Icc (t - 2 * H) (t + H) ⊆ Ioo b T ∧
      ∀ e ∈ Icc t (t + H / 2),
        {y : PParabolic.Space n | PParabolic.spatialLength (y - x) < 8 * R} ×ˢ Ioo (e - H) e ⊆
          PParabolic.euclideanBall R0 ×ˢ Ioo b T ∧
        ∀ᵐ z ∂volume.restrict
            ({y : PParabolic.Space n | PParabolic.spatialLength (y - x) < 8 * R} ×ˢ Ioo (e - H) e),
          -(ω / 2) ≤ u z ∧ u z ≤ ω / 2 := by
  let ω := 2 * M + R0 + F + 1
  have hω : 0 < ω := by dsimp [ω]; linarith
  have hωM : 2 * M ≤ ω := by dsimp [ω]; linarith
  have hp0 : 0 < p.val := lt_trans (by norm_num) hp
  have hpow : (0 : ℝ) ^ p.val = 0 := Real.zero_rpow hp0.ne'
  let A := K * ω ^ (2 - p.val)
  have hA : 0 < A := mul_pos hK (Real.rpow_pos_of_pos hω _)
  have hforce : 0 < cf * ω ^ (p.val - 1) :=
    mul_pos hcf (Real.rpow_pos_of_pos hω _)
  have hcx : Continuous (fun y : PParabolic.Space n => PParabolic.spatialLength (y - x)) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, Function.comp_apply, Pi.sub_apply, id_eq, PParabolic.HilbertVec.ofVecL_apply] using
      ((PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)).norm
  have hlen : PParabolic.spatialLength x < R0 := hx
  have hspace : ∀ᶠ r : ℝ in 𝓝 0, 8 * r + PParabolic.spatialLength x < R0 :=
    (show Continuous (fun r : ℝ => 8 * r + PParabolic.spatialLength x) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hlen))
  have hc : Continuous (fun r : ℝ => r ^ p.val) := Real.continuous_rpow_const hp0.le
  have hf : ∀ᶠ r : ℝ in 𝓝 0, F * r ^ p.val < cf * ω ^ (p.val - 1) := by
    have he := (hc.const_mul F).continuousAt.eventually (gt_mem_nhds
      (show F * (0 : ℝ) ^ p.val < cf * ω ^ (p.val - 1) by simpa only [hpow, mul_zero] using hforce))
    simpa only [hpow, mul_zero] using he
  have htleft : ∀ᶠ r : ℝ in 𝓝 0, b < t - 2 * (A * r ^ p.val) := by
    have he := (show Continuous (fun r : ℝ => t - 2 * (A * r ^ p.val)) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (show b < t - 2 * (A * (0 : ℝ) ^ p.val) by simpa only [hpow, mul_zero, sub_zero] using ht.1))
    simpa only [hpow, mul_zero, sub_zero] using he
  have htright : ∀ᶠ r : ℝ in 𝓝 0, t + A * r ^ p.val < T := by
    have he := (show Continuous (fun r : ℝ => t + A * r ^ p.val) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (show t + A * (0 : ℝ) ^ p.val < T by simpa only [hpow, mul_zero, add_zero] using ht.2))
    simpa only [hpow, mul_zero, add_zero] using he
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp (hspace.and (hf.and (htleft.and htright)))
  let R := ε / 2
  have hR : 0 < R := half_pos hε
  have hRe : R ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hR]
    dsimp [R]
    linarith
  obtain ⟨hsp, hfo, htl, htr⟩ := he hRe
  have hcl : closure {y : PParabolic.Space n | PParabolic.spatialLength (y - x) < 8 * R} ⊆ PParabolic.euclideanBall R0 := by
    have hc' : closure {y : PParabolic.Space n | PParabolic.spatialLength (y - x) < 8 * R} ⊆
        {y | PParabolic.spatialLength (y - x) ≤ 8 * R} :=
      closure_minimal (fun y (hy : PParabolic.spatialLength (y - x) < 8 * R) => hy.le) (isClosed_le hcx continuous_const)
    intro y hy
    have htri : PParabolic.spatialLength y ≤ PParabolic.spatialLength (y - x) + PParabolic.spatialLength x := by
      simp only [PParabolic.Analysis.spatialLength_eq_norm]
      have hh := norm_add_le (PParabolic.HilbertVec.ofVecL n (y - x)) (PParabolic.HilbertVec.ofVecL n x)
      rw [← map_add, sub_add_cancel] at hh
      exact hh
    exact lt_of_le_of_lt (htri.trans (add_le_add (hc' hy) (le_refl (PParabolic.spatialLength x)))) hsp
  let H := A * R ^ p.val
  have hH : 0 < H := mul_pos hA (Real.rpow_pos_of_pos hR _)
  have hinterval : Icc (t - 2 * H) (t + H) ⊆ Ioo b T := by
    intro s hs
    exact ⟨lt_of_lt_of_le htl hs.1, lt_of_le_of_lt hs.2 htr⟩
  refine ⟨R, ω, hR, hω, PParabolic.Regularity.Internal.LocalEnergy.Power.isCompact_closure_spatialLength_ball x (8 * R),
    hcl, hfo.le, hωM, hH, hinterval, ?_⟩
  intro e he
  have hsub : {y : PParabolic.Space n | PParabolic.spatialLength (y - x) < 8 * R} ×ˢ Ioo (e - H) e ⊆
      PParabolic.euclideanBall R0 ×ˢ Ioo b T := by
    intro z hz
    refine ⟨hcl (subset_closure hz.1), hinterval ?_⟩
    constructor <;> dsimp [H] at * <;> linarith [hz.2.1, hz.2.2, he.1, he.2]
  refine ⟨hsub, ?_⟩
  have hbnd := ae_restrict_of_ae_restrict_of_subset hsub hu
  filter_upwards [hbnd] with z hz
  have hab := abs_le.mp hz
  constructor <;> linarith
end Wiener.Comparison
