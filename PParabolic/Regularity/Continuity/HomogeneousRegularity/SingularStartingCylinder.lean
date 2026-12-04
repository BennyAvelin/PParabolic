/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.SingularIteration
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.Predicate
import Mathlib.Tactic
public section
noncomputable section
open Set MeasureTheory
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Weak

private theorem exists_source_singular_starting_cylinder {n : ℕ} (_hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hpHigh : p.val < 2) :
    ∃ K θ σ q : ℝ, 0 < K ∧ θ ∈ Ioo 0 1 ∧ 0 < σ ∧ 8*σ < 1 ∧
      θ^(2-p.val)*σ^p.val < 1/2 ∧
      q=p.val+(2-p.val)*Real.log θ/Real.log σ ∧ 1 < q ∧
      ∀ (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
        (_hu : PParabolic.IsWeakSolution p U u) (M : ℝ) (_hM : 0 ≤ M)
        (_hbounded : ∀ᵐ z ∂volume.restrict U, |u z| ≤ M),
        ∀ z : PParabolic.Space n × ℝ, z ∈ U →
        ∃ R0 ω0 top : ℝ, 0 < R0 ∧ 0 < ω0 ∧ 2*M ≤ ω0 ∧
          top = z.2 + K*ω0^(2-p.val)*R0^p.val/2 ∧
          closure {y : PParabolic.Space n | PParabolic.spatialLength (y-z.1) < 8*R0} ×ˢ
            Icc (top-K*ω0^(2-p.val)*R0^p.val) top ⊆ U ∧
          ∃ l h : ℕ → ℝ, (∀ j, h j-l j=θ^j*ω0) ∧
            (∀ j, l j ≤ l (j+1) ∧ h (j+1) ≤ h j) ∧
            (∀ j, ∀ᵐ y ∂volume.restrict
              ({x : PParabolic.Space n | PParabolic.spatialLength (x-z.1) < 8*(σ^j*R0)} ×ˢ
                Ioo (top-K*(θ^j*ω0)^(2-p.val)*(σ^j*R0)^p.val) top),
              l j ≤ u y ∧ u y ≤ h j) ∧
            (∀ j, {x : PParabolic.Space n | PParabolic.spatialLength (x-z.1) < 8*(σ^(j+1)*R0)} ×ˢ
              Ioo (top-K*(θ^(j+1)*ω0)^(2-p.val)*(σ^(j+1)*R0)^p.val) top ⊆
              {x : PParabolic.Space n | PParabolic.spatialLength (x-z.1) < σ^j*R0} ×ˢ
                Ioo (top-(K*(θ^j*ω0)^(2-p.val)*(σ^j*R0)^p.val)/2) top) ∧
            (∀ j : ℕ, K*(θ^j*ω0)^(2-p.val)*(σ^j*R0)^p.val =
              K*ω0^(2-p.val)*R0^p.val*σ^((j:ℝ)*q)) := by
  obtain ⟨K, θ, σ, q, hK, hθ, hσ, h8σ, hdecay, hq, hqgt, hiteration⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_singular_fixed_top_iteration _hn p hpLow hpHigh
  refine ⟨K, θ, σ, q, hK, hθ, hσ, h8σ, hdecay, hq, hqgt, ?_⟩
  intro U hU u hu M hM hbounded z hz
  let ω0 : ℝ := 2*M+1
  have hω0 : 0 < ω0 := by dsimp [ω0]; linarith
  have hω0M : 2*M ≤ ω0 := by dsimp [ω0]; linarith
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z hz
  let A : ℝ := K*ω0^(2-p.val)
  have hA : 0 < A := by
    dsimp [A]
    exact mul_pos hK (Real.rpow_pos_of_pos hω0 _)
  have hpow : Continuous (fun r : ℝ => r^p.val) := Real.continuous_rpow_const p.pos.le
  have hsmallFun : Continuous (fun r : ℝ => max (8*r) (A*r^p.val/2)) := by
    exact (continuous_const.mul continuous_id).max ((hpow.const_mul A).div_const 2)
  have hsmallZero : max (8*(0:ℝ)) (A*(0:ℝ)^p.val/2) < ε := by
    rw [Real.zero_rpow p.pos.ne']
    simp only [mul_zero, zero_div, max_self]
    exact hε
  have hsmall : ∀ᶠ r : ℝ in 𝓝 0, max (8*r) (A*r^p.val/2) < ε :=
    hsmallFun.continuousAt.eventually (gt_mem_nhds hsmallZero)
  obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.mp hsmall
  let R0 : ℝ := δ/2
  have hR0 : 0 < R0 := by dsimp [R0]; linarith
  have hR0ball : R0 ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hR0]
    dsimp [R0]
    linarith
  have hsmallR := hδball hR0ball
  have hspaceSmall : 8*R0 < ε := (max_lt_iff.mp hsmallR).1
  have htimeSmall : A*R0^p.val/2 < ε := (max_lt_iff.mp hsmallR).2
  let H0 : ℝ := K*ω0^(2-p.val)*R0^p.val
  let top : ℝ := z.2+H0/2
  have hH0 : 0 < H0 := by
    dsimp [H0]
    exact mul_pos hA (Real.rpow_pos_of_pos hR0 _)
  have htop : top = z.2+H0/2 := rfl
  let B : ℝ → Set (PParabolic.Space n) := fun r => {y | PParabolic.spatialLength (y-z.1) < r}
  have hcenterContinuous : Continuous (fun y : PParabolic.Space n => PParabolic.spatialLength (y-z.1)) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, Function.comp_apply, Pi.sub_apply, id_eq,
      PParabolic.HilbertVec.ofVecL_apply] using
      ((PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)).norm
  have hclosure : closure (B (8*R0)) ⊆ {y | PParabolic.spatialLength (y-z.1) ≤ 8*R0} :=
    closure_minimal (fun y hy => by
      change PParabolic.spatialLength (y-z.1) < 8*R0 at hy
      change PParabolic.spatialLength (y-z.1) ≤ 8*R0
      exact hy.le) (isClosed_le hcenterContinuous continuous_const)
  have hQ : closure (B (8*R0)) ×ˢ Icc (top-H0) top ⊆ U := by
    rintro ⟨y,s⟩ ⟨hy,hs⟩
    have hspatial : PParabolic.spatialLength (y-z.1) ≤ 8*R0 := hclosure hy
    have htime : |s-z.2| ≤ H0/2 := by
      rw [abs_le]
      constructor <;> dsimp [top] at hs ⊢ <;> nlinarith only [hs.1, hs.2]
    have hspaceDist : dist y z.1 < ε := by
      rw [dist_eq_norm]
      have hnorm : ‖y-z.1‖ ≤ PParabolic.spatialLength (y-z.1) := by
        rw [PParabolic.Analysis.spatialLength_eq_norm]
        apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
        intro i
        exact PiLp.norm_apply_le (PParabolic.HilbertVec.ofVec (y-z.1)) i
      exact lt_of_le_of_lt (hnorm.trans hspatial) hspaceSmall
    have htimeDist : dist s z.2 < ε := by
      rw [Real.dist_eq]
      have htimeSmall' : H0/2 < ε := by
        dsimp [H0, A] at htimeSmall ⊢
        nlinarith only [htimeSmall]
      exact lt_of_le_of_lt htime htimeSmall'
    have hdist : dist (y,s) z < ε := by
      rw [Prod.dist_eq]
      exact max_lt hspaceDist htimeDist
    exact hball hdist
  obtain ⟨G, hraw⟩ := PParabolic.IsWeakSolution.Internal.exists_raw_homogeneous p U hU u hu
  have hbound : ∀ᵐ y ∂volume.restrict U, |u y| ≤ ω0/2 := by
    filter_upwards [hbounded] with y hy
    dsimp [ω0]
    linarith
  refine ⟨R0, ω0, top, hR0, hω0, hω0M, ?_, ?_, ?_⟩
  · dsimp [top, H0]
  · have hQ' : closure {y : PParabolic.Space n | PParabolic.spatialLength (y-z.1) < 8*R0} ×ˢ
        Icc (top-K*ω0^(2-p.val)*R0^p.val) top ⊆ U := by
      simpa only [B, H0] using hQ
    exact hQ'
  · simpa only [pow_zero, one_mul, B] using
      (hiteration R0 ω0 top z.1 hR0 hω0 U hU
        (by simpa only [H0, pow_zero, one_mul] using hQ) u G hraw hbound)

end Wiener.LocalEnergy.Weak
