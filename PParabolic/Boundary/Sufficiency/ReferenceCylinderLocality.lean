/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Properties
namespace Wiener
end Wiener
namespace Wiener.Sufficiency
end Wiener.Sufficiency

public section
noncomputable section
open Set Wiener
namespace Wiener.Sufficiency
/-- Retained radii have closure containment in any open neighborhood of zero. -/
theorem _root_.PParabolic.Boundary.Internal.Sufficiency.eventually_reference_cylinder_closure {n : ℕ} (L : ℝ) (hL : 0 < L)
    (r : ℕ → ℝ) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (h0 : (0 : PParabolic.Space n × ℝ) ∈ U) :
    ∃ (d τ R : ℝ) (J : ℕ), 0 < d ∧ 0 < τ ∧ 0 < R ∧ R < d/(8*L) ∧
      PParabolic.euclideanBall (n := n) d ×ˢ Ioo (-τ) τ ⊆ U ∧
      ∀ j : ℕ, J ≤ j → r j < R →
        5*(2:ℝ)^(-(j:ℝ)) < τ ∧
        closure (PParabolic.euclideanBall (n := n) (8*L*r j) ×ˢ
          Ioo (-5*(2:ℝ)^(-(j:ℝ))) ((2:ℝ)^(-(j:ℝ)))) ⊆
          PParabolic.euclideanBall (n := n) d ×ˢ Ioo (-τ) τ := by
  obtain ⟨e, he, heU⟩ := PParabolic.Analysis.Internal.Comparison.spaceTimeBall_small 0 (hU.mem_nhds h0)
  let d := e/4
  let τ := e/4
  let R := d/(16*L)
  have hd : 0 < d := by dsimp [d]; positivity
  have ht : 0 < τ := hd
  have hR : 0 < R := by dsimp [R]; positivity
  have hRlt : R < d/(8*L) := by
    dsimp only [R]
    apply (div_lt_div_iff₀ (by positivity : 0 < 16*L) (by positivity : 0 < 8*L)).mpr
    nlinarith
  have hc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hprod : PParabolic.euclideanBall (n := n) d ×ˢ Ioo (-τ) τ ⊆ U := by
    intro z hz
    apply heU
    change Real.sqrt (PParabolic.spatialLength (z.1-0)^2+(z.2-0)^2) < e
    simp only [sub_zero]
    apply (Real.sqrt_lt' he).mpr
    have hx : PParabolic.spatialLength z.1 < d := hz.1
    have hn : 0 ≤ PParabolic.spatialLength z.1 := by rw [PParabolic.Analysis.spatialLength_eq_norm]; exact norm_nonneg _
    dsimp only [d, τ] at hx hz
    nlinarith [hz.2.1, hz.2.2]
  have hlim : Filter.Tendsto (fun j : ℕ => 5*(2:ℝ)^(-(j:ℝ))) Filter.atTop (nhds 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1)
    have heq (j : ℕ) : (2:ℝ)^(-(j:ℝ)) = (1/2:ℝ)^j := by
      rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast, one_div_pow, one_div]
    simpa only [heq, mul_zero] using hp.const_mul 5
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (hlim.eventually (Iio_mem_nhds ht))
  refine ⟨d, τ, R, J, hd, ht, hR, hRlt, hprod, ?_⟩
  intro j hj hr
  have hjt : 5*(2:ℝ)^(-(j:ℝ)) < τ := hJ j hj
  refine ⟨hjt, ?_⟩
  have hrad : 8*L*r j < d := by
    have hdiv := (lt_div_iff₀ (by positivity : 0 < 8*L)).mp (hr.trans hRlt)
    nlinarith
  have hsp : closure (PParabolic.euclideanBall (n := n) (8*L*r j)) ⊆ PParabolic.euclideanBall d := by
    have hh : closure (PParabolic.euclideanBall (n := n) (8*L*r j)) ⊆ {x | PParabolic.spatialLength x ≤ 8*L*r j} :=
      closure_minimal (fun x hx => (show PParabolic.spatialLength x < 8*L*r j from hx).le)
        (isClosed_le hc continuous_const)
    exact fun x hx => (hh hx).trans_lt hrad
  rw [closure_prod_eq]
  intro z hz
  refine ⟨hsp hz.1, ?_⟩
  have hcl : closure (Ioo (-5*(2:ℝ)^(-(j:ℝ))) ((2:ℝ)^(-(j:ℝ)))) ⊆
      Icc (-5*(2:ℝ)^(-(j:ℝ))) ((2:ℝ)^(-(j:ℝ))) :=
    closure_minimal Ioo_subset_Icc_self isClosed_Icc
  have hzt := hcl hz.2
  have hpow : 0 < (2:ℝ)^(-(j:ℝ)) := by positivity
  constructor <;> linarith [hzt.1, hzt.2]
end Wiener.Sufficiency
