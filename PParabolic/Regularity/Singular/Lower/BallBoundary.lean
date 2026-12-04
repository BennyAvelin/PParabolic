/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Analysis.Geometry.EuclideanBall
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Sqrt
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular
namespace Wiener.LocalEnergy.Singular.Lower
end Wiener.LocalEnergy.Singular.Lower

/-! Locally Lipschitz boundary charts for Euclidean balls. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Wiener.LocalEnergy.Singular.Lower

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.inward_ball_chart_iff (e : E) (he : ‖e‖ = 1) (R : ℝ) (hR : 0 < R)
    (w : E) (hw : ‖w‖ < R) :
    ‖(-R) • e + w‖ < R ↔
      R - Real.sqrt (R^2 - ‖w - (inner ℝ e w) • e‖^2) < inner ℝ e w := by
  let s := inner ℝ e w
  have hs : s < R := by
    calc
      s ≤ |inner ℝ e w| := le_abs_self _
      _ ≤ ‖e‖ * ‖w‖ := abs_real_inner_le_norm _ _
      _ < R := by rw [he,one_mul]; exact hw
  have hv : ‖w-s•e‖^2 = ‖w‖^2-s^2 := by
    rw [norm_sub_sq_real,inner_smul_right,
      show inner ℝ w e = s from real_inner_comm e w,
      norm_smul,Real.norm_eq_abs,he,mul_one,sq_abs]
    change ‖w‖^2-2*(s*s)+s^2 = _
    ring
  have hnorm : ‖(-R)•e+w‖^2 = R^2-2*R*s+‖w‖^2 := by
    rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,he,mul_one,
      real_inner_smul_left,sq_abs,neg_sq]
    ring
  rw [← sq_lt_sq₀ (norm_nonneg _) hR.le,hnorm]
  rw [sub_lt_iff_lt_add,← sub_lt_iff_lt_add',Real.lt_sqrt (sub_nonneg.mpr hs.le)]
  rw [hv]
  dsimp only [s]
  constructor <;> intro h <;> nlinarith only [h]


/-- Every positive-radius Euclidean ball has locally Lipschitz boundary charts
with inward-pointing normal. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall {n : ℕ} {R : ℝ} (hR : 0 < R) :
    PParabolic.Analysis.HasLipschitzBoundary (PParabolic.euclideanBall (n := n) R) := by
  intro x hx
  have hlenCont : Continuous (fun y : PParabolic.Space n => PParabolic.spatialLength y) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hxR : PParabolic.spatialLength x = R := frontier_lt_subset_eq hlenCont continuous_const hx
  let X := PParabolic.HilbertVec.ofVec x
  have hX : ‖X‖ = R := (PParabolic.Analysis.spatialLength_eq_norm x).symm.trans hxR
  let e : PParabolic.HilbertVec n := (-R⁻¹) • X
  have he : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (inv_pos.mpr hR),hX]
    exact inv_mul_cancel₀ hR.ne'
  have hXe : X = (-R) • e := by
    dsimp only [e]
    rw [smul_smul]
    have heq : (-R)*(-R⁻¹) = 1 := by field_simp
    rw [heq,one_smul]
  let f : PParabolic.HilbertVec n → ℝ := fun v => R-Real.sqrt (R^2-‖v‖^2)
  have hf : ContDiffAt ℝ 1 f 0 := by
    apply contDiffAt_const.sub
    apply (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt
    simpa only [norm_zero,zero_pow (by norm_num : 2 ≠ 0),sub_zero] using
      (sq_pos_of_pos hR).ne'
  obtain ⟨K,s,hs,hlip⟩ := hf.exists_lipschitzOnWith
  obtain ⟨g,hg,hfg⟩ := hlip.extend_real
  have hg0 : g 0 = 0 := by
    rw [← hfg (mem_of_mem_nhds hs)]
    dsimp only [f]
    rw [norm_zero,zero_pow (by norm_num : 2 ≠ 0),sub_zero,Real.sqrt_sq hR.le,sub_self]
  obtain ⟨ε,hε,hεs⟩ := Metric.mem_nhds_iff.mp hs
  let r := min (R/2) (ε/4)
  have hr : 0 < r := lt_min (half_pos hR) (div_pos hε (by norm_num))
  refine ⟨r,hr,e,he,K,g,hg,hg0,?_⟩
  intro y hy
  let w := PParabolic.HilbertVec.ofVec (y-x)
  have hwSmall : ‖w‖ < r := hy
  have hwR : ‖w‖ < R := hwSmall.trans_le ((min_le_left _ _).trans (by linarith only [hR]))
  have hinner : |inner ℝ e w| ≤ ‖w‖ := by
    simpa only [he,one_mul] using abs_real_inner_le_norm e w
  have htan : ‖PParabolic.Analysis.Internal.tangentialPart e w‖ ≤ 2*‖w‖ := by
    dsimp only [PParabolic.Analysis.Internal.tangentialPart]
    calc
      _ ≤ ‖w‖+‖(inner ℝ e w) • e‖ := norm_sub_le _ _
      _ = ‖w‖+|inner ℝ e w| := by rw [norm_smul,Real.norm_eq_abs,he,mul_one]
      _ ≤ ‖w‖+‖w‖ := add_le_add_right hinner _
      _ = _ := by ring
  have htanε : PParabolic.Analysis.Internal.tangentialPart e w ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball,dist_zero_right]
    exact htan.trans_lt (by
      have hrε : r ≤ ε/4 := min_le_right _ _
      linarith only [hwSmall,hrε,hε])
  have hgraph : g (PParabolic.Analysis.Internal.tangentialPart e w) = f (PParabolic.Analysis.Internal.tangentialPart e w) :=
    (hfg (hεs htanε)).symm
  have hsum : PParabolic.HilbertVec.ofVec y = (-R) • e+w := by
    rw [← hXe]
    change PParabolic.HilbertVec.ofVecL n y = PParabolic.HilbertVec.ofVecL n x + PParabolic.HilbertVec.ofVecL n (y-x)
    rw [map_sub,add_sub_cancel]
  change PParabolic.spatialLength y < R ↔ g (PParabolic.Analysis.Internal.tangentialPart e w) < inner ℝ e w
  rw [hgraph,PParabolic.Analysis.spatialLength_eq_norm,hsum]
  exact PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.inward_ball_chart_iff e he R hR w hwR

end Wiener.LocalEnergy.Singular.Lower
