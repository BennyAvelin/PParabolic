/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Analysis.SmoothApproximation.TimeZeroExtension
public import PParabolic.Analysis.SmoothApproximation.DilationLimits
import PParabolic.Analysis.Euclidean
namespace Wiener
end Wiener

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Function ContinuousLinearMap
open Wiener.LocalEnergy.Weak.Density
open scoped ENNReal Topology Convolution Pointwise
namespace Wiener

private theorem smooth_congr_ae {d : ℕ} {f g : PParabolic.Space d → ℝ} (hfg : f =ᵐ[volume] g)
    (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
    PParabolic.Analysis.Internal.SpatialLpMollification.smooth r f = PParabolic.Analysis.Internal.SpatialLpMollification.smooth r g := by
  funext x
  have hmp : MeasurePreserving (fun y : PParabolic.Space d => x-y) volume volume := by
    simpa only [Function.comp_def,neg_sub] using
      (Measure.measurePreserving_neg (volume : Measure (PParabolic.Space d))).comp
        (measurePreserving_sub_right volume x)
  apply integral_congr_ae
  filter_upwards [hmp.quasiMeasurePreserving.ae hfg] with y hy
  simp only [lsmul_apply,smul_eq_mul,hy]

theorem _root_.PParabolic.Equation.Internal.jointSmooth_congr_ae {n : ℕ} {f g : PParabolic.Space n × ℝ → ℝ}
    (hfg : f =ᵐ[volume] g) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r f = PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r g := by
  have he := (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_measurePreserving.symm
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := n)).toHomeomorph.toMeasurableEquiv).quasiMeasurePreserving.ae hfg
  funext z
  exact congrFun (Wiener.smooth_congr_ae he r) (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z)

theorem _root_.PParabolic.Equation.continuous_spatialLength {n : ℕ} : Continuous (PParabolic.spatialLength : PParabolic.Space n → ℝ) := by
  exact PParabolic.Analysis.continuous_spatialLength


theorem _root_.PParabolic.Equation.Internal.spatialLength_le_operatorNorm_mul {n : ℕ} (x : PParabolic.Space n) :
    PParabolic.spatialLength x ≤ (‖PParabolic.HilbertVec.ofVecL n‖+1)*‖x‖ := by
  rw [PParabolic.Analysis.spatialLength_eq_norm,← PParabolic.HilbertVec.ofVecL_apply]
  exact ((PParabolic.HilbertVec.ofVecL n).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x))

private theorem support_jointSmooth_spatial_ball {n : ℕ} (x0 : PParabolic.Space n) (R : ℝ)
    {f : PParabolic.Space n × ℝ → ℝ}
    (hs : support f ⊆ PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R ×ˢ univ)
    (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) :
    support (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r f) ⊆
      {z | PParabolic.spatialLength (z.1-x0) ≤ R+(‖PParabolic.HilbertVec.ofVecL n‖+1)*r.val} := by
  intro z hz
  let e := PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := n)
  change e z ∈ support (PParabolic.Analysis.Internal.SpatialLpMollification.kernel (n+1) r ⋆[lsmul ℝ ℝ,volume]
    (fun y => f (e.symm y))) at hz
  obtain ⟨y,hy,w,hw,hew⟩ := support_convolution_subset_swap (lsmul ℝ ℝ) hz
  have hyp : (e.symm y).1 ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R := (hs hy).1
  have hsum : z.1-x0 = ((e.symm y).1-x0)+(e.symm w).1 := by
    have hez : z = e.symm (y+w) := by rw [show y+w = e z from hew,e.symm_apply_apply]
    rw [hez,map_add]
    simp only [Prod.fst_add]
    abel
  have hnorm : ‖(e.symm w).1‖ ≤ ‖w‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr
    intro i
    exact norm_le_pi_norm w i.succ
  have hlen : PParabolic.spatialLength (z.1-x0) ≤
      PParabolic.spatialLength ((e.symm y).1-x0)+PParabolic.spatialLength (e.symm w).1 := by
    rw [hsum,PParabolic.Analysis.spatialLength_eq_norm,PParabolic.Analysis.spatialLength_eq_norm,PParabolic.Analysis.spatialLength_eq_norm]
    change ‖PParabolic.HilbertVec.ofVec ((e.symm y).1-x0)+PParabolic.HilbertVec.ofVec (e.symm w).1‖ ≤ _
    exact norm_add_le _ _
  have hwr : PParabolic.spatialLength (e.symm w).1 ≤ (‖PParabolic.HilbertVec.ofVecL n‖+1)*r.val :=
    (PParabolic.Equation.Internal.spatialLength_le_operatorNorm_mul _).trans
      (mul_le_mul_of_nonneg_left
        (hnorm.trans (PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero r hw)) (by positivity))
  exact hlen.trans (add_le_add hyp.le hwr)

theorem _root_.PParabolic.Equation.Internal.compact_support_jointSmooth_centered_dilation {n : ℕ} (x0 : PParabolic.Space n)
    (R a c δ l : ℝ) (_hR : 0 < R) (hac : a ≤ c) (hδ : 0 < δ)
    (hl : 1 ≤ l) (r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius) (hrδ : r.val ≤ δ)
    (hlR : l*R = R+2*(‖PParabolic.HilbertVec.ofVecL n‖+1)*r.val)
    {f : PParabolic.Space n × ℝ → ℝ}
    (hs : support f ⊆ PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R ×ˢ Icc a c) :
    HasCompactSupport (fun z => PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r f ((x0,(a+c)/2)+l • (z-(x0,(a+c)/2)))) ∧
    tsupport (fun z => PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r f ((x0,(a+c)/2)+l • (z-(x0,(a+c)/2)))) ⊆
      PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R ×ˢ Icc (a-δ) (c+δ) := by
  let C := ‖PParabolic.HilbertVec.ofVecL n‖+1
  have hC : 0 < C := by dsimp [C]; positivity
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  let ρ := (R+C*r.val)/l
  have hρ : ρ < R := by
    apply (div_lt_iff₀ hl0).mpr
    rw [mul_comm R,hlR]
    dsimp [C]
    nlinarith [r.property,norm_nonneg (PParabolic.HilbertVec.ofVecL n)]
  let K := {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) ≤ ρ}
  have hKclosed : IsClosed K := isClosed_le
    (PParabolic.Equation.continuous_spatialLength.comp (continuous_id.sub continuous_const)) continuous_const
  have hKcompact : IsCompact K := by
    apply (isCompact_closedBall x0 ρ).of_isClosed_subset hKclosed
    intro x hx
    rw [Metric.mem_closedBall,dist_eq_norm]
    apply le_trans ?_ hx
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      (fun i => PiLp.norm_apply_le (PParabolic.HilbertVec.ofVec (x-x0)) i)
  let A := fun z : PParabolic.Space n × ℝ => PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r f ((x0,(a+c)/2)+l • (z-(x0,(a+c)/2)))
  have hAs : support A ⊆ K ×ˢ Icc (a-δ) (c+δ) := by
    intro z hz
    have hz' : ((x0,(a+c)/2)+l • (z-(x0,(a+c)/2))) ∈ support (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.jointSmooth r f) := hz
    have hsp := Wiener.support_jointSmooth_spatial_ball x0 R
      (hs.trans (prod_mono subset_rfl (subset_univ _))) r hz'
    have htm := PParabolic.Equation.Internal.support_jointSmooth_time_strip a c (hs.trans (prod_mono (subset_univ _) subset_rfl)) r hz'
    have hlen : PParabolic.spatialLength (x0+l • (z.1-x0)-x0) = l*PParabolic.spatialLength (z.1-x0) := by
      rw [add_sub_cancel_left,PParabolic.Analysis.spatialLength_eq_norm,PParabolic.Analysis.spatialLength_eq_norm]
      change ‖l • PParabolic.HilbertVec.ofVec (z.1-x0)‖ = _
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hl0]
    have hzK : z.1 ∈ K := by
      change PParabolic.spatialLength (z.1-x0) ≤ (R+C*r.val)/l
      apply (le_div_iff₀ hl0).mpr
      have he : l*PParabolic.spatialLength (z.1-x0) ≤ R+C*r.val := by
        change PParabolic.spatialLength (x0+l • (z.1-x0)-x0) ≤ R+C*r.val at hsp
        rw [hlen] at hsp
        exact hsp
      simpa only [mul_comm] using he
    have ht0 : a ≤ (a+c)/2 ∧ (a+c)/2 ≤ c := by constructor <;> linarith only [hac]
    have htm := htm.2
    change (a-r.val ≤ (a+c)/2+l*(z.2-(a+c)/2)) ∧
      ((a+c)/2+l*(z.2-(a+c)/2) ≤ c+r.val) at htm
    refine ⟨hzK,?_,?_⟩
    · by_contra hn
      have hzlow : z.2 < a-δ := lt_of_not_ge hn
      have hneg : z.2-(a+c)/2 < 0 := by linarith
      have hmul := mul_le_mul_of_nonpos_right hl hneg.le
      linarith
    · by_contra hn
      have hzup : c+δ < z.2 := lt_of_not_ge hn
      have hpos : 0 < z.2-(a+c)/2 := by linarith
      have hmul := mul_le_mul_of_nonneg_right hl hpos.le
      linarith
  have hAts : tsupport A ⊆ K ×ˢ Icc (a-δ) (c+δ) :=
    closure_minimal hAs (hKclosed.prod isClosed_Icc)
  refine ⟨?_,hAts.trans (prod_mono (fun x hx => hx.trans_lt hρ) subset_rfl)⟩
  apply HasCompactSupport.intro (hKcompact.prod isCompact_Icc)
  intro z hz
  exact notMem_support.mp (fun h => hz (hAs h))

theorem _root_.PParabolic.Equation.Internal.fderiv_comp_centered_dilation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x0 : E) (l : ℝ) {φ : E → ℝ} (hφ : Differentiable ℝ φ)
    (x w : E) :
    fderiv ℝ (fun y => φ (x0+l • (y-x0))) x w =
      l*fderiv ℝ φ (x0+l • (x-x0)) w := by
  have hD : HasFDerivAt (fun y : E => x0+l • (y-x0))
      (l • ContinuousLinearMap.id ℝ E) x := by
    have hi : HasFDerivAt (fun y : E => y) (ContinuousLinearMap.id ℝ E) x := hasFDerivAt_id x
    have hc : HasFDerivAt (fun _ : E => x0) (0 : E →L[ℝ] E) x := hasFDerivAt_const x0 x
    have hs := (hi.sub hc).const_smul l
    convert hc.add hs using 1
    · ext y
      rfl
    · simp only [sub_zero,zero_add]
  change fderiv ℝ (φ ∘ (fun y => x0+l • (y-x0))) x w = _
  rw [((hφ _).hasFDerivAt.comp x hD).fderiv]
  simp only [ContinuousLinearMap.comp_apply,smul_apply,
    ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]

end Wiener
end
