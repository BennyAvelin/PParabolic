/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Comparison.DifferenceEnergy.GraphTimeDensity
public import PParabolic.Equation.Weak.JointTest
namespace Wiener
end Wiener
namespace Wiener.HasPositiveSmoothGraphRepresentative
end Wiener.HasPositiveSmoothGraphRepresentative

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology BigOperators
namespace Wiener
open LocalEnergy.Weak
attribute [local instance] PParabolic.Comparison.Internal.timeDensityGraphNormedAddCommGroup PParabolic.Comparison.Internal.timeDensityGraphNormedSpace

/-- A genuine joint nonnegative smooth compact representative, with both actual sections. -/
@[expose] def _root_.PParabolic.Comparison.Internal.HasPositiveSmoothGraphRepresentative {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (b T : ℝ)
    (U : Lp (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) : Prop :=
  ∃ Phi : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) Phi ∧ HasCompactSupport Phi ∧
    tsupport Phi ⊆ D ×ˢ Ioo b T ∧ (∀ y, 0 ≤ Phi y) ∧
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((U t).val.2 : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] (fun x => Phi (x,t.val)) ∧
      ((U t).val.1.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D]
        (fun x => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Phi (x,t.val))

/-- Every tensor in the literal dense set has its genuine joint compact smooth representative. -/
private theorem smooth_scalar_graph_tensor_representative {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (b T : ℝ)
    (U : Lp (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hU : U ∈ PParabolic.Comparison.Internal.smoothScalarTensorSet (E := PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) p b T (PParabolic.Comparison.Internal.nonnegativeSmoothMixedGraphs p hD)) :
    PParabolic.Comparison.Internal.HasPositiveSmoothGraphRepresentative p hD b T U := by
  obtain ⟨v,⟨psi,hp,hcp,hsp,hp0,rfl⟩,theta,ht,hct,hst,ht0,rfl⟩ := hU
  refine ⟨PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest psi theta,PParabolic.Equation.Internal.LocalEnergy.Weak.contDiff_tensorTest hp ht,
    PParabolic.Equation.Internal.LocalEnergy.Weak.hasCompactSupport_tensorTest hcp hct,
    (PParabolic.Equation.Internal.LocalEnergy.Weak.tsupport_tensorTest_subset psi theta).trans (prod_mono hsp hst),
    fun y => mul_nonneg (hp0 y.1) (ht0 y.2),?_⟩
  let v := PParabolic.Comparison.Internal.supportedSmoothMixedGraph p hD psi hp hcp hsp
  have htm : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => theta t.val) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr
        ((ht.continuous.memLp_of_hasCompactSupport hct).restrict (Ioo b T))
  have hvm : MemLp psi 2 (volume.restrict D) :=
    (hp.continuous.memLp_of_hasCompactSupport hcp).restrict D
  have hv2 : (v.val.2 : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] psi := hvm.coeFn_toLp
  have hvg : (v.val.1.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D]
      PParabolic.FunctionSpaces.smoothSpatialGradient psi := (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p hp hcp).coeFn_toLp
  have he : PParabolic.Comparison.Internal.scalarTimeTensor (E := PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) p b T v
      (PParabolic.Comparison.Internal.smoothTimeClass p b T theta ht hct) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      (fun t => theta t.val • v) :=
    @PParabolic.Comparison.Internal.scalarTimeTensor_coeFn (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) inferInstance inferInstance p b T v _ htm
  filter_upwards [he] with t hte
  rw [hte]
  constructor
  · filter_upwards [Lp.coeFn_smul (theta t.val) v.val.2,hv2] with x hx hvx
    change (theta t.val • v.val.2) x = psi x*theta t.val
    rw [hx,Pi.smul_apply,smul_eq_mul,hvx,mul_comm]
  · filter_upwards [Lp.coeFn_smul (theta t.val) v.val.1.val.snd,hvg] with x hx hvx
    change (theta t.val • v.val.1.val.snd) x = _
    rw [hx,Pi.smul_apply,hvx,PParabolic.Equation.Internal.LocalEnergy.Weak.testSpatialGradient_tensorTest (hp.of_le (by simp)) (ht.of_le (by simp))]
/-- Spatial gradients of genuine smooth joint functions add literally. -/
private theorem testSpatialGradient_add_smooth {n : ℕ} {f g : PParabolic.Space n × ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (y : PParabolic.Space n × ℝ) : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun z => f z+g z) y =
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f y+PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient g y := by
  apply PiLp.ext
  intro i
  change fderiv ℝ (fun z => f z+g z) y (PParabolic.FunctionSpaces.Internal.basisVec i,0) =
    fderiv ℝ f y (PParabolic.FunctionSpaces.Internal.basisVec i,0)+fderiv ℝ g y (PParabolic.FunctionSpaces.Internal.basisVec i,0)
  change (fderiv ℝ (f+g) y) (PParabolic.FunctionSpaces.Internal.basisVec i,0) = _
  rw [fderiv_add (hf.differentiable (by simp) y) (hg.differentiable (by simp) y)]
  rfl

/-- Zero has its actual zero smooth representative in both graph sections. -/
private theorem positive_smooth_graph_representative_zero {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (b T : ℝ) :
    PParabolic.Comparison.Internal.HasPositiveSmoothGraphRepresentative p hD b T 0 := by
  refine ⟨0,contDiff_const,HasCompactSupport.zero,?_,fun _ => le_refl 0,?_⟩
  · rw [tsupport_zero]
    exact empty_subset _
  · filter_upwards [Lp.coeFn_zero (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)] with t ht
    rw [ht]
    constructor
    · exact Lp.coeFn_zero ℝ 2 (volume.restrict D)
    · have he := Lp.coeFn_zero (PParabolic.HilbertVec n) p.q (volume.restrict D)
      filter_upwards [he] with x hx
      change (0 : Lp (PParabolic.HilbertVec n) p.q (volume.restrict D)) x = _
      rw [hx]
      apply PiLp.ext
      intro i
      simp [PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient,PParabolic.HilbertVec.ofVec]

/-- Actual positive smooth representatives add without changing either section. -/
theorem _root_.PParabolic.Comparison.Internal.HasPositiveSmoothGraphRepresentative.add {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (b T : ℝ)
    {U V : Lp (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)}
    (hU : PParabolic.Comparison.Internal.HasPositiveSmoothGraphRepresentative p hD b T U)
    (hV : PParabolic.Comparison.Internal.HasPositiveSmoothGraphRepresentative p hD b T V) :
    PParabolic.Comparison.Internal.HasPositiveSmoothGraphRepresentative p hD b T (U+V) := by
  obtain ⟨f,hf,hcf,hsf,hf0,hfs⟩ := hU
  obtain ⟨g,hg,hcg,hsg,hg0,hgs⟩ := hV
  refine ⟨fun y => f y+g y,hf.add hg,hcf.add hcg,
    (tsupport_add _ _).trans (union_subset hsf hsg),fun y => add_nonneg (hf0 y) (hg0 y),?_⟩
  filter_upwards [Lp.coeFn_add U V,hfs,hgs] with t ht hft hgt
  rw [ht]
  constructor
  · filter_upwards [Lp.coeFn_add (U t).val.2 (V t).val.2,hft.1,hgt.1] with x hx hfx hgx
    change ((U t).val.2+(V t).val.2) x = _
    exact hx.trans (congrArg₂ (fun a b : ℝ => a+b) hfx hgx)
  · filter_upwards [Lp.coeFn_add (U t).val.1.val.snd (V t).val.1.val.snd,hft.2,hgt.2] with x hx hfx hgx
    change ((U t).val.1.val.snd+(V t).val.1.val.snd) x = _
    exact hx.trans ((congrArg₂ (fun a b : PParabolic.HilbertVec n => a+b) hfx hgx).trans
      (Wiener.testSpatialGradient_add_smooth hf hg (x,t.val)).symm)

/-- Every algebraic finite sum of positive smooth tensors is one genuine joint positive compact smooth test. -/
private theorem smooth_graph_tensor_sum_representative {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (b T : ℝ)
    (U : Lp (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hU : U ∈ AddSubmonoid.closure
      (PParabolic.Comparison.Internal.smoothScalarTensorSet (E := PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) p b T (PParabolic.Comparison.Internal.nonnegativeSmoothMixedGraphs p hD))) :
    PParabolic.Comparison.Internal.HasPositiveSmoothGraphRepresentative p hD b T U := by
  induction hU using AddSubmonoid.closure_induction with
  | mem x hx => exact smooth_scalar_graph_tensor_representative p hD b T x hx
  | zero => exact positive_smooth_graph_representative_zero p hD b T
  | add x y _ _ hx hy => exact hx.add p hD b T hy

/-- ONE sequence of genuine joint positive compact smooth tests converges in the full actual time graph norm. -/
theorem _root_.PParabolic.Comparison.Internal.exists_positive_joint_graph_density {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (b T : ℝ) (hbt : b < T)
    (Z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Comparison.Internal.zeroTraceL2Graph p hD)
    (hZ : MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hZ0 : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂volume.restrict D, 0 ≤ (Z t).val.2 x) :
    ∃ U : ℕ → Lp (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      (∀ k, PParabolic.Comparison.Internal.HasPositiveSmoothGraphRepresentative p hD b T (U k)) ∧
      Tendsto U atTop (𝓝 (hZ.toLp Z)) := by
  let S : Set (Lp (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :=
    AddSubmonoid.closure (PParabolic.Comparison.Internal.smoothScalarTensorSet (E := PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) p b T
      (PParabolic.Comparison.Internal.nonnegativeSmoothMixedGraphs p hD))
  have hm : hZ.toLp Z ∈ closure S :=
    PParabolic.Comparison.Internal.positive_graph_profile_mem_smooth_tensor_sum_closure p D hD b T hbt Z hZ hZ0
  have hseq : ∃ U : ℕ → Lp (PParabolic.Comparison.Internal.zeroTraceL2Graph p hD) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      (∀ k, U k ∈ S) ∧ Tendsto U atTop (𝓝 (hZ.toLp Z)) :=
    mem_closure_iff_seq_limit.mp hm
  obtain ⟨U,hU,hlim⟩ := hseq
  refine ⟨U,?_,hlim⟩
  intro k
  exact Wiener.smooth_graph_tensor_sum_representative p hD b T (U k) (hU k)
end Wiener
