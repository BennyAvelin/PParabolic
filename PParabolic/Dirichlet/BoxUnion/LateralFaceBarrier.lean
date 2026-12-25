/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.Geometry.FiniteBoxUnionCharts
public import PParabolic.Supersolutions.Explicit.BottomPowerBarriers
public import PParabolic.Supersolutions.Majorants
public import PParabolic.Elliptic.EllipticBoundaryCaps
public import PParabolic.Equation.ExplicitSolutions.TimeKink
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.ShiftedDualProfileSource
public import PParabolic.Regularity.Degenerate.PlateauBoundaryLayer
public import PParabolic.Elliptic.LocalEnergy.Degenerate.BoundaryControl
public import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import PParabolic.Regularity.Continuity.LocalSourceBounds
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Restriction
import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.ZeroTraceIdeal
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
namespace Wiener.Comparison
open Set MeasureTheory Filter Wiener
open scoped Topology ContDiff

/-- A boundary point of an open coordinate box lies on one of its faces. -/
private theorem coordinate_box_boundary_face {n : ℕ} (a b x : PParabolic.Space n)
    (hx : x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox a b)) :
    ∃ i, (x i = a i ∧ ∀ y ∈ closure (PParabolic.Analysis.Comparison.spatialBox a b), 0 ≤ y i - x i) ∨
      (x i = b i ∧ ∀ y ∈ closure (PParabolic.Analysis.Comparison.spatialBox a b), 0 ≤ x i - y i) := by
  have hxc : x ∈ closure (PParabolic.Analysis.Comparison.spatialBox a b) := frontier_subset_closure hx
  have hb := PParabolic.Dirichlet.Internal.Comparison.spatialBox_closure_coordinate_bounds a b hxc
  have hopen : IsOpen (PParabolic.Analysis.Comparison.spatialBox a b) := by
    change IsOpen {z : PParabolic.Space n | ∀ i, z ∈ (fun y : PParabolic.Space n => y i) ⁻¹' Ioo (a i) (b i)}
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite (fun i => isOpen_Ioo.preimage (continuous_apply i))
  have hxnot : x ∉ PParabolic.Analysis.Comparison.spatialBox a b := by
    intro hxD
    have hxint : x ∈ interior (PParabolic.Analysis.Comparison.spatialBox a b) := by rwa [hopen.interior_eq]
    exact (disjoint_left.mp (disjoint_interior_frontier (s := PParabolic.Analysis.Comparison.spatialBox a b))) hxint hx
  have hactive : ∃ i, x i = a i ∨ x i = b i := by
    by_contra h
    push Not at h
    apply hxnot
    intro i
    exact ⟨lt_of_le_of_ne (hb i).1 (Ne.symm (h i).1),
      lt_of_le_of_ne (hb i).2 (h i).2⟩
  obtain ⟨i,hi | hi⟩ := hactive
  · refine ⟨i, Or.inl ⟨hi, ?_⟩⟩
    intro y hy
    have h := (PParabolic.Dirichlet.Internal.Comparison.spatialBox_closure_coordinate_bounds a b hy i).1
    linarith
  · refine ⟨i, Or.inr ⟨hi, ?_⟩⟩
    intro y hy
    have h := (PParabolic.Dirichlet.Internal.Comparison.spatialBox_closure_coordinate_bounds a b hy i).2
    linarith
/-- The exponential-plus-quadratic profile of a selected coordinate face. -/
@[expose] def _root_.PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile {n : ℕ} (i : Fin n) (s : ℝ)
    (x0 : PParabolic.Space n) (ε : ℝ) (x : PParabolic.Space n) : ℝ :=
  1 - Real.exp (-(s * (x i - x0 i))) + ε * PParabolic.spatialLength (x-x0)^2

/-- The literal face profile is smooth, vanishes at the base point, and is
strictly positive away from it on the side of the chosen face. -/
private theorem faceExponentialProfile_smooth_positive {n : ℕ} (i : Fin n) (s : ℝ)
    (x0 : PParabolic.Space n) (ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε) ∧
    PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε x0 = 0 ∧
    (∀ x : PParabolic.Space n, 0 ≤ s * (x i-x0 i) → x ≠ x0 →
      0 < PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε x) := by
  have hx : ContDiff ℝ (⊤ : ℕ∞) (fun x : PParabolic.Space n => PParabolic.HilbertVec.ofVec (x-x0)) :=
    (PParabolic.HilbertVec.ofVecL n).contDiff.comp (contDiff_id.sub contDiff_const)
  have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun x : PParabolic.Space n => PParabolic.spatialLength (x-x0)^2) := by
    simp_rw [PParabolic.Analysis.spatialLength_eq_norm]
    exact hx.norm_sq ℝ
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fun x : PParabolic.Space n => -(s*(x i-x0 i))) :=
    (contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin n => ℝ) i).sub contDiff_const)).neg
  refine ⟨?_, ?_, ?_⟩
  · exact (contDiff_const.sub (Real.contDiff_exp.comp hd)).add (contDiff_const.mul hsq)
  · simp [PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile, PParabolic.Analysis.spatialLength_eq_norm]
  · intro x hxside hne
    have he : Real.exp (-(s * (x i-x0 i))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hn : 0 < ‖PParabolic.HilbertVec.ofVec (x-x0)‖ := by
      apply norm_pos_iff.mpr
      intro hz
      have hz' : x-x0 = 0 := by
        have hi := congrArg (PParabolic.HilbertVec.linearEquivVec n) hz
        rw [map_zero] at hi
        change (PParabolic.HilbertVec.ofVec (x-x0)).toVec = 0 at hi
        simpa only [PParabolic.HilbertVec.toVec_ofVec] using hi
      exact hne (sub_eq_zero.mp hz')
    dsimp [PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile]
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    have hp : 0 < ε * ‖PParabolic.HilbertVec.ofVec (x-x0)‖^2 := mul_pos hε (sq_pos_of_pos hn)
    linarith

/-- Coordinate derivatives of the selected exponential-plus-quadratic profile. -/
private theorem faceExponentialProfile_derivative {n : ℕ} (i j : Fin n) (s : ℝ)
    (x0 : PParabolic.Space n) (ε : ℝ) (x : PParabolic.Space n) :
    fderiv ℝ (PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε) x (PParabolic.FunctionSpaces.Internal.basisVec j) =
      s * Real.exp (-(s*(x i-x0 i))) * PParabolic.FunctionSpaces.Internal.basisVec j i + 2*ε*(x j-x0 j) := by
  have hd : HasFDerivAt (fun y : PParabolic.Space n => -(s*(y i-x0 i)))
      (-(s • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)) x := by
    have ht := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt (x := x)).sub_const (x0 i)).const_mul s
    exact ht.neg
  have hx : HasFDerivAt (fun y : PParabolic.Space n => PParabolic.HilbertVec.ofVec (y-x0))
      (PParabolic.HilbertVec.ofVecL n) x := by
    have h := (PParabolic.HilbertVec.ofVecL n).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x0)
    change HasFDerivAt (fun y : PParabolic.Space n => PParabolic.HilbertVec.ofVec (y-x0))
      ((PParabolic.HilbertVec.ofVecL n).comp (ContinuousLinearMap.id ℝ (PParabolic.Space n))) x at h
    simpa only [ContinuousLinearMap.comp_id] using h
  have hsq := hx.norm_sq
  have hh := ((hasFDerivAt_const (1 : ℝ) x).sub hd.exp).add (hsq.const_mul ε)
  have heq : PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε =
      (fun y : PParabolic.Space n => 1 - Real.exp (-(s*(y i-x0 i))) +
        ε * ‖PParabolic.HilbertVec.ofVec (y-x0)‖^2) := by
    funext y
    simp only [PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile, PParabolic.Analysis.spatialLength_eq_norm]
  change HasFDerivAt (fun y : PParabolic.Space n => 1 - Real.exp (-(s*(y i-x0 i))) +
    ε * ‖PParabolic.HilbertVec.ofVec (y-x0)‖^2) _ x at hh
  rw [heq, hh.fderiv]
  have hi : inner ℝ (PParabolic.HilbertVec.ofVec (x-x0)) (PParabolic.HilbertVec.ofVec (PParabolic.FunctionSpaces.Internal.basisVec j)) = (x-x0) j := by
    rw [← PParabolic.Analysis.Internal.spatialPairing_eq_inner]
    simp only [PParabolic.Analysis.Internal.spatialPairing, PParabolic.FunctionSpaces.Internal.basisVec_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul, zero_sub]
  simp only [ContinuousLinearMap.proj_apply, PParabolic.HilbertVec.ofVecL_apply, innerSL_apply_apply, two_nsmul]
  rw [hi]
  simp only [Pi.sub_apply]
  ring

/-- Hessian of the actual face profile, in the coordinate basis. -/
private theorem faceExponentialProfile_hessian {n : ℕ} (i j k : Fin n) (s : ℝ)
    (x0 : PParabolic.Space n) (ε : ℝ) (x : PParabolic.Space n) :
    fderiv ℝ (fun y : PParabolic.Space n => fderiv ℝ (PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε) y (PParabolic.FunctionSpaces.Internal.basisVec j)) x
      (PParabolic.FunctionSpaces.Internal.basisVec k) =
      -(s^2) * Real.exp (-(s*(x i-x0 i))) * PParabolic.FunctionSpaces.Internal.basisVec j i * PParabolic.FunctionSpaces.Internal.basisVec k i +
        2*ε*PParabolic.FunctionSpaces.Internal.basisVec k j := by
  have hf : (fun y : PParabolic.Space n => fderiv ℝ (PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε) y (PParabolic.FunctionSpaces.Internal.basisVec j)) =
      (fun y : PParabolic.Space n => s * Real.exp (-(s*(y i-x0 i))) * PParabolic.FunctionSpaces.Internal.basisVec j i + 2*ε*(y j-x0 j)) := by
    funext y
    exact faceExponentialProfile_derivative i j s x0 ε y
  rw [hf]
  have hd : HasFDerivAt (fun y : PParabolic.Space n => -(s*(y i-x0 i)))
      (-(s • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)) x := by
    have ht := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt (x := x)).sub_const (x0 i)).const_mul s
    exact ht.neg
  have hlin := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).hasFDerivAt (x := x)).sub_const (x0 j)).const_mul (2*ε)
  have hleft := (hd.exp.const_mul s).mul_const (PParabolic.FunctionSpaces.Internal.basisVec j i)
  have ht := hleft.add hlin
  change HasFDerivAt (fun y : PParabolic.Space n => s * Real.exp (-(s*(y i-x0 i))) * PParabolic.FunctionSpaces.Internal.basisVec j i + 2*ε*(y j-x0 j)) _ x at ht
  rw [ht.fderiv]
  simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

/-- The profile gradient stays uniformly away from zero on the chosen face slab. -/
private theorem faceExponentialProfile_gradient_lower {n : ℕ} (i : Fin n) (s : ℝ)
    (hs : s = -1 ∨ s = 1) (x0 : PParabolic.Space n) (H : ℝ) (hH : 0 ≤ H) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ → ∀ x : PParabolic.Space n,
      0 ≤ s*(x i-x0 i) → s*(x i-x0 i) ≤ H →
      Real.exp (-H)/2 ≤ ‖PParabolic.HilbertVec.ofVec (fun j =>
        fderiv ℝ (PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε) x (PParabolic.FunctionSpaces.Internal.basisVec j))‖ := by
  let δ := Real.exp (-H)/(4*(H+1))
  have hden : 0 < 4*(H+1) := by positivity
  have hδ : 0 < δ := div_pos (Real.exp_pos _) hden
  refine ⟨δ,hδ,?_⟩
  intro ε hε hεδ x hside hupper
  have hscaled : ε * (4*(H+1)) ≤ Real.exp (-H) := by
    apply (le_div_iff₀ hden).mp
    exact hεδ
  have hexp : Real.exp (-H) ≤ Real.exp (-(s*(x i-x0 i))) :=
    Real.exp_le_exp.mpr (by linarith)
  have hbound : |x i-x0 i| ≤ H := by
    apply abs_le.mpr
    rcases hs with h | h <;> rw [h] at hside hupper <;> simp only [neg_mul, one_mul] at hside hupper <;> constructor <;> linarith
  have hb := abs_le.mp hbound
  have hcoord := PiLp.norm_apply_le (PParabolic.HilbertVec.ofVec (fun j =>
    fderiv ℝ (PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε) x (PParabolic.FunctionSpaces.Internal.basisVec j))) i
  change ‖fderiv ℝ (PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε) x (PParabolic.FunctionSpaces.Internal.basisVec i)‖ ≤ _ at hcoord
  rw [faceExponentialProfile_derivative] at hcoord
  simp only [PParabolic.FunctionSpaces.Internal.basisVec_apply, ite_true, mul_one, Real.norm_eq_abs] at hcoord
  have he : 0 < Real.exp (-H) := Real.exp_pos _
  have hneg : -(2*ε*H) ≤ 2*ε*(x i-x0 i) := by nlinarith
  have hpos : 2*ε*(x i-x0 i) ≤ 2*ε*H := by nlinarith
  rcases hs with hs | hs
  · subst s
    have hh := neg_le_abs (-Real.exp (-((-1 : ℝ)*(x i-x0 i))) + 2*ε*(x i-x0 i))
    simp only [neg_one_mul, neg_neg] at hexp hcoord hh
    nlinarith
  · subst s
    have hh := le_abs_self (Real.exp (-((1 : ℝ)*(x i-x0 i))) + 2*ε*(x i-x0 i))
    simp only [one_mul] at hexp hcoord hh
    nlinarith

/-- A source face, slab height, and uniform nonvanishing for the actual profile. -/
private theorem coordinate_box_face_profile_setup {n : ℕ} (a b x0 : PParabolic.Space n)
    (hbox : ∀ i, a i < b i) (hx : x0 ∈ frontier (PParabolic.Analysis.Comparison.spatialBox a b)) :
    ∃ (i : Fin n) (s H δ : ℝ), (s = -1 ∨ s = 1) ∧ 0 < H ∧ 0 < δ ∧
      (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox a b), 0 ≤ s*(x i-x0 i) ∧ s*(x i-x0 i) ≤ H) ∧
      (∀ ε : ℝ, 0 ≤ ε → ε ≤ δ → ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox a b),
        Real.exp (-H)/2 ≤ ‖PParabolic.HilbertVec.ofVec (fun j =>
          fderiv ℝ (PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε) x (PParabolic.FunctionSpaces.Internal.basisVec j))‖) ∧
      (∀ ε > 0, ContDiff ℝ (⊤ : ℕ∞) (PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε) ∧
        PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε x0 = 0 ∧
        ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox a b), x ≠ x0 →
          0 < PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε x) := by
  obtain ⟨i,hi | hi⟩ := coordinate_box_boundary_face a b x0 hx
  · let H := b i-a i
    have hH : 0 < H := sub_pos.mpr (hbox i)
    obtain ⟨δ,hδ,hgrad⟩ := faceExponentialProfile_gradient_lower i 1 (Or.inr rfl) x0 H hH.le
    have hslab : ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox a b), 0 ≤ (1 : ℝ)*(x i-x0 i) ∧ (1 : ℝ)*(x i-x0 i) ≤ H := by
      intro x hx'
      have hb := PParabolic.Dirichlet.Internal.Comparison.spatialBox_closure_coordinate_bounds a b hx' i
      simp only [one_mul]
      dsimp [H]
      rw [hi.1]
      constructor <;> linarith
    refine ⟨i,1,H,δ,Or.inr rfl,hH,hδ,hslab,?_,?_⟩
    · intro ε hε hεδ x hx'
      exact hgrad ε hε hεδ x (hslab x hx').1 (hslab x hx').2
    · intro ε hε
      obtain ⟨hc,hz,hpos⟩ := faceExponentialProfile_smooth_positive i 1 x0 ε hε
      exact ⟨hc,hz,fun x hx' hne => hpos x (hslab x hx').1 hne⟩
  · let H := b i-a i
    have hH : 0 < H := sub_pos.mpr (hbox i)
    obtain ⟨δ,hδ,hgrad⟩ := faceExponentialProfile_gradient_lower i (-1) (Or.inl rfl) x0 H hH.le
    have hslab : ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox a b), 0 ≤ (-1 : ℝ)*(x i-x0 i) ∧ (-1 : ℝ)*(x i-x0 i) ≤ H := by
      intro x hx'
      have hb := PParabolic.Dirichlet.Internal.Comparison.spatialBox_closure_coordinate_bounds a b hx' i
      simp only [neg_one_mul]
      dsimp [H]
      rw [hi.1]
      constructor <;> linarith
    refine ⟨i,-1,H,δ,Or.inl rfl,hH,hδ,hslab,?_,?_⟩
    · intro ε hε hεδ x hx'
      exact hgrad ε hε hεδ x (hslab x hx').1 (hslab x hx').2
    · intro ε hε
      obtain ⟨hc,hz,hpos⟩ := faceExponentialProfile_smooth_positive i (-1) x0 ε hε
      exact ⟨hc,hz,fun x hx' hne => hpos x (hslab x hx').1 hne⟩

/-- The Euclidean p-flux is smooth at each nonzero vector, including for
singular exponents. -/
private theorem pFlux_contDiffAt_nonzero {n : ℕ} (p : PParabolic.Exponent) (x : PParabolic.HilbertVec n)
    (hx : x ≠ 0) : ContDiffAt ℝ 1 (PParabolic.Equation.pFlux p) x := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq : ContDiffAt ℝ 1 (fun y : PParabolic.HilbertVec n => ‖y‖ ^ 2) x :=
    (contDiff_norm_sq ℝ).contDiffAt
  let r : ℝ := (p.val - 2) / 2
  have hpow : ContDiffAt ℝ 1 (fun y : PParabolic.HilbertVec n => (‖y‖ ^ 2) ^ r) x := by
    have hxpow : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hn.ne'
    exact (Real.contDiffAt_rpow_const_of_ne hxpow).comp x hsq
  have hsmul : ContDiffAt ℝ 1 (fun y : PParabolic.HilbertVec n =>
      (‖y‖ ^ 2) ^ r • y) x := hpow.smul contDiffAt_id
  have heq : (fun y : PParabolic.HilbertVec n => (‖y‖ ^ 2) ^ r • y) = PParabolic.Equation.pFlux p := by
    funext y
    have hpow : (‖y‖ ^ 2) ^ ((p.val - 2) / 2) = ‖y‖ ^ (p.val - 2) := by
      rw [← Real.rpow_natCast_mul (norm_nonneg y)]
      congr 1
      ring
    simp only [PParabolic.Equation.pFlux, r]
    rw [hpow]
  rw [← heq]
  exact hsmul

/-- Coordinate chain rule for the flux divergence, with the full derivative
formula valid for every exponent strictly larger than one. -/
private theorem fderiv_pFlux_coordinate_comp {n : ℕ} (p : PParabolic.Exponent)
    (G : PParabolic.Space n → PParabolic.HilbertVec n) (x : PParabolic.Space n) (DG : PParabolic.Space n →L[ℝ] PParabolic.HilbertVec n)
    (i : Fin n) (v : PParabolic.Space n) (hG : HasFDerivAt G DG x) (hGX : G x ≠ 0) :
    fderiv ℝ (fun y => PParabolic.Equation.pFlux p (G y) i) x v =
      (‖G x‖^(p.val-2) • DG v +
        ((p.val-2)*‖G x‖^(p.val-4)*inner ℝ (G x) (DG v)) • G x) i := by
  have hpf : DifferentiableAt ℝ (PParabolic.Equation.pFlux p) (G x) :=
    (pFlux_contDiffAt_nonzero p (G x) hGX).differentiableAt (by norm_num)
  have hcomp : HasFDerivAt (fun y => PParabolic.Equation.pFlux p (G y))
      ((fderiv ℝ (PParabolic.Equation.pFlux p) (G x)).comp DG) x := hpf.hasFDerivAt.comp x hG
  let ev : PParabolic.HilbertVec n →L[ℝ] ℝ :=
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i
  have hev : HasFDerivAt (fun z : PParabolic.HilbertVec n => z i) ev (PParabolic.Equation.pFlux p (G x)) :=
    ev.hasFDerivAt
  have hcoord := hev.comp x hcomp
  change fderiv ℝ ((fun z : PParabolic.HilbertVec n => z i) ∘
    (fun y => PParabolic.Equation.pFlux p (G y))) x v = _
  rw [hcoord.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  rw [PParabolic.Existence.Internal.Replacement.fderiv_pFlux_nonzero_source p (G x) hGX]
  simp [ev, PiLp.proj_apply]

/-- The coordinate expression for the gradient of the face profile. -/
@[expose] def _root_.PParabolic.Dirichlet.Internal.Comparison.faceProfileGradientCoord {n : ℕ} (i j : Fin n) (s ε : ℝ)
    (x0 x : PParabolic.Space n) : ℝ :=
  s * Real.exp (-(s * (x i-x0 i))) * PParabolic.FunctionSpaces.Internal.basisVec j i + 2*ε*(x j-x0 j)

/-- The Euclidean gradient vector of the face profile. -/
@[expose] def _root_.PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient {n : ℕ} (i : Fin n) (s ε : ℝ)
    (x0 x : PParabolic.Space n) : PParabolic.HilbertVec n :=
  PParabolic.HilbertVec.ofVec (fun j => PParabolic.Dirichlet.Internal.Comparison.faceProfileGradientCoord i j s ε x0 x)

private theorem faceProfileGradient_eq_derivative {n : ℕ} (i : Fin n) (s ε : ℝ)
    (x0 x : PParabolic.Space n) : PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 x =
      PParabolic.HilbertVec.ofVec (fun j => fderiv ℝ (PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε)
        x (PParabolic.FunctionSpaces.Internal.basisVec j)) := by
  apply PiLp.ext
  intro j
  simpa only [PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient, PiLp.toLp_apply,
    PParabolic.Dirichlet.Internal.Comparison.faceProfileGradientCoord] using (faceExponentialProfile_derivative i j s x0 ε x).symm

/-- The gradient map is differentiable and its differential columns are the
coordinate Hessian columns of the source profile. -/
private theorem faceProfileGradient_hasFDerivAt {n : ℕ} (i : Fin n) (s ε : ℝ)
    (x0 x : PParabolic.Space n) :
    HasFDerivAt (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0)
      ((PParabolic.HilbertVec.ofVecL n).comp
        (ContinuousLinearMap.pi (fun j : Fin n =>
          fderiv ℝ (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradientCoord i j s ε x0) x))) x := by
  let Dc : PParabolic.Space n →L[ℝ] PParabolic.Space n :=
    ContinuousLinearMap.pi (fun j : Fin n =>
      fderiv ℝ (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradientCoord i j s ε x0) x)
  have hcoord : HasFDerivAt (fun y j => PParabolic.Dirichlet.Internal.Comparison.faceProfileGradientCoord i j s ε x0 y) Dc x := by
    apply hasFDerivAt_pi.2
    intro j
    have hc : ContDiff ℝ 1 (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradientCoord i j s ε x0) := by
      change ContDiff ℝ 1 (fun y : PParabolic.Space n =>
        s * Real.exp (-(s*(y i-x0 i))) * PParabolic.FunctionSpaces.Internal.basisVec j i + 2*ε*(y j-x0 j))
      fun_prop
    exact ((hc.differentiable (by norm_num) x).hasFDerivAt)
  have hcomp : HasFDerivAt
      (fun y => PParabolic.HilbertVec.ofVecL n (fun j => PParabolic.Dirichlet.Internal.Comparison.faceProfileGradientCoord i j s ε x0 y))
      ((PParabolic.HilbertVec.ofVecL n).comp Dc) x :=
    (PParabolic.HilbertVec.ofVecL n).hasFDerivAt.comp x hcoord
  have heq : PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 =
      (fun y => PParabolic.HilbertVec.ofVecL n (fun j => PParabolic.Dirichlet.Internal.Comparison.faceProfileGradientCoord i j s ε x0 y)) := by
    funext y
    rfl
  rw [heq]
  exact hcomp

private theorem faceProfileGradient_differential_basis {n : ℕ} (i j k : Fin n)
    (s ε : ℝ) (x0 x : PParabolic.Space n) :
    (fderiv ℝ (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0) x (PParabolic.FunctionSpaces.Internal.basisVec k)) j =
      -(s^2) * Real.exp (-(s*(x i-x0 i))) * PParabolic.FunctionSpaces.Internal.basisVec j i * PParabolic.FunctionSpaces.Internal.basisVec k i +
        2*ε*PParabolic.FunctionSpaces.Internal.basisVec k j := by
  let Dc : PParabolic.Space n →L[ℝ] PParabolic.Space n :=
    ContinuousLinearMap.pi (fun j : Fin n =>
      fderiv ℝ (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradientCoord i j s ε x0) x)
  let DG : PParabolic.Space n →L[ℝ] PParabolic.HilbertVec n := (PParabolic.HilbertVec.ofVecL n).comp Dc
  have hG := faceProfileGradient_hasFDerivAt i s ε x0 x
  have hcoordinate_eq : PParabolic.Dirichlet.Internal.Comparison.faceProfileGradientCoord i j s ε x0 =
      (fun y => fderiv ℝ (PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε) y (PParabolic.FunctionSpaces.Internal.basisVec j)) := by
    funext y
    exact (faceExponentialProfile_derivative i j s x0 ε y).symm
  rw [hG.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
    PParabolic.HilbertVec.ofVecL_apply, PiLp.toLp_apply]
  rw [hcoordinate_eq, faceExponentialProfile_hessian]

/-- The classical divergence of the source p-flux is the coordinate form of
the nonzero-gradient p-Laplacian formula. -/
private theorem faceProfile_flux_divergence_formula {n : ℕ} (p : PParabolic.Exponent)
    (i : Fin n) (s ε : ℝ) (x0 x : PParabolic.Space n)
    (hgrad : PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 x ≠ 0) :
    (∑ k : Fin n, fderiv ℝ
      (fun y => PParabolic.Equation.pFlux p (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 y) k) x (PParabolic.FunctionSpaces.Internal.basisVec k)) =
      ∑ k : Fin n,
        (‖PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 x‖^(p.val-2) *
          ((fderiv ℝ (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0) x (PParabolic.FunctionSpaces.Internal.basisVec k)) k) +
        ((p.val-2)*‖PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 x‖^(p.val-4) *
          inner ℝ (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 x)
            (fderiv ℝ (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0) x (PParabolic.FunctionSpaces.Internal.basisVec k))) *
          PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 x k) := by
  let G : PParabolic.Space n → PParabolic.HilbertVec n := PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0
  have hG := faceProfileGradient_hasFDerivAt i s ε x0 x
  have hG' : HasFDerivAt G (fderiv ℝ G x) x := by
    rw [hG.fderiv]
    exact hG
  have hterm (k : Fin n) := fderiv_pFlux_coordinate_comp p G x
    (fderiv ℝ G x) k (PParabolic.FunctionSpaces.Internal.basisVec k) hG' hgrad
  apply Finset.sum_congr rfl
  intro k _
  rw [hterm k]
  change (‖G x‖^(p.val-2) • (fderiv ℝ G x (PParabolic.FunctionSpaces.Internal.basisVec k)) +
    ((p.val-2)*‖G x‖^(p.val-4)*inner ℝ (G x) (fderiv ℝ G x (PParabolic.FunctionSpaces.Internal.basisVec k))) • G x) k = _
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem gradient_hessian_column_sum {n : ℕ} (g : PParabolic.HilbertVec n)
    (T : PParabolic.Space n →L[ℝ] PParabolic.HilbertVec n) :
    (∑ i : Fin n, inner ℝ g (T (PParabolic.FunctionSpaces.Internal.basisVec i)) * g i) =
      inner ℝ g (T g.toVec) := by
  have hdecomp : g.toVec = ∑ i : Fin n, g i • PParabolic.FunctionSpaces.Internal.basisVec i := by
    simpa only [PParabolic.FunctionSpaces.Internal.basisVec] using (pi_eq_sum_univ' g.toVec)
  calc
    _ = ∑ i : Fin n, g i * inner ℝ g (T (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = inner ℝ g (∑ i : Fin n, g i • T (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
      rw [inner_sum]
      simp only [inner_smul_right]
    _ = inner ℝ g (T (∑ i : Fin n, g i • PParabolic.FunctionSpaces.Internal.basisVec i)) := by
      rw [map_sum]
      simp only [map_smul]
    _ = inner ℝ g (T g.toVec) := by rw [← hdecomp]

/-- The p-Laplacian formula for the actual face-profile gradient and Hessian,
valid on the entire range `1 < p < ∞`. -/
private theorem faceProfile_pLaplacian_formula {n : ℕ} (p : PParabolic.Exponent)
    (i : Fin n) (s ε : ℝ) (x0 x : PParabolic.Space n)
    (hgrad : PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 x ≠ 0) :
    (∑ k : Fin n, fderiv ℝ
      (fun y => PParabolic.Equation.pFlux p (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 y) k) x (PParabolic.FunctionSpaces.Internal.basisVec k)) =
      ‖PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 x‖^(p.val-2) *
        ((∑ k : Fin n,
          (fderiv ℝ (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0) x (PParabolic.FunctionSpaces.Internal.basisVec k)) k) +
          (p.val-2) * inner ℝ (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 x)
            ((fderiv ℝ (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0) x
              (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 x).toVec)) /
              ‖PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 x‖^2) := by
  let G : PParabolic.Space n → PParabolic.HilbertVec n := PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0
  let T : PParabolic.Space n →L[ℝ] PParabolic.HilbertVec n := fderiv ℝ G x
  let r : ℝ := ‖G x‖
  have hr : 0 < r := by dsimp [r, G]; exact norm_pos_iff.mpr hgrad
  have hexpanded := faceProfile_flux_divergence_formula p i s ε x0 x hgrad
  have hcross := gradient_hessian_column_sum (G x) T
  have hpow : r^(p.val-4) = r^(p.val-2)/r^2 := by
    rw [show p.val-4 = (p.val-2)-2 by ring, Real.rpow_sub hr]
    rw [Real.rpow_two]
  have hsum :
      (∑ k : Fin n, (r^(p.val-2) * (T (PParabolic.FunctionSpaces.Internal.basisVec k)) k +
        ((p.val-2)*r^(p.val-4)*inner ℝ (G x) (T (PParabolic.FunctionSpaces.Internal.basisVec k)))*(G x k))) =
      r^(p.val-2) *
        ((∑ k : Fin n, (T (PParabolic.FunctionSpaces.Internal.basisVec k)) k) +
          (p.val-2) * inner ℝ (G x) (T (G x).toVec) / r^2) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsecond :
        (∑ k : Fin n, ((p.val-2)*r^(p.val-4)*
          inner ℝ (G x) (T (PParabolic.FunctionSpaces.Internal.basisVec k)))*(G x k)) =
        (p.val-2)*r^(p.val-4) *
          (∑ k : Fin n, inner ℝ (G x) (T (PParabolic.FunctionSpaces.Internal.basisVec k))*(G x k)) := by
      calc
        _ = ∑ k : Fin n, ((p.val-2)*r^(p.val-4)) *
            (inner ℝ (G x) (T (PParabolic.FunctionSpaces.Internal.basisVec k))*(G x k)) := by
              apply Finset.sum_congr rfl
              intro k _
              ring
        _ = _ := by rw [← Finset.mul_sum]
    rw [hsecond, hcross, hpow]
    ring
  calc
    _ = ∑ k : Fin n, (r^(p.val-2) * (T (PParabolic.FunctionSpaces.Internal.basisVec k)) k +
        ((p.val-2)*r^(p.val-4)*inner ℝ (G x) (T (PParabolic.FunctionSpaces.Internal.basisVec k)))*(G x k)) := by
      simpa only [G, T, r] using hexpanded
    _ = r^(p.val-2) *
        ((∑ k : Fin n, (T (PParabolic.FunctionSpaces.Internal.basisVec k)) k) +
          (p.val-2) * inner ℝ (G x) (T (G x).toVec) / r^2) := hsum

/-- At zero quadratic perturbation, the face profile has the exact strictly
negative p-Laplacian from the source computation. -/
private theorem faceProfile_pLaplacian_zero {n : ℕ} (p : PParabolic.Exponent) (i : Fin n)
    (s : ℝ) (hs : s = -1 ∨ s = 1) (x0 x : PParabolic.Space n) :
    (∑ k : Fin n, fderiv ℝ
      (fun y => PParabolic.Equation.pFlux p (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s 0 x0 y) k) x (PParabolic.FunctionSpaces.Internal.basisVec k)) =
      -(p.val-1)*Real.exp (-(p.val-1)*(s*(x i-x0 i))) := by
  let d : ℝ := s*(x i-x0 i)
  let c : ℝ := s*Real.exp (-d)
  let G : PParabolic.Space n → PParabolic.HilbertVec n := PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s 0 x0
  let T : PParabolic.Space n →L[ℝ] PParabolic.HilbertVec n := fderiv ℝ G x
  have hs2 : s^2 = 1 := by rcases hs with h|h <;> rw [h] <;> norm_num
  have he : ‖PParabolic.HilbertVec.ofVec (PParabolic.FunctionSpaces.Internal.basisVec i)‖ = 1 := by
    simp [PParabolic.HilbertVec.ofVec, PParabolic.FunctionSpaces.Internal.basisVec]
  have hG0 : G x = c • PParabolic.HilbertVec.ofVec (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    apply PiLp.ext
    intro j
    by_cases hji : j = i
    · subst j
      simp [G, c, d, PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient, PParabolic.Dirichlet.Internal.Comparison.faceProfileGradientCoord, PParabolic.FunctionSpaces.Internal.basisVec]
    · simp [G, c, d, PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient, PParabolic.Dirichlet.Internal.Comparison.faceProfileGradientCoord, PParabolic.FunctionSpaces.Internal.basisVec, hji]
  have hcabs : ‖c‖ = Real.exp (-d) := by
    simp only [c, Real.norm_eq_abs, abs_mul]
    have hsabs : |s| = 1 := by rcases hs with h|h <;> simp [h]
    rw [hsabs, abs_of_pos (Real.exp_pos _)]
    ring
  have hnorm : ‖G x‖ = Real.exp (-d) := by
    rw [hG0, norm_smul, hcabs, he]
    ring
  have hGne : G x ≠ 0 := by
    intro hz
    have this := congrArg norm hz
    rw [hnorm, norm_zero] at this
    exact (Real.exp_pos (-d)).ne' this
  have hTbasis : T (PParabolic.FunctionSpaces.Internal.basisVec i) = (-Real.exp (-d)) • PParabolic.HilbertVec.ofVec (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    apply PiLp.ext
    intro j
    change (fderiv ℝ (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s 0 x0) x (PParabolic.FunctionSpaces.Internal.basisVec i)) j =
      -Real.exp (-d) * PParabolic.FunctionSpaces.Internal.basisVec i j
    rw [faceProfileGradient_differential_basis]
    by_cases hji : j = i
    · subst j
      simp [PParabolic.FunctionSpaces.Internal.basisVec, d, hs2]
    · simp [PParabolic.FunctionSpaces.Internal.basisVec, d, hs2, hji]
  have hTg : T (G x).toVec = (-c*Real.exp (-d)) • PParabolic.HilbertVec.ofVec (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    have hvec : (G x).toVec = c • PParabolic.FunctionSpaces.Internal.basisVec i := by
      rw [hG0]
      rfl
    rw [hvec, map_smul, hTbasis]
    simp only [smul_smul]
    congr 1
    ring
  have htrace : ∑ k : Fin n, (T (PParabolic.FunctionSpaces.Internal.basisVec k)) k = -Real.exp (-d) := by
    have hdiag (k : Fin n) : (T (PParabolic.FunctionSpaces.Internal.basisVec k)) k =
        -Real.exp (-d) * PParabolic.FunctionSpaces.Internal.basisVec k i * PParabolic.FunctionSpaces.Internal.basisVec k i := by
      have hh := faceProfileGradient_differential_basis i k k s 0 x0 x
      rw [show s^2 = 1 from hs2] at hh
      simpa [G, T, PParabolic.FunctionSpaces.Internal.basisVec] using hh
    rw [Finset.sum_congr rfl (fun k _ => hdiag k)]
    rw [Finset.sum_eq_single i]
    · simp [PParabolic.FunctionSpaces.Internal.basisVec]
    · intro k hk hki
      simp [PParabolic.FunctionSpaces.Internal.basisVec, Ne.symm hki]
    · simp
  have hcross : inner ℝ (G x) (T (G x).toVec) = -Real.exp (-3*d) := by
    rw [hG0]
    have hvec : (c • PParabolic.HilbertVec.ofVec (PParabolic.FunctionSpaces.Internal.basisVec i)).toVec = c • PParabolic.FunctionSpaces.Internal.basisVec i := by
      rfl
    rw [hvec, map_smul, hTbasis]
    simp only [inner_smul_left, inner_smul_right]
    have hs2' : s*s = 1 := by nlinarith [hs2]
    rw [real_inner_self_eq_norm_sq, he]
    simp only [one_pow, mul_one, c]
    simp only [starRingEnd_apply, star_trivial]
    calc
      s * Real.exp (-d) * (-Real.exp (-d) * (s * Real.exp (-d))) =
          -(s*s) * Real.exp (-d) * Real.exp (-d) * Real.exp (-d) := by ring
      _ = -Real.exp (-3*d) := by
        rw [hs2']
        rw [show -3*d = (-d)+(-d)+(-d) by ring, Real.exp_add, Real.exp_add]
        ring
  have hformula := faceProfile_pLaplacian_formula p i s 0 x0 x hGne
  rw [hformula, hnorm, htrace, hcross]
  have heq : Real.exp (-d)^(p.val-2) *
      (-Real.exp (-d) + (p.val-2)*(-Real.exp (-3*d))/Real.exp (-d)^2) =
      -(p.val-1)*Real.exp (-(p.val-1)*d) := by
    have hdiv : Real.exp (-3*d) / Real.exp (-d)^2 = Real.exp (-d) := by
      have hpow : Real.exp (-3*d) = Real.exp (-d)*Real.exp (-d)*Real.exp (-d) := by
        rw [show -3*d = (-d)+(-d)+(-d) by ring, Real.exp_add, Real.exp_add]
      rw [hpow, pow_two]
      field_simp [Real.exp_ne_zero (-d)]
    have hpow : Real.exp (-d)^(p.val-2)*Real.exp (-d) =
        Real.exp (-(p.val-1)*d) := by
      calc
        _ = Real.exp (-d)^((p.val-2)+1) :=
          (Real.rpow_add_one (Real.exp_ne_zero (-d)) (p.val-2)).symm
        _ = Real.exp (-d)^(p.val-1) := by congr 1; ring
        _ = Real.exp ((-d)*(p.val-1)) := (Real.exp_mul (-d) (p.val-1)).symm
        _ = _ := by congr 1; ring
    have hinside : -Real.exp (-d) + (p.val-2)*(-Real.exp (-3*d))/Real.exp (-d)^2 =
        -(p.val-1)*Real.exp (-d) := by
      calc
        _ = -Real.exp (-d) - (p.val-2)*
            (Real.exp (-3*d)/Real.exp (-d)^2) := by ring
        _ = _ := by rw [hdiv]; ring
    calc
      _ = Real.exp (-d)^(p.val-2) * (-(p.val-1)*Real.exp (-d)) := by rw [hinside]
      _ = -(p.val-1)*(Real.exp (-d)^(p.val-2)*Real.exp (-d)) := by ring
      _ = _ := by rw [hpow]
  exact heq

/-- The quadratic perturbation has the source gradient and Hessian limits,
uniformly on the closed box. -/
private theorem faceProfile_uniform_gradient_hessian {n : ℕ} (i : Fin n) (s : ℝ)
    (x0 a b : PParabolic.Space n) (hbox : ∀ j, a j < b j) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ ε : ℝ, 0 ≤ ε → ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox a b),
        ‖PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 x - PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s 0 x0 x‖ ≤ C*ε) ∧
      (∀ ε : ℝ, 0 ≤ ε → ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox a b), ∀ j k : Fin n,
        |(fderiv ℝ (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0) x (PParabolic.FunctionSpaces.Internal.basisVec k)) j -
          (fderiv ℝ (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s 0 x0) x (PParabolic.FunctionSpaces.Internal.basisVec k)) j| ≤ 2*ε) := by
  let K := closure (PParabolic.Analysis.Comparison.spatialBox a b)
  have hK : IsCompact K := PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact a b
  have hv : Continuous (fun x : PParabolic.Space n => PParabolic.HilbertVec.ofVec (x-x0)) := by
    exact (PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hv.norm.continuousOn
  have hBnonneg : 0 ≤ B := by
    let xm : PParabolic.Space n := fun j => (a j+b j)/2
    have hxm : xm ∈ PParabolic.Analysis.Comparison.spatialBox a b := by
      intro j
      constructor <;> dsimp [xm] <;> linarith [hbox j]
    have hx : xm ∈ K := subset_closure hxm
    exact le_trans (norm_nonneg _) (hB xm hx)
  refine ⟨2*B, by positivity, ?_, ?_⟩
  · intro ε hε x hx
    have hdiff : PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 x - PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s 0 x0 x =
        (2*ε) • PParabolic.HilbertVec.ofVec (x-x0) := by
      apply PiLp.ext
      intro j
      simp [PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient, PParabolic.Dirichlet.Internal.Comparison.faceProfileGradientCoord, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hbound : ‖PParabolic.HilbertVec.ofVec (x-x0)‖ ≤ B := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hB x hx
    nlinarith [hbound]
  · intro ε hε x hx j k
    rw [faceProfileGradient_differential_basis, faceProfileGradient_differential_basis]
    have hb : PParabolic.FunctionSpaces.Internal.basisVec k j = if j = k then 1 else 0 := by
      by_cases hjk : j = k <;> simp [PParabolic.FunctionSpaces.Internal.basisVec, hjk]
    rw [hb]
    by_cases hjk : j = k
    · simp [hjk, abs_of_nonneg (show 0 ≤ 2*ε by positivity)]
    · simp [hjk]
      positivity

/-- The source Hessian matrix, with output coordinate first. -/
@[expose] def _root_.PParabolic.Dirichlet.Internal.Comparison.faceProfileHessianEntry {n : ℕ} (i j k : Fin n) (s ε : ℝ)
    (x0 x : PParabolic.Space n) : ℝ :=
  -(s^2) * Real.exp (-(s*(x i-x0 i))) * PParabolic.FunctionSpaces.Internal.basisVec j i * PParabolic.FunctionSpaces.Internal.basisVec k i +
    2*ε*PParabolic.FunctionSpaces.Internal.basisVec k j

/-- Matrix action of the Hessian in the coordinate basis. -/
@[expose] def _root_.PParabolic.Dirichlet.Internal.Comparison.faceProfileHessianAction {n : ℕ} (i : Fin n) (s ε : ℝ)
    (x0 x : PParabolic.Space n) (v : PParabolic.Space n) : PParabolic.HilbertVec n :=
  PParabolic.HilbertVec.ofVec (fun j => ∑ k : Fin n,
    PParabolic.Dirichlet.Internal.Comparison.faceProfileHessianEntry i j k s ε x0 x * v k)

private theorem faceProfileHessianAction_eq {n : ℕ} (i : Fin n) (s ε : ℝ)
    (x0 x : PParabolic.Space n) (v : PParabolic.Space n) :
    PParabolic.Dirichlet.Internal.Comparison.faceProfileHessianAction i s ε x0 x v =
      (fderiv ℝ (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0) x) v := by
  let T := fderiv ℝ (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0) x
  have hdecomp : v = ∑ k : Fin n, v k • PParabolic.FunctionSpaces.Internal.basisVec k := by
    simpa only [PParabolic.FunctionSpaces.Internal.basisVec] using (pi_eq_sum_univ' v)
  apply PiLp.ext
  intro j
  simp only [PParabolic.Dirichlet.Internal.Comparison.faceProfileHessianAction, PiLp.toLp_apply]
  have hcoord (k : Fin n) : T (PParabolic.FunctionSpaces.Internal.basisVec k) j =
      PParabolic.Dirichlet.Internal.Comparison.faceProfileHessianEntry i j k s ε x0 x := by
    rw [show T = fderiv ℝ (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0) x by rfl]
    exact faceProfileGradient_differential_basis i j k s ε x0 x
  have hTv : T v = T (∑ k : Fin n, v k • PParabolic.FunctionSpaces.Internal.basisVec k) := congrArg T hdecomp
  rw [hTv]
  let ev : PParabolic.HilbertVec n →L[ℝ] ℝ :=
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) j
  change (∑ k : Fin n, PParabolic.Dirichlet.Internal.Comparison.faceProfileHessianEntry i j k s ε x0 x * v k) =
    ev (T (∑ k : Fin n, v k • PParabolic.FunctionSpaces.Internal.basisVec k))
  rw [map_sum]
  rw [map_sum]
  simp only [map_smul]
  apply Finset.sum_congr rfl
  intro k _
  change PParabolic.Dirichlet.Internal.Comparison.faceProfileHessianEntry i j k s ε x0 x * v k =
    v k * (T (PParabolic.FunctionSpaces.Internal.basisVec k)).ofLp j
  rw [hcoord]
  ring

/-- The actual pointwise p-Laplacian expression in terms of the source
profile's gradient and Hessian. -/
@[expose] def _root_.PParabolic.Dirichlet.Internal.Comparison.faceProfileLaplacianDensity {n : ℕ} (p : PParabolic.Exponent) (i : Fin n)
    (s ε : ℝ) (x0 x : PParabolic.Space n) : ℝ :=
  let g := PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 x
  ‖g‖^(p.val-2) *
    ((∑ k : Fin n, PParabolic.Dirichlet.Internal.Comparison.faceProfileHessianEntry i k k s ε x0 x) +
      (p.val-2) * inner ℝ g (PParabolic.Dirichlet.Internal.Comparison.faceProfileHessianAction i s ε x0 x g.toVec) / ‖g‖^2)

private theorem faceProfileLaplacianDensity_eq_divergence {n : ℕ} (p : PParabolic.Exponent)
    (i : Fin n) (s ε : ℝ) (x0 x : PParabolic.Space n)
    (hgrad : PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 x ≠ 0) :
    PParabolic.Dirichlet.Internal.Comparison.faceProfileLaplacianDensity p i s ε x0 x =
      ∑ k : Fin n, fderiv ℝ
        (fun y => PParabolic.Equation.pFlux p (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 y) k) x (PParabolic.FunctionSpaces.Internal.basisVec k) := by
  dsimp [PParabolic.Dirichlet.Internal.Comparison.faceProfileLaplacianDensity]
  rw [faceProfile_pLaplacian_formula p i s ε x0 x hgrad]
  apply congrArg (fun q : ℝ => ‖PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 x‖^(p.val-2) * q)
  apply congrArg₂ (fun a b : ℝ => a+b)
  · apply Finset.sum_congr rfl
    intro k _
    rw [faceProfileGradient_differential_basis, PParabolic.Dirichlet.Internal.Comparison.faceProfileHessianEntry]
  · rw [faceProfileHessianAction_eq]

private theorem faceProfileLaplacianDensity_continuousAt {n : ℕ} (p : PParabolic.Exponent)
    (i : Fin n) (s : ℝ) (x0 : PParabolic.Space n) (z : ℝ × PParabolic.Space n)
    (hgrad : PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s z.1 x0 z.2 ≠ 0) :
    ContinuousAt (fun w : ℝ × PParabolic.Space n =>
      PParabolic.Dirichlet.Internal.Comparison.faceProfileLaplacianDensity p i s w.1 x0 w.2) z := by
  have hgc : ContDiff ℝ 1 (fun w : ℝ × PParabolic.Space n =>
        PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s w.1 x0 w.2) := by
      apply (PParabolic.HilbertVec.ofVecL n).contDiff.comp
      apply contDiff_pi.mpr
      intro j
      change ContDiff ℝ 1 (fun w : ℝ × PParabolic.Space n =>
        s * Real.exp (-(s*(w.2 i-x0 i))) * PParabolic.FunctionSpaces.Internal.basisVec j i +
          2*w.1*(w.2 j-x0 j))
      fun_prop
  have hg : ContinuousAt (fun w : ℝ × PParabolic.Space n =>
      PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s w.1 x0 w.2) z := hgc.continuous.continuousAt
  have hr : ContinuousAt (fun w : ℝ × PParabolic.Space n =>
      ‖PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s w.1 x0 w.2‖) z :=
    continuous_norm.continuousAt.comp hg
  have hrpos : ‖PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s z.1 x0 z.2‖ ≠ 0 := by
    exact (norm_pos_iff.mpr hgrad).ne'
  have hp2 : ContinuousAt (fun w : ℝ × PParabolic.Space n =>
      ‖PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s w.1 x0 w.2‖^(p.val-2)) z := by
    have hnorm : ContDiffAt ℝ 1 (fun w : ℝ × PParabolic.Space n =>
        ‖PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s w.1 x0 w.2‖) z :=
      ((contDiffAt_id.norm ℝ hgrad).of_le le_top).comp z hgc.contDiffAt
    have hc : ContDiffAt ℝ 1 (fun r : ℝ => r^(p.val-2))
        ‖PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s z.1 x0 z.2‖ :=
      Real.contDiffAt_rpow_const_of_ne hrpos
    exact (hc.comp z hnorm).continuousAt
  have hp4 : ContinuousAt (fun w : ℝ × PParabolic.Space n =>
      ‖PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s w.1 x0 w.2‖^(p.val-4)) z := by
    have hnorm : ContDiffAt ℝ 1 (fun w : ℝ × PParabolic.Space n =>
        ‖PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s w.1 x0 w.2‖) z :=
      ((contDiffAt_id.norm ℝ hgrad).of_le le_top).comp z hgc.contDiffAt
    have hc : ContDiffAt ℝ 1 (fun r : ℝ => r^(p.val-4))
        ‖PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s z.1 x0 z.2‖ :=
      Real.contDiffAt_rpow_const_of_ne hrpos
    exact (hc.comp z hnorm).continuousAt
  have hentry (j k : Fin n) : ContinuousAt (fun w : ℝ × PParabolic.Space n =>
      PParabolic.Dirichlet.Internal.Comparison.faceProfileHessianEntry i j k s w.1 x0 w.2) z := by
    change ContinuousAt (fun w : ℝ × PParabolic.Space n =>
      -(s^2) * Real.exp (-(s*(w.2 i-x0 i))) * PParabolic.FunctionSpaces.Internal.basisVec j i * PParabolic.FunctionSpaces.Internal.basisVec k i +
        2*w.1*PParabolic.FunctionSpaces.Internal.basisVec k j) z
    fun_prop
  have htrace : ContinuousAt (fun w : ℝ × PParabolic.Space n =>
      ∑ k : Fin n, PParabolic.Dirichlet.Internal.Comparison.faceProfileHessianEntry i k k s w.1 x0 w.2) z :=
    by
      change ContinuousAt (fun w : ℝ × PParabolic.Space n =>
        ∑ k : Fin n, (-(s^2) * Real.exp (-(s*(w.2 i-x0 i))) *
          PParabolic.FunctionSpaces.Internal.basisVec k i * PParabolic.FunctionSpaces.Internal.basisVec k i + 2*w.1*PParabolic.FunctionSpaces.Internal.basisVec k k)) z
      fun_prop
  have hinner : ContinuousAt (fun w : ℝ × PParabolic.Space n =>
      inner ℝ (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s w.1 x0 w.2)
        (PParabolic.Dirichlet.Internal.Comparison.faceProfileHessianAction i s w.1 x0 w.2
          (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s w.1 x0 w.2).toVec)) z := by
    have heq : (fun w : ℝ × PParabolic.Space n =>
        inner ℝ (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s w.1 x0 w.2)
          (PParabolic.Dirichlet.Internal.Comparison.faceProfileHessianAction i s w.1 x0 w.2
            (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s w.1 x0 w.2).toVec)) =
        (fun w => ∑ j : Fin n,
          PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s w.1 x0 w.2 j *
            PParabolic.Dirichlet.Internal.Comparison.faceProfileHessianAction i s w.1 x0 w.2
              (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s w.1 x0 w.2).toVec j) := by
      funext w
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [heq]
    change ContinuousAt (fun w : ℝ × PParabolic.Space n =>
      ∑ j : Fin n,
        (s*Real.exp (-(s*(w.2 i-x0 i)))*PParabolic.FunctionSpaces.Internal.basisVec j i +
          2*w.1*(w.2 j-x0 j)) *
        (∑ k : Fin n,
          (-(s^2)*Real.exp (-(s*(w.2 i-x0 i)))*PParabolic.FunctionSpaces.Internal.basisVec j i*PParabolic.FunctionSpaces.Internal.basisVec k i +
            2*w.1*PParabolic.FunctionSpaces.Internal.basisVec k j) *
          (s*Real.exp (-(s*(w.2 i-x0 i)))*PParabolic.FunctionSpaces.Internal.basisVec k i +
            2*w.1*(w.2 k-x0 k)))) z
    fun_prop
  have hden : ContinuousAt (fun w : ℝ × PParabolic.Space n =>
      ‖PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s w.1 x0 w.2‖^2) z := hr.pow 2
  have hden0 : ‖PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s z.1 x0 z.2‖^2 ≠ 0 :=
    pow_ne_zero 2 hrpos
  have hquot : ContinuousAt (fun w : ℝ × PParabolic.Space n =>
      (p.val-2) * inner ℝ (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s w.1 x0 w.2)
        (PParabolic.Dirichlet.Internal.Comparison.faceProfileHessianAction i s w.1 x0 w.2
          (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s w.1 x0 w.2).toVec) /
        ‖PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s w.1 x0 w.2‖^2) z := by
    exact (continuousAt_const.mul hinner).div hden hden0
  have hsum : ContinuousAt (fun w : ℝ × PParabolic.Space n =>
      (∑ k : Fin n, PParabolic.Dirichlet.Internal.Comparison.faceProfileHessianEntry i k k s w.1 x0 w.2) +
        (p.val-2) * inner ℝ (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s w.1 x0 w.2)
          (PParabolic.Dirichlet.Internal.Comparison.faceProfileHessianAction i s w.1 x0 w.2
            (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s w.1 x0 w.2).toVec) /
          ‖PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s w.1 x0 w.2‖^2) z := htrace.add hquot
  change ContinuousAt (fun w : ℝ × PParabolic.Space n =>
    ‖PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s w.1 x0 w.2‖^(p.val-2) *
      ((∑ k : Fin n, PParabolic.Dirichlet.Internal.Comparison.faceProfileHessianEntry i k k s w.1 x0 w.2) +
        (p.val-2) * inner ℝ (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s w.1 x0 w.2)
          (PParabolic.Dirichlet.Internal.Comparison.faceProfileHessianAction i s w.1 x0 w.2
            (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s w.1 x0 w.2).toVec) /
          ‖PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s w.1 x0 w.2‖^2)) z
  exact hp2.mul hsum

/-- Uniform strict p-superharmonicity for a sufficiently small positive
quadratic perturbation of the source face profile. -/
private theorem faceProfile_laplacian_uniform_negative {n : ℕ} (p : PParabolic.Exponent)
    (i : Fin n) (s : ℝ) (hs : s = -1 ∨ s = 1) (x0 a b : PParabolic.Space n)
    (H δ : ℝ) (hδ : 0 < δ)
    (hslab : ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox a b),
      0 ≤ s*(x i-x0 i) ∧ s*(x i-x0 i) ≤ H)
    (hgrad : ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ → ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox a b),
      Real.exp (-H)/2 ≤ ‖PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 x‖) :
    ∃ ε₀ c₀ : ℝ, 0 < ε₀ ∧ 0 < c₀ ∧ ε₀ ≤ δ ∧
      c₀ = (p.val-1)*Real.exp (-(p.val-1)*H)/2 ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ → ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox a b),
        PParabolic.Dirichlet.Internal.Comparison.faceProfileLaplacianDensity p i s ε x0 x ≤ -c₀ := by
  let m : ℝ := (p.val-1)*Real.exp (-(p.val-1)*H)
  have hpminus : 0 < p.val-1 := by linarith [p.one_lt]
  have hm : 0 < m := by dsimp [m]; positivity
  let K : Set (ℝ × PParabolic.Space n) := Icc 0 δ ×ˢ closure (PParabolic.Analysis.Comparison.spatialBox a b)
  have hK : IsCompact K := isCompact_Icc.prod (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact a b)
  have hF : ContinuousOn
      (fun z : ℝ × PParabolic.Space n => PParabolic.Dirichlet.Internal.Comparison.faceProfileLaplacianDensity p i s z.1 x0 z.2) K := by
    intro z hz
    obtain ⟨hε0,hεδ⟩ := hz.1
    have hgradz : PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s z.1 x0 z.2 ≠ 0 := by
      apply norm_pos_iff.mp
      exact lt_of_lt_of_le (div_pos (Real.exp_pos _) (by norm_num))
        (hgrad z.1 hε0 hεδ z.2 hz.2)
    exact (faceProfileLaplacianDensity_continuousAt p i s x0 z hgradz).continuousWithinAt
  obtain ⟨ρ,hρ,huniform⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hF) (m/2) (half_pos hm)
  let ε₀ := min δ (ρ/2)
  have hε₀ : 0 < ε₀ := lt_min hδ (half_pos hρ)
  have hε₀δ : ε₀ ≤ δ := min_le_left _ _
  have hε₀ρ : ε₀ < ρ := by
    dsimp [ε₀]
    exact (min_le_right _ _).trans_lt (by linarith)
  have hbaseline (x : PParabolic.Space n) (hx : x ∈ closure (PParabolic.Analysis.Comparison.spatialBox a b)) :
      PParabolic.Dirichlet.Internal.Comparison.faceProfileLaplacianDensity p i s 0 x0 x ≤ -m := by
    have hgrad0 : PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s 0 x0 x ≠ 0 := by
      apply norm_pos_iff.mp
      exact lt_of_lt_of_le (div_pos (Real.exp_pos _) (by norm_num))
        (hgrad 0 (le_refl 0) (by linarith) x hx)
    have hdens := faceProfileLaplacianDensity_eq_divergence p i s 0 x0 x hgrad0
    rw [hdens, faceProfile_pLaplacian_zero p i s hs x0 x]
    have hscaled : 0 ≤ (p.val-1) * (s*(x i-x0 i)) ∧
        (p.val-1)*(s*(x i-x0 i)) ≤ (p.val-1)*H := by
      constructor
      · exact mul_nonneg hpminus.le (hslab x hx).1
      · exact mul_le_mul_of_nonneg_left (hslab x hx).2 hpminus.le
    have he : Real.exp (-(p.val-1)*H) ≤
        Real.exp (-(p.val-1)*(s*(x i-x0 i))) :=
      Real.exp_le_exp.mpr (by linarith [hscaled.2])
    dsimp [m]
    nlinarith [mul_le_mul_of_nonneg_left he hpminus.le]
  refine ⟨ε₀,m/2,hε₀,half_pos hm,hε₀δ,rfl,?_⟩
  intro ε hε hεε x hx
  have hz : (ε,x) ∈ K := ⟨⟨hε, hεε.trans hε₀δ⟩, hx⟩
  have hz0 : (0,x) ∈ K := ⟨⟨le_rfl, hδ.le⟩, hx⟩
  have hdist : dist (ε,x) (0,x) < ρ := by
    have heq : dist (ε,x) (0,x) = ε := by
      simp [abs_of_nonneg hε]
    rw [heq]
    exact lt_of_le_of_lt hεε hε₀ρ
  have hclose := huniform (ε,x) hz (0,x) hz0 hdist
  have habs : |PParabolic.Dirichlet.Internal.Comparison.faceProfileLaplacianDensity p i s ε x0 x -
      PParabolic.Dirichlet.Internal.Comparison.faceProfileLaplacianDensity p i s 0 x0 x| < m/2 := by
    simpa only [Real.dist_eq] using hclose
  have hbase := hbaseline x hx
  dsimp [m]
  linarith [abs_lt.mp habs]

private theorem faceProfile_zero_gradient_norm {n : ℕ} (i : Fin n) (s : ℝ)
    (hs : s = -1 ∨ s = 1) (x0 x : PParabolic.Space n) :
    ‖PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s 0 x0 x‖ =
      Real.exp (-(s*(x i-x0 i))) := by
  let d := s*(x i-x0 i)
  have hG : PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s 0 x0 x =
      (s*Real.exp (-d)) • PParabolic.HilbertVec.ofVec (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    apply PiLp.ext
    intro j
    by_cases hji : j=i
    · subst j
      simp [PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient, PParabolic.Dirichlet.Internal.Comparison.faceProfileGradientCoord, d, PParabolic.FunctionSpaces.Internal.basisVec]
    · simp [PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient, PParabolic.Dirichlet.Internal.Comparison.faceProfileGradientCoord, d, PParabolic.FunctionSpaces.Internal.basisVec, hji]
  have he : ‖PParabolic.HilbertVec.ofVec (PParabolic.FunctionSpaces.Internal.basisVec i)‖ = 1 := by
    simp [PParabolic.HilbertVec.ofVec, PParabolic.FunctionSpaces.Internal.basisVec]
  have hsabs : |s| = 1 := by rcases hs with h|h <;> simp [h]
  rw [hG, norm_smul, Real.norm_eq_abs, abs_mul, hsabs,
    abs_of_pos (Real.exp_pos _), he]
  simp [d]

/-- The face-profile properties needed for the flux estimates hold on one box face. -/
private theorem faceProfile_source_family_data {n : ℕ} (p : PParabolic.Exponent)
    (a b x0 : PParabolic.Space n) (hbox : ∀ j, a j < b j)
    (hx0 : x0 ∈ frontier (PParabolic.Analysis.Comparison.spatialBox a b)) :
    ∃ (i : Fin n) (s H δ ε₀ c₀ C : ℝ),
      (s = -1 ∨ s = 1) ∧ 0 < H ∧ 0 < δ ∧ 0 < ε₀ ∧ ε₀ ≤ δ ∧
      0 < c₀ ∧ 0 ≤ C ∧
      (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox a b),
        0 ≤ s*(x i-x0 i) ∧ s*(x i-x0 i) ≤ H) ∧
      (∀ ε : ℝ, 0 ≤ ε → ε ≤ δ → ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox a b),
        Real.exp (-H)/2 ≤ ‖PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 x‖) ∧
      (∀ ε : ℝ, 0 ≤ ε → ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox a b),
        ‖PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 x-PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s 0 x0 x‖ ≤ C*ε) ∧
      (∀ ε : ℝ, 0 ≤ ε → ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox a b), ∀ j k : Fin n,
        |(fderiv ℝ (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0) x (PParabolic.FunctionSpaces.Internal.basisVec k)) j -
          (fderiv ℝ (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s 0 x0) x (PParabolic.FunctionSpaces.Internal.basisVec k)) j| ≤ 2*ε) ∧
      (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox a b),
        Real.exp (-H) ≤ ‖PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s 0 x0 x‖) ∧
      (∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ → ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox a b),
        PParabolic.Dirichlet.Internal.Comparison.faceProfileLaplacianDensity p i s ε x0 x ≤ -c₀) := by
  obtain ⟨i,s,H,δ,hs,hH,hδ,hslab,hgrad,_hstrict⟩ :=
    coordinate_box_face_profile_setup a b x0 hbox hx0
  have hgrad' : ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ → ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox a b),
      Real.exp (-H)/2 ≤ ‖PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 x‖ := by
    intro ε hε hεδ x hx
    simpa only [← faceProfileGradient_eq_derivative] using hgrad ε hε hεδ x hx
  obtain ⟨C,hC,hgradient,hessian⟩ :=
    faceProfile_uniform_gradient_hessian i s x0 a b hbox
  obtain ⟨ε₀,c₀,hε,hc,hεδ,_hcEq,hflux⟩ :=
    faceProfile_laplacian_uniform_negative p i s hs x0 a b H δ hδ hslab hgrad'
  refine ⟨i,s,H,δ,ε₀,c₀,C,hs,hH,hδ,hε,hεδ,hc,hC,hslab,hgrad',
    hgradient,hessian,?_,hflux⟩
  intro x hx
  rw [faceProfile_zero_gradient_norm i s hs x0 x]
  have hscaled : 0 ≤ s*(x i-x0 i) ∧ s*(x i-x0 i) ≤ H := hslab x hx
  exact Real.exp_le_exp.mpr (by linarith [hscaled.2])

/-- The full face-profile construction, including the literal gradient and
Hessian formulas and their uniform compact-box convergence. -/
private theorem DD32_face_function {n : ℕ}
    (a b x0 : PParabolic.Space n) (hbox : ∀ j, a j < b j)
    (hx0 : x0 ∈ frontier (PParabolic.Analysis.Comparison.spatialBox a b)) :
    ∃ (i : Fin n) (s H δ C : ℝ),
      (s = -1 ∨ s = 1) ∧ 0 < H ∧ 0 < δ ∧ 0 ≤ C ∧
      (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox a b),
        0 ≤ s*(x i-x0 i) ∧ s*(x i-x0 i) ≤ H) ∧
      (∀ ε : ℝ, ∀ x : PParabolic.Space n,
        PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε x =
          1 - Real.exp (-(s*(x i-x0 i))) + ε*PParabolic.spatialLength (x-x0)^2) ∧
      (∀ ε > 0, ContDiff ℝ (⊤ : ℕ∞) (PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε) ∧
        PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε x0 = 0) ∧
      (∀ ε : ℝ, ∀ x : PParabolic.Space n, ∀ j : Fin n,
        fderiv ℝ (PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε) x (PParabolic.FunctionSpaces.Internal.basisVec j) =
          s * Real.exp (-(s*(x i-x0 i))) * PParabolic.FunctionSpaces.Internal.basisVec j i +
            2*ε*(x j-x0 j)) ∧
      (∀ ε : ℝ, ∀ x : PParabolic.Space n, ∀ j k : Fin n,
        fderiv ℝ (fun y => fderiv ℝ (PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε) y
            (PParabolic.FunctionSpaces.Internal.basisVec j)) x (PParabolic.FunctionSpaces.Internal.basisVec k) =
          -(s^2)*Real.exp (-(s*(x i-x0 i)))*PParabolic.FunctionSpaces.Internal.basisVec j i*PParabolic.FunctionSpaces.Internal.basisVec k i +
            2*ε*PParabolic.FunctionSpaces.Internal.basisVec k j) ∧
      (∀ ε : ℝ, 0 ≤ ε → ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox a b),
        ‖PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 x-
          PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s 0 x0 x‖ ≤ C*ε) ∧
      (∀ ε : ℝ, 0 ≤ ε → ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox a b), ∀ j k : Fin n,
        |(fderiv ℝ (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0) x (PParabolic.FunctionSpaces.Internal.basisVec k)) j -
          (fderiv ℝ (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s 0 x0) x (PParabolic.FunctionSpaces.Internal.basisVec k)) j| ≤ 2*ε) ∧
      (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox a b),
        Real.exp (-H) ≤ ‖PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s 0 x0 x‖) ∧
      (∀ ε : ℝ, 0 ≤ ε → ε ≤ δ → ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox a b),
        Real.exp (-H)/2 ≤ ‖PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 x‖) := by
  obtain ⟨i,s,H,δ,hs,hH,hδ,hslab,hgrad,_hstrict⟩ :=
    coordinate_box_face_profile_setup a b x0 hbox hx0
  obtain ⟨C,hC,hgradient,hessian⟩ :=
    faceProfile_uniform_gradient_hessian i s x0 a b hbox
  refine ⟨i,s,H,δ,C,hs,hH,hδ,hC,hslab,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro ε x
    rfl
  · intro ε hε
    obtain ⟨hc,hz,_⟩ := faceExponentialProfile_smooth_positive i s x0 ε hε
    exact ⟨hc,hz⟩
  · intro ε x j
    exact faceExponentialProfile_derivative i j s x0 ε x
  · intro ε x j k
    exact faceExponentialProfile_hessian i j k s x0 ε x
  · exact hgradient
  · exact hessian
  · intro x hx
    rw [faceProfile_zero_gradient_norm i s hs x0 x]
    exact Real.exp_le_exp.mpr (by linarith [(hslab x hx).2])
  · intro ε hε hεδ x hx
    simpa only [← faceProfileGradient_eq_derivative] using hgrad ε hε hεδ x hx

/-- The source divergence formula, its exact value at zero perturbation, and
the uniform strictly negative bound for a small positive perturbation. -/
private theorem DD32_flux_calculation {n : ℕ} (p : PParabolic.Exponent)
    (a b x0 : PParabolic.Space n) (hbox : ∀ j, a j < b j)
    (hx0 : x0 ∈ frontier (PParabolic.Analysis.Comparison.spatialBox a b)) :
    ∃ (i : Fin n) (s H δ ε₀ c₀ : ℝ),
      (s = -1 ∨ s = 1) ∧ 0 < H ∧ 0 < δ ∧ 0 < ε₀ ∧ ε₀ ≤ δ ∧
      c₀ = (p.val-1)*Real.exp (-(p.val-1)*H)/2 ∧
      (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox a b),
        0 ≤ s*(x i-x0 i) ∧ s*(x i-x0 i) ≤ H) ∧
      (∀ ε : ℝ, 0 ≤ ε → ε ≤ δ → ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox a b),
        Real.exp (-H)/2 ≤ ‖PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 x‖) ∧
      (∀ ε : ℝ, ∀ x : PParabolic.Space n,
        PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 x ≠ 0 →
        PParabolic.Dirichlet.Internal.Comparison.faceProfileLaplacianDensity p i s ε x0 x =
          ∑ k : Fin n, fderiv ℝ
            (fun y => PParabolic.Equation.pFlux p (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 y) k) x (PParabolic.FunctionSpaces.Internal.basisVec k)) ∧
      (∀ x : PParabolic.Space n,
        PParabolic.Dirichlet.Internal.Comparison.faceProfileLaplacianDensity p i s 0 x0 x =
          -(p.val-1)*Real.exp (-(p.val-1)*(s*(x i-x0 i)))) ∧
      (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox a b),
        PParabolic.Dirichlet.Internal.Comparison.faceProfileLaplacianDensity p i s 0 x0 x ≤
          -(p.val-1)*Real.exp (-(p.val-1)*H)) ∧
      (∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ → ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox a b),
        PParabolic.Dirichlet.Internal.Comparison.faceProfileLaplacianDensity p i s ε x0 x ≤ -c₀) ∧
      (∀ ε : ℝ, ∀ x : PParabolic.Space n,
        PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 x ≠ 0 →
        PParabolic.Dirichlet.Internal.Comparison.faceProfileLaplacianDensity p i s ε x0 x =
          ‖PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 x‖^(p.val-2) *
            ((∑ k : Fin n, PParabolic.Dirichlet.Internal.Comparison.faceProfileHessianEntry i k k s ε x0 x) +
              (p.val-2) * inner ℝ (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 x)
                (PParabolic.Dirichlet.Internal.Comparison.faceProfileHessianAction i s ε x0 x
                  (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 x).toVec) /
                ‖PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 x‖^2)) ∧
      (∀ ε : ℝ, ∀ x : PParabolic.Space n,
        PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 x ≠ 0 →
        ContinuousAt (fun z : ℝ × PParabolic.Space n =>
          PParabolic.Dirichlet.Internal.Comparison.faceProfileLaplacianDensity p i s z.1 x0 z.2) (ε,x)) := by
  obtain ⟨i,s,H,δ,hs,hH,hδ,hslab,hgrad,_hstrict⟩ :=
    coordinate_box_face_profile_setup a b x0 hbox hx0
  have hgrad' : ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ → ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox a b),
      Real.exp (-H)/2 ≤ ‖PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 x‖ := by
    intro ε hε hεδ x hx
    simpa only [← faceProfileGradient_eq_derivative] using hgrad ε hε hεδ x hx
  obtain ⟨ε₀,c₀,hε,hc,hεδ,hc_eq,hflux⟩ :=
    faceProfile_laplacian_uniform_negative p i s hs x0 a b H δ hδ hslab hgrad'
  refine ⟨i,s,H,δ,ε₀,c₀,hs,hH,hδ,hε,hεδ,hc_eq,hslab,hgrad',
    ?_,?_,?_,?_,?_,?_⟩
  · intro ε x hgradx
    exact faceProfileLaplacianDensity_eq_divergence p i s ε x0 x hgradx
  · intro x
    have hgradx : PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s 0 x0 x ≠ 0 := by
      apply norm_pos_iff.mp
      rw [faceProfile_zero_gradient_norm i s hs x0 x]
      exact Real.exp_pos _
    rw [faceProfileLaplacianDensity_eq_divergence p i s 0 x0 x hgradx]
    exact faceProfile_pLaplacian_zero p i s hs x0 x
  · intro x hx
    have hgradx : PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s 0 x0 x ≠ 0 := by
      apply norm_pos_iff.mp
      rw [faceProfile_zero_gradient_norm i s hs x0 x]
      exact Real.exp_pos _
    rw [faceProfileLaplacianDensity_eq_divergence p i s 0 x0 x hgradx]
    rw [faceProfile_pLaplacian_zero p i s hs x0 x]
    have hpminus : 0 < p.val-1 := by linarith [p.one_lt]
    have hscaled : 0 ≤ (p.val-1)*(s*(x i-x0 i)) ∧
        (p.val-1)*(s*(x i-x0 i)) ≤ (p.val-1)*H := by
      constructor
      · exact mul_nonneg hpminus.le (hslab x hx).1
      · exact mul_le_mul_of_nonneg_left (hslab x hx).2 hpminus.le
    have hexp : Real.exp (-(p.val-1)*H) ≤
        Real.exp (-(p.val-1)*(s*(x i-x0 i))) :=
      Real.exp_le_exp.mpr (by linarith [hscaled.2])
    nlinarith [mul_le_mul_of_nonneg_left hexp hpminus.le]
  · intro ε hε hε₀ x hx
    exact hflux ε hε hε₀ x hx
  · intro ε x hgradx
    rfl
  · intro ε x hgradx
    exact faceProfileLaplacianDensity_continuousAt p i s x0 (ε,x) hgradx

/-- Positive scalar homogeneity of the classical divergence, on the
nonvanishing-gradient set used by the barrier. -/
private theorem faceProfile_divergence_scale {n : ℕ} (p : PParabolic.Exponent)
    (i : Fin n) (s ε : ℝ) (x0 x : PParabolic.Space n) (q : ℝ) (hq : 0 < q)
    (hgrad : PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 x ≠ 0) :
    (∑ k : Fin n, fderiv ℝ
      (fun y => PParabolic.Equation.pFlux p (q • PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 y) k) x
        (PParabolic.FunctionSpaces.Internal.basisVec k)) =
      q^(p.val-1) *
        (∑ k : Fin n, fderiv ℝ
          (fun y => PParabolic.Equation.pFlux p (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 y) k) x
            (PParabolic.FunctionSpaces.Internal.basisVec k)) := by
  let G : PParabolic.Space n → PParabolic.HilbertVec n := PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0
  have hG := faceProfileGradient_hasFDerivAt i s ε x0 x
  have hG' : HasFDerivAt G (fderiv ℝ G x) x := by
    rw [hG.fderiv]
    exact hG
  have hscaled (y : PParabolic.Space n) :
      PParabolic.Equation.pFlux p (q • G y) = q^(p.val-1) • PParabolic.Equation.pFlux p (G y) :=
    PParabolic.Equation.Internal.LocalEnergy.Scaling.pFlux_smul_pos p hq (G y)
  have hcoorddiff (k : Fin n) :
      DifferentiableAt ℝ (fun y : PParabolic.Space n => PParabolic.Equation.pFlux p (G y) k) x := by
    have hp := (pFlux_contDiffAt_nonzero p (G x) hgrad).differentiableAt (by norm_num)
    have hcomp : HasFDerivAt (fun y => PParabolic.Equation.pFlux p (G y))
        ((fderiv ℝ (PParabolic.Equation.pFlux p) (G x)).comp (fderiv ℝ G x)) x :=
      hp.hasFDerivAt.comp x hG'
    let ev : PParabolic.HilbertVec n →L[ℝ] ℝ :=
      PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) k
    have hscalar : HasFDerivAt (fun y : PParabolic.Space n => PParabolic.Equation.pFlux p (G y) k)
        (ev.comp ((fderiv ℝ (PParabolic.Equation.pFlux p) (G x)).comp (fderiv ℝ G x))) x :=
      ev.hasFDerivAt.comp x hcomp
    exact hscalar.differentiableAt
  have hterm (k : Fin n) :
      fderiv ℝ (fun y => PParabolic.Equation.pFlux p (q • G y) k) x (PParabolic.FunctionSpaces.Internal.basisVec k) =
        q^(p.val-1) * fderiv ℝ (fun y => PParabolic.Equation.pFlux p (G y) k) x (PParabolic.FunctionSpaces.Internal.basisVec k) := by
    have hfun : (fun y : PParabolic.Space n => PParabolic.Equation.pFlux p (q • G y) k) =
        (fun y => q^(p.val-1) * PParabolic.Equation.pFlux p (G y) k) := by
      funext y
      rw [hscaled y]
      simp only [PiLp.smul_apply, smul_eq_mul]
    rw [hfun, fderiv_const_mul (hcoorddiff k) (q^(p.val-1))]
    simp only [smul_apply, smul_eq_mul]
  calc
    _ = ∑ k : Fin n, q^(p.val-1) *
        fderiv ℝ (fun y => PParabolic.Equation.pFlux p (G y) k) x (PParabolic.FunctionSpaces.Internal.basisVec k) := by
          apply Finset.sum_congr rfl
          intro k _
          exact hterm k
    _ = q^(p.val-1) * ∑ k : Fin n,
        fderiv ℝ (fun y => PParabolic.Equation.pFlux p (G y) k) x (PParabolic.FunctionSpaces.Internal.basisVec k) := by
          rw [Finset.mul_sum]

/-- The literal gradient of a positive multiple of the smooth source
profile is the same multiple of its coordinate gradient. -/
private theorem faceProfile_scaled_gradient_eq {n : ℕ} (i : Fin n) (s ε : ℝ)
    (x0 x : PParabolic.Space n) (q : ℝ) (hε : 0 < ε) :
    PParabolic.HilbertVec.ofVec (fun j => fderiv ℝ
      (fun y => q * PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε y) x (PParabolic.FunctionSpaces.Internal.basisVec j)) =
        q • PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 x := by
  have hdiff : DifferentiableAt ℝ (PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε) x :=
    (faceExponentialProfile_smooth_positive i s x0 ε hε).1.differentiable
      (by norm_num) x
  apply PiLp.ext
  intro j
  change fderiv ℝ (fun y => q * PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε y)
      x (PParabolic.FunctionSpaces.Internal.basisVec j) = q * PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 x j
  rw [fderiv_const_mul hdiff q]
  simp only [smul_apply, smul_eq_mul]
  have hcoord := congrArg (fun v : PParabolic.HilbertVec n => v j)
    (faceProfileGradient_eq_derivative i s ε x0 x)
  simpa only [PParabolic.HilbertVec.ofVecL_apply, PiLp.toLp_apply] using
    (congrArg (fun r : ℝ => q*r) hcoord).symm

/-- Scaling the source profile by a positive constant scales its classical
divergence by the p-homogeneous factor. -/
private theorem faceProfile_scaled_divergence {n : ℕ} (p : PParabolic.Exponent)
    (i : Fin n) (s ε : ℝ) (x0 x : PParabolic.Space n) (q : ℝ)
    (hq : 0 < q) (hε : 0 < ε)
    (hgrad : PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 x ≠ 0) :
    (∑ k : Fin n, fderiv ℝ
      (fun y => PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (fun j =>
        fderiv ℝ (fun z => q * PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε z) y
          (PParabolic.FunctionSpaces.Internal.basisVec j))) k) x (PParabolic.FunctionSpaces.Internal.basisVec k)) =
      q^(p.val-1) *
        (∑ k : Fin n, fderiv ℝ
          (fun y => PParabolic.Equation.pFlux p (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 y) k) x
            (PParabolic.FunctionSpaces.Internal.basisVec k)) := by
  let G : PParabolic.Space n → PParabolic.HilbertVec n := PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0
  have hscale (y : PParabolic.Space n) :
      PParabolic.HilbertVec.ofVec (fun j => fderiv ℝ
        (fun z => q * PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε z) y (PParabolic.FunctionSpaces.Internal.basisVec j)) =
          q • G y := by
    simpa only [G] using faceProfile_scaled_gradient_eq i s ε x0 y q hε
  have hfun (k : Fin n) :
      (fun y : PParabolic.Space n => PParabolic.Equation.pFlux p
        (PParabolic.HilbertVec.ofVec (fun j : Fin n =>
          fderiv ℝ (fun z => q * PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε z) y
            (PParabolic.FunctionSpaces.Internal.basisVec j))) k) =
      (fun y : PParabolic.Space n => PParabolic.Equation.pFlux p (q • G y) k) := by
    funext y
    rw [hscale]
  calc
    _ = ∑ k : Fin n, fderiv ℝ (fun y => PParabolic.Equation.pFlux p (q • G y) k) x
          (PParabolic.FunctionSpaces.Internal.basisVec k) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [hfun k]
    _ = q^(p.val-1) *
        ∑ k : Fin n, fderiv ℝ (fun y => PParabolic.Equation.pFlux p (G y) k) x
          (PParabolic.FunctionSpaces.Internal.basisVec k) :=
          faceProfile_divergence_scale p i s ε x0 x q hq (by simpa [G] using hgrad)

/-- Normalize the actual source profile on the compact part of the closed box
outside the prescribed centered ball, retaining strict p-superharmonicity. -/
private theorem DD32_strictness {n : ℕ} (p : PParabolic.Exponent)
    (lo hi x0 : PParabolic.Space n) (hbox : ∀ j, lo j < hi j)
    (hx0 : x0 ∈ frontier (PParabolic.Analysis.Comparison.spatialBox lo hi))
    (R : ℝ) (hR : 0 < R) :
    ∃ (i : Fin n) (s H ε μ c₀ c : ℝ),
      (s = -1 ∨ s = 1) ∧ 0 < H ∧ 0 < ε ∧ 0 < μ ∧
      (((closure (PParabolic.Analysis.Comparison.spatialBox lo hi) \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R).Nonempty ∧
        ∃ m : ℝ, 0 < m ∧ μ = max 1 m⁻¹ ∧
          (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R,
            m ≤ PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε x) ∧
          ∃ y, y ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R ∧
            m = PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε y) ∨
        (¬(closure (PParabolic.Analysis.Comparison.spatialBox lo hi) \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R).Nonempty ∧ μ = 1)) ∧
      0 < c₀ ∧ c₀ = (p.val-1)*Real.exp (-(p.val-1)*H)/2 ∧
      0 < c ∧ c = μ^(p.val-1)*c₀ ∧
      (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi),
        0 ≤ PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε x) ∧
      PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε x0 = 0 ∧
      (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi), x ≠ x0 →
        0 < PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε x) ∧
      (∀ x : PParabolic.Space n,
        PParabolic.HilbertVec.ofVec (fun j => fderiv ℝ
          (fun y => μ * PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε y) x (PParabolic.FunctionSpaces.Internal.basisVec j)) =
            μ • PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε x0 x) ∧
      (∀ ξ : PParabolic.HilbertVec n,
        PParabolic.Equation.pFlux p (μ • ξ) = μ^(p.val-1) • PParabolic.Equation.pFlux p ξ) ∧
      ContDiff ℝ (⊤ : ℕ∞)
        (fun x => μ * PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε x) ∧
      (μ * PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε x0 = 0) ∧
      (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi), x ≠ x0 →
        0 < μ * PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε x) ∧
      (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R,
        1 ≤ μ * PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε x) ∧
      (∀ x ∈ PParabolic.Analysis.Comparison.spatialBox lo hi,
        (∑ k : Fin n, fderiv ℝ (fun y : PParabolic.Space n =>
          PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (fun j =>
            fderiv ℝ (fun z => μ * PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε z) y
              (PParabolic.FunctionSpaces.Internal.basisVec j))) k) x (PParabolic.FunctionSpaces.Internal.basisVec k)) ≤ -c) ∧
      (∀ x ∈ PParabolic.Analysis.Comparison.spatialBox lo hi,
        PParabolic.HilbertVec.ofVec (fun j => fderiv ℝ
          (fun y => μ * PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε y) x (PParabolic.FunctionSpaces.Internal.basisVec j)) ≠ 0) := by
  obtain ⟨i,s,H,δ,ε₀,c₀,hs,hH,hδ,hε,hε₀δ,hcEq,hslab,hgrad,
      _hdiv,_hzero,_hbaseline,hflux,_hformula,_hcontinuous⟩ :=
    DD32_flux_calculation p lo hi x0 hbox hx0
  obtain ⟨hprofSmooth,hprofZero,hprofPositive⟩ :=
    faceExponentialProfile_smooth_positive i s x0 ε₀ hε
  let K : Set (PParabolic.Space n) := closure (PParabolic.Analysis.Comparison.spatialBox lo hi) \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R
  have hKclosed : IsClosed K := by
    change IsClosed (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ∩ (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R)ᶜ)
    exact isClosed_closure.inter (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 R).isClosed_compl
  have hKcompact : IsCompact K :=
    (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).of_isClosed_subset hKclosed
      (by intro x hx; exact hx.1)
  have hscaleChoice : ∃ μ : ℝ, 1 ≤ μ ∧ (∀ x ∈ K,
      1 ≤ μ * PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε₀ x) ∧
      ((K.Nonempty ∧ ∃ m : ℝ, 0 < m ∧ μ = max 1 m⁻¹ ∧
        (∀ x ∈ K, m ≤ PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε₀ x) ∧
        ∃ y, y ∈ K ∧ m = PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε₀ y) ∨
       (¬K.Nonempty ∧ μ = 1)) := by
    by_cases hKne : K.Nonempty
    · obtain ⟨y,hy,hmin⟩ := hKcompact.exists_isMinOn hKne hprofSmooth.continuous.continuousOn
      have hyne : y ≠ x0 := by
        intro hyx
        subst y
        apply hy.2
        change PParabolic.spatialLength (x0-x0) < R
        simpa [PParabolic.Analysis.spatialLength_eq_norm] using hR
      let m := PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε₀ y
      have hm : 0 < m := by
        dsimp [m]
        exact hprofPositive y (hslab y hy.1).1 hyne
      let μ := max 1 m⁻¹
      have hμ : 1 ≤ μ := le_max_left _ _
      have hμm : 1 ≤ μ*m := by
        calc
          1 = m⁻¹*m := by field_simp [ne_of_gt hm]
          _ ≤ μ*m := mul_le_mul_of_nonneg_right (le_max_right _ _) hm.le
      refine ⟨μ,hμ,?_,?_⟩
      · intro x hx
        have hminx : m ≤ PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε₀ x := hmin hx
        calc
          1 ≤ μ*m := hμm
          _ ≤ μ*PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε₀ x :=
            mul_le_mul_of_nonneg_left hminx (le_trans zero_le_one hμ)
      · refine Or.inl ⟨hKne,m,hm,rfl,?_,y,hy,rfl⟩
        exact hmin
    · refine ⟨1,le_rfl,?_,?_⟩
      · intro x hx
        exact (hKne ⟨x,hx⟩).elim
      · exact Or.inr ⟨hKne,rfl⟩
  obtain ⟨μ,hμ,hμK,hμrule⟩ := hscaleChoice
  have hμpos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ
  let bcap : PParabolic.Space n → ℝ := fun x => μ * PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε₀ x
  have hbSmooth : ContDiff ℝ (⊤ : ℕ∞) bcap :=
    contDiff_const.mul hprofSmooth
  have hbzero : bcap x0 = 0 := by simp [bcap, hprofZero]
  have hbpositive : ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi), x ≠ x0 → 0 < bcap x := by
    intro x hx hne
    exact mul_pos hμpos (hprofPositive x (hslab x hx).1 hne)
  have hbfar : ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R, 1 ≤ bcap x := by
    intro x hx
    exact hμK x hx
  let c : ℝ := μ^(p.val-1)*c₀
  have hc0pos : 0 < c₀ := by
    rw [hcEq]
    exact div_pos (mul_pos (by linarith [p.one_lt]) (Real.exp_pos _)) (by norm_num)
  have hcpos : 0 < c := by
    dsimp [c]
    exact mul_pos (Real.rpow_pos_of_pos hμpos _) hc0pos
  have hsourceNonneg : ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi),
      0 ≤ PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε₀ x := by
    intro x hx
    by_cases hne : x ≠ x0
    · exact (hprofPositive x (hslab x hx).1 hne).le
    · have heq : x = x0 := not_ne_iff.mp hne
      subst x
      rw [hprofZero]
  have hsourcePositive : ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi), x ≠ x0 →
      0 < PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε₀ x := by
    intro x hx hne
    exact hprofPositive x (hslab x hx).1 hne
  have hscaledGradient (x : PParabolic.Space n) :
      PParabolic.HilbertVec.ofVec (fun j => fderiv ℝ
        (fun y => μ * PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε₀ y) x (PParabolic.FunctionSpaces.Internal.basisVec j)) =
          μ • PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε₀ x0 x :=
    faceProfile_scaled_gradient_eq i s ε₀ x0 x μ hε
  have hfluxHomogeneity (ξ : PParabolic.HilbertVec n) :
      PParabolic.Equation.pFlux p (μ • ξ) = μ^(p.val-1) • PParabolic.Equation.pFlux p ξ :=
    PParabolic.Equation.Internal.LocalEnergy.Scaling.pFlux_smul_pos p hμpos ξ
  have hdiv (x : PParabolic.Space n) (hx : x ∈ PParabolic.Analysis.Comparison.spatialBox lo hi) :
      (∑ k : Fin n, fderiv ℝ (fun y : PParabolic.Space n =>
        PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (fun j =>
          fderiv ℝ bcap y (PParabolic.FunctionSpaces.Internal.basisVec j))) k) x (PParabolic.FunctionSpaces.Internal.basisVec k)) ≤
          -c := by
    have hxc : x ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) := subset_closure hx
    have hg : PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε₀ x0 x ≠ 0 := by
      apply norm_pos_iff.mp
      exact lt_of_lt_of_le (by positivity) (hgrad ε₀ (le_of_lt hε)
        hε₀δ x hxc)
    have hbase : (∑ k : Fin n, fderiv ℝ
        (fun y => PParabolic.Equation.pFlux p (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε₀ x0 y) k)
        x (PParabolic.FunctionSpaces.Internal.basisVec k)) ≤ -c₀ := by
      rw [← faceProfileLaplacianDensity_eq_divergence p i s ε₀ x0 x hg]
      exact hflux ε₀ (le_of_lt hε) le_rfl x hxc
    have hscaled := faceProfile_scaled_divergence p i s ε₀ x0 x μ hμpos hε hg
    have hmul : 0 ≤ μ^(p.val-1) := Real.rpow_nonneg hμpos.le _
    have hscaled' :
        (∑ k : Fin n, fderiv ℝ (fun y : PParabolic.Space n =>
          PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (fun j =>
            fderiv ℝ bcap y (PParabolic.FunctionSpaces.Internal.basisVec j))) k) x (PParabolic.FunctionSpaces.Internal.basisVec k)) =
          μ^(p.val-1) * (∑ k : Fin n, fderiv ℝ
            (fun y => PParabolic.Equation.pFlux p (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε₀ x0 y) k)
            x (PParabolic.FunctionSpaces.Internal.basisVec k)) := by
      simpa [bcap] using hscaled
    calc
      _ = μ^(p.val-1) * (∑ k : Fin n, fderiv ℝ
          (fun y => PParabolic.Equation.pFlux p (PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε₀ x0 y) k)
          x (PParabolic.FunctionSpaces.Internal.basisVec k)) := hscaled'
      _ ≤ μ^(p.val-1) * -c₀ :=
        mul_le_mul_of_nonneg_left hbase hmul
      _ = -c := by dsimp [c]; ring
  refine ⟨i,s,H,ε₀,μ,c₀,c,hs,hH,hε,hμpos,?_,hc0pos,hcEq,
    hcpos,?_,hsourceNonneg,hprofZero,hsourcePositive,hscaledGradient,
    hfluxHomogeneity,hbSmooth,hbzero,hbpositive,hbfar,?_,?_⟩
  · rcases hμrule with hrule | hrule
    · rcases hrule with ⟨hKne,m,hm,hμeq,hmin,hy⟩
      left
      refine ⟨hKne,m,hm,?_,?_,?_⟩
      · simpa [K] using hμeq
      · simpa [K, PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile] using hmin
      · rcases hy with ⟨y,hyK,hmy⟩
        exact ⟨y,by simpa [K] using hyK, by simpa [PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile] using hmy⟩
    · rcases hrule with ⟨hKne,hμeq⟩
      right
      exact ⟨by simpa [K] using hKne,hμeq⟩
  · rfl
  · intro x hx
    exact hdiv x hx
  · intro x hx
    have hxcl : x ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) := subset_closure hx
    have hbase : PParabolic.Dirichlet.Internal.Comparison.faceProfileGradient i s ε₀ x0 x ≠ 0 := by
      apply norm_pos_iff.mp
      exact lt_of_lt_of_le (by positivity)
        (hgrad ε₀ (le_of_lt hε) hε₀δ x hxcl)
    rw [faceProfile_scaled_gradient_eq i s ε₀ x0 x μ hε]
    exact smul_ne_zero hμpos.ne' hbase

/-- The classical divergence bound implies the lower weak-flux bound against
every nonnegative compact smooth spatial test. -/
private theorem dd32_spatial_flux_test_lower {n : ℕ} (p : PParabolic.Exponent)
    (f : PParabolic.Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hGne : ∀ x ∈ D,
      PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)) ≠ 0)
    (c : ℝ) (hdiv : ∀ x ∈ D,
      (∑ i : Fin n, fderiv ℝ
        (fun y => PParabolic.Equation.pFlux p
          (PParabolic.HilbertVec.ofVec (fun j => fderiv ℝ f y (PParabolic.FunctionSpaces.Internal.basisVec j))) i)
        x (PParabolic.FunctionSpaces.Internal.basisVec i)) ≤ -c)
    (ψ : PParabolic.Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ D)
    (hψpos : ∀ x, 0 ≤ ψ x) :
    c * ∫ x in D, ψ x ≤ ∫ x in D,
      inner ℝ (PParabolic.Equation.pFlux p
        (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i))))
        (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i))) := by
  let G : PParabolic.Space n → PParabolic.HilbertVec n := fun x =>
    PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i))
  have hcoords : ContDiff ℝ 1 (fun x : PParabolic.Space n => fun i : Fin n =>
      fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
    apply contDiff_pi.mpr
    intro i
    have hdegree : (1 : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) := by
      change ((1 + 1 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)
      exact WithTop.coe_le_coe.mpr le_top
    have hdf := hf.contDiff_fderiv_apply (m := (1 : ℕ∞ω)) hdegree
    have hp : ContDiff ℝ 1 (fun x : PParabolic.Space n => (x, PParabolic.FunctionSpaces.Internal.basisVec i)) :=
      contDiff_id.prodMk contDiff_const
    exact hdf.comp hp
  have hGc : ContDiff ℝ 1 G := by
    dsimp [G]
    exact (PParabolic.HilbertVec.ofVecL n).contDiff.comp hcoords
  have hfluxC (i : Fin n) (x : PParabolic.Space n) (hx : x ∈ D) :
      ContDiffAt ℝ 1 (fun y => PParabolic.Equation.pFlux p (G y) i) x := by
    have hg := hGne x hx
    have hcomp : ContDiffAt ℝ 1 (fun y => PParabolic.Equation.pFlux p (G y)) x :=
      (pFlux_contDiffAt_nonzero p (G x) hg).comp x hGc.contDiffAt
    exact (contDiffAt_piLp 2).mp hcomp i
  have hweak (i : Fin n) : PParabolic.FunctionSpaces.HasWeakGradientOn D
      (fun x => PParabolic.Equation.pFlux p (G x) i)
      (fun x j => fderiv ℝ (fun y => PParabolic.Equation.pFlux p (G y) i) x (PParabolic.FunctionSpaces.Internal.basisVec j)) :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.local_contDiff_hasWeakGradient D
      (fun x => PParabolic.Equation.pFlux p (G x) i) (fun x hx => hfluxC i x hx)
  have hpart (i : Fin n) :
      (∫ x in D, PParabolic.Equation.pFlux p (G x) i * fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
        -(∫ x in D,
          fderiv ℝ (fun y => PParabolic.Equation.pFlux p (G y) i) x (PParabolic.FunctionSpaces.Internal.basisVec i) * ψ x) :=
    hweak i i ψ hψ hcψ hsψ
  have hinner (x : PParabolic.Space n) :
      inner ℝ (PParabolic.Equation.pFlux p (G x))
        (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i))) =
      ∑ i : Fin n, PParabolic.Equation.pFlux p (G x) i * fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hfluxLInt (i : Fin n) :
      Integrable (fun x => PParabolic.Equation.pFlux p (G x) i * fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i))
        (volume.restrict D) := by
    have hψd : Continuous (fun x => fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hfc : ∀ x ∈ tsupport ψ, ContinuousAt (fun y => PParabolic.Equation.pFlux p (G y) i) x :=
      fun x hx => (hfluxC i x (hsψ hx)).continuousAt
    have hleft := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.continuous_mul_of_continuousAt_tsupport
      (fun x => PParabolic.Equation.pFlux p (G x) i) (fun x => fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i))
      hψd (fun x hx => hfc x (tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i) hx))
    exact (hleft.integrable_of_hasCompactSupport
      (hcψ.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i)).mul_left).mono_measure
        Measure.restrict_le_self
  have hfluxRInt (i : Fin n) :
      Integrable (fun x => fderiv ℝ (fun y => PParabolic.Equation.pFlux p (G y) i) x
        (PParabolic.FunctionSpaces.Internal.basisVec i) * ψ x) (volume.restrict D) := by
    have hdc : ∀ x ∈ tsupport ψ,
        ContinuousAt (fun y => fderiv ℝ (fun z => PParabolic.Equation.pFlux p (G z) i) y
          (PParabolic.FunctionSpaces.Internal.basisVec i)) x := by
      intro x hx
      exact ((hfluxC i x (hsψ hx)).continuousAt_fderiv one_ne_zero).clm_apply
        continuousAt_const
    have hprod := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.continuous_mul_of_continuousAt_tsupport
      (fun y => fderiv ℝ (fun z => PParabolic.Equation.pFlux p (G z) i) y (PParabolic.FunctionSpaces.Internal.basisVec i))
      ψ hψ.continuous hdc
    exact (hprod.integrable_of_hasCompactSupport hcψ.mul_left).mono_measure
      Measure.restrict_le_self
  have hfluxLIntSum : Integrable
      (fun x => ∑ i : Fin n, PParabolic.Equation.pFlux p (G x) i * fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i))
      (volume.restrict D) :=
    integrable_finsetSum Finset.univ (fun i _ => hfluxLInt i)
  have hfluxRIntSum : Integrable
      (fun x => ∑ i : Fin n,
        fderiv ℝ (fun y => PParabolic.Equation.pFlux p (G y) i) x (PParabolic.FunctionSpaces.Internal.basisVec i) * ψ x)
      (volume.restrict D) :=
    integrable_finsetSum Finset.univ (fun i _ => hfluxRInt i)
  have hψInt : Integrable ψ (volume.restrict D) :=
    (hψ.continuous.integrable_of_hasCompactSupport hcψ).mono_measure
      Measure.restrict_le_self
  have hsumParts :
      (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (G x))
        (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i)))) =
        -(∫ x in D,
          (∑ i : Fin n, fderiv ℝ
            (fun y => PParabolic.Equation.pFlux p (G y) i) x (PParabolic.FunctionSpaces.Internal.basisVec i)) * ψ x) := by
    calc
      _ = ∫ x in D, ∑ i : Fin n,
          PParabolic.Equation.pFlux p (G x) i * fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
            apply setIntegral_congr_ae
            · exact hD.measurableSet
            · filter_upwards [] with x _
              exact hinner x
      _ = ∑ i : Fin n, ∫ x in D,
          PParabolic.Equation.pFlux p (G x) i * fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
            rw [integral_finsetSum Finset.univ (fun i _ => hfluxLInt i)]
      _ = ∑ i : Fin n, -(∫ x in D,
          fderiv ℝ (fun y => PParabolic.Equation.pFlux p (G y) i) x (PParabolic.FunctionSpaces.Internal.basisVec i) * ψ x) := by
            apply Finset.sum_congr rfl
            intro i _
            exact hpart i
      _ = -(∫ x in D, ∑ i : Fin n,
          fderiv ℝ (fun y => PParabolic.Equation.pFlux p (G y) i) x (PParabolic.FunctionSpaces.Internal.basisVec i) * ψ x) := by
            rw [Finset.sum_neg_distrib, ← integral_finsetSum Finset.univ
              (fun i _ => hfluxRInt i)]
      _ = -(∫ x in D, (∑ i : Fin n,
          fderiv ℝ (fun y => PParabolic.Equation.pFlux p (G y) i) x (PParabolic.FunctionSpaces.Internal.basisVec i)) * ψ x) := by
            congr 1
            apply setIntegral_congr_ae
            · exact hD.measurableSet
            · filter_upwards [] with x _
              rw [Finset.sum_mul]
  have hdivPoint (x : PParabolic.Space n) :
      (∑ i : Fin n, fderiv ℝ
        (fun y => PParabolic.Equation.pFlux p (G y) i) x (PParabolic.FunctionSpaces.Internal.basisVec i)) * ψ x ≤ -c*ψ x := by
    by_cases hx : x ∈ D
    · exact mul_le_mul_of_nonneg_right (hdiv x hx) (hψpos x)
    · have hz : ψ x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hx (hsψ h))
      simp [hz]
  have hdivInt : Integrable
      (fun x => (∑ i : Fin n, fderiv ℝ
        (fun y => PParabolic.Equation.pFlux p (G y) i) x (PParabolic.FunctionSpaces.Internal.basisVec i)) * ψ x)
      (volume.restrict D) := by
    have heq : (fun x => ∑ i : Fin n,
        fderiv ℝ (fun y => PParabolic.Equation.pFlux p (G y) i) x (PParabolic.FunctionSpaces.Internal.basisVec i) * ψ x) =
        (fun x => (∑ i : Fin n, fderiv ℝ
          (fun y => PParabolic.Equation.pFlux p (G y) i) x (PParabolic.FunctionSpaces.Internal.basisVec i)) * ψ x) := by
      funext x
      rw [Finset.sum_mul]
    simpa only [Finset.sum_mul] using hfluxRIntSum
  have hmono := integral_mono_ae hdivInt (hψInt.const_mul (-c))
    (ae_of_all _ hdivPoint)
  have hmono' :
      (∫ x in D, (∑ i : Fin n, fderiv ℝ
        (fun y => PParabolic.Equation.pFlux p (G y) i) x (PParabolic.FunctionSpaces.Internal.basisVec i)) * ψ x) ≤
        -c * ∫ x in D, ψ x := by
    calc
      _ ≤ ∫ x in D, -c * ψ x := hmono
      _ = -c * ∫ x in D, ψ x := by rw [integral_const_mul]
  rw [hsumParts]
  linarith

private theorem dd32_scaled_negative_flux_test_bound {n : ℕ} (p : PParabolic.Exponent)
    (f : PParabolic.Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hGne : ∀ x ∈ D,
      PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)) ≠ 0)
    (c : ℝ) (hdiv : ∀ x ∈ D,
      (∑ i : Fin n, fderiv ℝ
        (fun y => PParabolic.Equation.pFlux p
          (PParabolic.HilbertVec.ofVec (fun j => fderiv ℝ f y (PParabolic.FunctionSpaces.Internal.basisVec j))) i)
        x (PParabolic.FunctionSpaces.Internal.basisVec i)) ≤ -c)
    (A : ℝ) (hA : 0 ≤ A)
    (ψ : PParabolic.Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ D)
    (hψpos : ∀ x, 0 ≤ ψ x) :
    (∫ x in D, inner ℝ
      (PParabolic.Equation.pFlux p (-(A • PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)))))
      (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i)))) ≤
      -(A^(p.val-1)*c) * ∫ x in D, ψ x := by
  have hbase := dd32_spatial_flux_test_lower p f hf D hD hGne c hdiv
    ψ hψ hcψ hsψ hψpos
  have hpow : 0 ≤ A^(p.val-1) := Real.rpow_nonneg hA _
  have hscale (x : PParabolic.Space n) : PParabolic.Equation.pFlux p
      (-(A • PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)))) =
        -(A^(p.val-1) • PParabolic.Equation.pFlux p
          (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)))) := by
    have hodd (v : PParabolic.HilbertVec n) : PParabolic.Equation.pFlux p (-v) = -PParabolic.Equation.pFlux p v := by
      simp only [PParabolic.Equation.pFlux, norm_neg, smul_neg]
    rw [hodd, PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.pFlux_smul_nonneg p hA]
  have hpoint (x : PParabolic.Space n) : inner ℝ
      (PParabolic.Equation.pFlux p (-(A • PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)))))
      (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i))) =
        -A^(p.val-1) * inner ℝ
          (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i))))
          (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i))) := by
    rw [hscale]
    simp only [inner_neg_left, real_inner_smul_left]
    ring
  calc
    _ = -(A^(p.val-1) * ∫ x in D, inner ℝ
        (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i))))
        (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i)))) := by
          rw [integral_congr_ae (Eventually.of_forall hpoint), integral_const_mul]
          ring
    _ ≤ -(A^(p.val-1) * (c * ∫ x in D, ψ x)) :=
      neg_le_neg (mul_le_mul_of_nonneg_left hbase hpow)
    _ = -(A^(p.val-1)*c) * ∫ x in D, ψ x := by ring

private theorem dd32_lateralTimeBarrier_hasEnergyOn {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q) (M A L t0 a d : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a d
      (fun z => M + A*b.toFun z.1 + L*|z.2-t0|)
      (fun z => A • PParabolic.HilbertVec.ofVec (b.grad z.1)) := by
  let w : PParabolic.Space n → ℝ := fun x => -A*b.toFun x
  let Gw : PParabolic.Space n → PParabolic.Space n := fun x i => -A*b.grad x i
  have hw : MemLp w p.q (volume.restrict D) := by
    simpa [w, mul_comm] using (b.memLp.neg).const_mul A
  have hGw : MemLp (fun x => PParabolic.HilbertVec.ofVec (Gw x)) p.q (volume.restrict D) := by
    apply MemLp.of_eval_piLp
    intro i
    simpa [Gw, mul_comm] using (b.gradMemLp i).neg.const_mul A
  have hgradw : PParabolic.FunctionSpaces.HasWeakGradientOn D w Gw := by
    simpa only [w, Gw, Pi.smul_apply, smul_eq_mul, neg_one_mul, mul_neg, neg_mul] using
      PParabolic.FunctionSpaces.Internal.weakGradient_smul (-A) b.hasWeakGradient
  have hbase := PParabolic.Elliptic.Internal.Comparison.affine_stationary_energy_interval p D ho hb w
    (fun x => PParabolic.HilbertVec.ofVec (Gw x)) hw hGw hgradw 0 0 a d
  let k : ℝ → ℝ := fun t => M + L*(|t-t0|)
  let ν : Measure ℝ := volume.restrict (Ioo a d)
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hkcont : Continuous k := by
    change Continuous (fun t => M + L*abs (t-t0))
    fun_prop
  let C := abs M + abs L * (abs a + abs d + abs t0)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hk : MemLp k p.q ν := by
    apply MemLp.of_bound hkcont.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs]
    have htab : abs t ≤ abs a + abs d := by
      by_cases ht0 : 0 ≤ t
      · calc
          abs t = t := abs_of_nonneg ht0
          _ ≤ d := ht.2.le
          _ = abs d := (abs_of_nonneg (ht0.trans ht.2.le)).symm
          _ ≤ abs a + abs d := le_add_of_nonneg_left (abs_nonneg a)
      · have ha0 : a ≤ 0 := ht.1.le.trans (le_of_not_ge ht0)
        calc
          abs t = -t := abs_of_nonpos (le_of_not_ge ht0)
          _ ≤ -a := neg_le_neg ht.1.le
          _ = abs a := (abs_of_nonpos ha0).symm
          _ ≤ abs a + abs d := le_add_of_nonneg_right (abs_nonneg d)
    have htbound : abs (t-t0) ≤ abs a + abs d + abs t0 := by
      have hsum : abs t + abs t0 ≤ abs a + abs d + abs t0 := by
        simpa [add_assoc] using add_le_add_left htab (abs t0)
      calc
        abs (t-t0) ≤ abs t + abs t0 := by simpa [abs_zero, abs_neg] using abs_sub_le t 0 t0
        _ ≤ abs a + abs d + abs t0 := hsum
    calc
      abs (M + L*(abs (t-t0))) ≤ abs M + abs (L*(abs (t-t0))) := abs_add_le _ _
      _ = abs M + abs L*abs (t-t0) := by rw [abs_mul, abs_abs]
      _ ≤ C := by
        change abs M + abs L*abs (t-t0) ≤ abs M + abs L*(abs a + abs d + abs t0)
        exact add_le_add_right (mul_le_mul_of_nonneg_left htbound (abs_nonneg L)) (abs M)
  have hkProd : MemLp (fun z : PParabolic.Space n × ℝ => k z.2) p.q
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d) := by
    change MemLp (fun z : PParabolic.Space n × ℝ => k z.2) p.q
      ((volume.restrict D).prod ν)
    exact hk.comp_snd (volume.restrict D)
  have hbase' : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a d
      (fun z => A*b.toFun z.1) (fun z => A • PParabolic.HilbertVec.ofVec (b.grad z.1)) := by
    have hv : (fun z : PParabolic.Space n × ℝ => 0-w z.1+0*z.2) =
        (fun z => A*b.toFun z.1) := by
      funext z
      simp [w]
    have hg : (fun z : PParabolic.Space n × ℝ => -PParabolic.HilbertVec.ofVec (Gw z.1)) =
        (fun z => A • PParabolic.HilbertVec.ofVec (b.grad z.1)) := by
      funext z
      apply PiLp.ext
      intro i
      simp [Gw, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨hbase.value_memLp.ae_eq (Eventually.of_forall (fun z => congrFun hv z)),
      hbase.gradient_memLp.ae_eq (Eventually.of_forall (fun z => congrFun hg z)),?_⟩
    filter_upwards [hbase.weakGradient] with t ht
    have hv' : ∀ x, 0-w x+0*t = A*b.toFun x := by
      intro x
      simp [w]
    have hg' : ∀ i : Fin n,
        ∀ x, (-PParabolic.HilbertVec.ofVec (Gw x)) i = (A • PParabolic.HilbertVec.ofVec (b.grad x)) i := by
      intro i x
      exact congrArg (fun v : PParabolic.HilbertVec n => v i) (congrFun hg (x,0))
    exact ((PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := ht) (Eventually.of_forall hv')
      (fun i => Eventually.of_forall (hg' i))))
  have hvalue := hbase'.value_memLp.add hkProd
  have hvalueEq : (fun z : PParabolic.Space n × ℝ => A*b.toFun z.1 + k z.2) =
      (fun z => M + A*b.toFun z.1 + L*(abs (z.2-t0))) := by
    funext z
    simp [k]
    ring
  refine ⟨hvalue.ae_eq (Eventually.of_forall (fun z => congrFun hvalueEq z)),
    hbase'.gradient_memLp,?_⟩
  filter_upwards [hbase'.weakGradient] with t ht
  have hsum := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp ho p
    (b.memLp.const_mul A) (memLp_const (k t))
    (fun i => (b.gradMemLp i).const_mul A) (fun _ => MemLp.zero)
    (PParabolic.FunctionSpaces.Internal.weakGradient_smul A b.hasWeakGradient) (PParabolic.Equation.Internal.LocalEnergy.Weak.weakGradient_const D (k t))
  have hfun : (fun x : PParabolic.Space n => A*b.toFun x+k t) =
      (fun x => M+A*b.toFun x+L*|t-t0|) := by
    funext x
    simp [k]
    ring
  rw [hfun] at hsum
  simpa [Pi.smul_apply, smul_eq_mul] using hsum

private theorem dd32_lateralTimeBarrier_time_pairing {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q) (M A L t0 a d : ℝ)
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a d))
    (hφpos : ∀ y, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) y) :
    (∫ z, -(M + A*b.toFun z.1 + L*abs (z.2-t0)) *
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z
      ∂(volume.restrict D).prod volume) =
      L * ∫ z, (if z.2 < t0 then (-1 : ℝ) else 1) * (φ : PParabolic.Space n × ℝ → ℝ) z
        ∂(volume.restrict D).prod volume ∧
    -(∫ z, (φ : PParabolic.Space n × ℝ → ℝ) z ∂(volume.restrict D).prod volume) ≤
      ∫ z, (if z.2 < t0 then (-1 : ℝ) else 1) * (φ : PParabolic.Space n × ℝ → ℝ) z
        ∂(volume.restrict D).prod volume := by
  let w : PParabolic.Space n → ℝ := fun x => -A*b.toFun x
  let Gw : PParabolic.Space n → PParabolic.Space n := fun x i => -A*b.grad x i
  let G : PParabolic.Space n → PParabolic.HilbertVec n := fun x => PParabolic.HilbertVec.ofVec (Gw x)
  have hw : MemLp w p.q (volume.restrict D) := by
    simpa [w, mul_comm] using (b.memLp.neg).const_mul A
  have hG : MemLp G p.q (volume.restrict D) := by
    apply MemLp.of_eval_piLp
    intro i
    simpa [G, Gw, mul_comm] using (b.gradMemLp i).neg.const_mul A
  have hgradw : PParabolic.FunctionSpaces.HasWeakGradientOn D w Gw := by
    simpa only [w, Gw, Pi.smul_apply, smul_eq_mul, neg_one_mul, mul_neg, neg_mul] using
      PParabolic.FunctionSpaces.Internal.weakGradient_smul (-A) b.hasWeakGradient
  have hbaseEnergy := PParabolic.Elliptic.Internal.Comparison.affine_stationary_energy_interval p D ho hb w G hw hG hgradw 0 0 a d
  have hbaseTime := PParabolic.Elliptic.Internal.Comparison.affine_stationary_time_pairing p D ho hb w G hw hG hgradw 0 0 a d
    (φ : PParabolic.Space n × ℝ → ℝ) φ.property.1 φ.property.2.1 φ.property.2.2
  have hbaseTime' :
      (∫ z, -(A*b.toFun z.1) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (φ : PParabolic.Space n × ℝ → ℝ) z ∂(volume.restrict D).prod volume) = 0 := by
    simpa [w] using hbaseTime
  have hconstTime :
      (∫ z, (-M) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (φ : PParabolic.Space n × ℝ → ℝ) z ∂(volume.restrict D).prod volume) = 0 := by
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integral_const_mul_timeDerivative_eq_zero
      (φ.property.1.of_le (by simp)) φ.property.2.1 D (-M)
  have hs : tsupport (φ : PParabolic.Space n × ℝ → ℝ) ⊆ D ×ˢ Ioo a d := φ.property.2.2
  have htimeDerivativeInt : Integrable
      (fun z => -(A*b.toFun z.1) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (φ : PParabolic.Space n × ℝ → ℝ) z) ((volume.restrict D).prod volume) := by
    let : ENNReal.HolderConjugate p.q (ENNReal.ofReal p.conjugate) :=
      (Real.HolderConjugate.conjExponent p.one_lt).ennrealOfReal
    let : IsFiniteMeasure (volume.restrict (Ioo a d)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    let : IsFiniteMeasure (volume.restrict D) :=
      isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
    let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d) := inferInstanceAs
      (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a d))))
    have htd := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1
      (ENNReal.ofReal p.conjugate) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d)
    have hprod := hbaseEnergy.value_memLp.neg.integrable_mul htd
    have hprod' : Integrable (fun z => -(A*b.toFun z.1) *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z)
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d) := by
      apply hprod.congr
      filter_upwards [] with z
      simp [w]
    apply PParabolic.Elliptic.Internal.Comparison.integrable_full_time_of_slab (volume.restrict D) a d _ hprod'
    intro z hz
    have hd := fderiv_of_notMem_tsupport ℝ (fun hm => hz (hs hm).2)
    change -(A*b.toFun z.1) * fderiv ℝ (φ : PParabolic.Space n × ℝ → ℝ) z (0,1) = 0
    rw [hd, zero_apply, mul_zero]
  have hconstDerivativeInt : Integrable
      (fun z => (-M) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (φ : PParabolic.Space n × ℝ → ℝ) z) ((volume.restrict D).prod volume) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integrable_timeDerivative
      (φ.property.1.of_le (by simp)) φ.property.2.1 D).const_mul (-M)
  have htdContinuous : Continuous
      (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ)) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.continuous_timeDerivative
      (φ.property.1.of_le (by simp))
  have htdSupport : HasCompactSupport
      (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ)) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.hasCompactSupport_timeDerivative φ.property.2.1
  have habsTimeInt : Integrable
      (fun z => abs (z.2-t0) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (φ : PParabolic.Space n × ℝ → ℝ) z) ((volume.restrict D).prod volume) := by
    have hcont : Continuous (fun z : PParabolic.Space n × ℝ => abs (z.2-t0) *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z) :=
      (continuous_abs.comp (continuous_snd.sub continuous_const)).mul htdContinuous
    exact hcont.integrable_of_hasCompactSupport (htdSupport.mul_left)
  have hkinkTimeInt : Integrable
      (fun z => (-L) * (abs (z.2-t0) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (φ : PParabolic.Space n × ℝ → ℝ) z)) ((volume.restrict D).prod volume) :=
    habsTimeInt.const_mul (-L)
  let μD : Measure (PParabolic.Space n) := volume.restrict D
  have hphiInt : Integrable (φ : PParabolic.Space n × ℝ → ℝ) (μD.prod volume) := by
    have hwhole : Integrable (φ : PParabolic.Space n × ℝ → ℝ) (volume.prod volume) :=
      φ.property.1.continuous.integrable_of_hasCompactSupport φ.property.2.1
    exact hwhole.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  let step : ℝ → ℝ := fun t => if t < t0 then -1 else 1
  have hstep : Measurable step := by
    exact measurable_const.ite measurableSet_Iio measurable_const
  have hstepPhi : Integrable (fun z : PParabolic.Space n × ℝ => step z.2 *
      (φ : PParabolic.Space n × ℝ → ℝ) z) (μD.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun z : PParabolic.Space n × ℝ => step z.2 *
        (φ : PParabolic.Space n × ℝ → ℝ) z) (μD.prod volume) :=
      ((hstep.comp measurable_snd).mul φ.property.1.continuous.measurable).aestronglyMeasurable
    have hdom : ∀ᵐ z ∂(μD.prod volume), ‖step z.2 *
        (φ : PParabolic.Space n × ℝ → ℝ) z‖ ≤ ‖(φ : PParabolic.Space n × ℝ → ℝ) z‖ := by
      filter_upwards [] with z
      by_cases ht : z.2 < t0 <;> simp [step, ht]
    exact hphiInt.norm.mono' hmeas hdom
  have hsignLower :
      -(∫ z, (φ : PParabolic.Space n × ℝ → ℝ) z ∂(μD.prod volume)) ≤
        ∫ z, step z.2 * (φ : PParabolic.Space n × ℝ → ℝ) z ∂(μD.prod volume) := by
    have hpoint : ∀ z, -(φ : PParabolic.Space n × ℝ → ℝ) z ≤ step z.2 *
        (φ : PParabolic.Space n × ℝ → ℝ) z := by
      intro z
      by_cases ht : z.2 < t0
      · simp [step, ht]
      · simp only [step, if_neg ht, one_mul]
        linarith [hφpos z]
    have hi := integral_mono_ae hphiInt.neg hstepPhi (Eventually.of_forall hpoint)
    calc
      -(∫ z, (φ : PParabolic.Space n × ℝ → ℝ) z ∂(μD.prod volume)) =
          ∫ z, -(φ : PParabolic.Space n × ℝ → ℝ) z ∂(μD.prod volume) := by rw [integral_neg]
      _ ≤ ∫ z, step z.2 * (φ : PParabolic.Space n × ℝ → ℝ) z ∂(μD.prod volume) := hi
  have htimeKink (x : PParabolic.Space n) := PParabolic.Equation.Internal.Comparison.absolute_time_kink_integration_by_parts t0
    (fun t => (φ : PParabolic.Space n × ℝ → ℝ) (x,t))
    (φ.property.1.comp (contDiff_const.prodMk contDiff_id))
    (PParabolic.Equation.Internal.LocalEnergy.Weak.hasCompactSupport_time_section φ.property.2.1 x)
  have habsPair :
      (∫ z, abs (z.2-t0) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (φ : PParabolic.Space n × ℝ → ℝ) z ∂(μD.prod volume)) =
      -(∫ z, step z.2 * (φ : PParabolic.Space n × ℝ → ℝ) z ∂(μD.prod volume)) := by
    rw [integral_prod _ habsTimeInt, integral_prod _ hstepPhi]
    calc
      (∫ x, ∫ t, abs (t-t0) *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) (x,t) ∂volume ∂μD) =
        ∫ x, -(∫ t, step t * (φ : PParabolic.Space n × ℝ → ℝ) (x,t) ∂volume) ∂μD := by
          apply integral_congr_ae
          apply Eventually.of_forall
          intro x
          have hsec := htimeKink x
          have hder (t : ℝ) : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
              (φ : PParabolic.Space n × ℝ → ℝ) (x,t) = deriv (fun r => (φ : PParabolic.Space n × ℝ → ℝ) (x,r)) t :=
            PParabolic.Equation.Internal.LocalEnergy.Weak.testTimeDerivative_eq_deriv_section φ.property.1 x t
          simpa [step, hder] using hsec.2.2
      _ = -(∫ x, ∫ t, step t * (φ : PParabolic.Space n × ℝ → ℝ) (x,t) ∂volume ∂μD) := by
          rw [integral_neg]
  have hkinkTime :
      (∫ z, (-L) * (abs (z.2-t0) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (φ : PParabolic.Space n × ℝ → ℝ) z) ∂(μD.prod volume)) =
        L * ∫ z, step z.2 * (φ : PParabolic.Space n × ℝ → ℝ) z ∂(μD.prod volume) := by
    rw [integral_const_mul, habsPair]
    ring
  let base := fun z : PParabolic.Space n × ℝ => -(A*b.toFun z.1) *
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z
  let constant := fun z : PParabolic.Space n × ℝ => (-M) *
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z
  let kink := fun z : PParabolic.Space n × ℝ => (-L) * (abs (z.2-t0) *
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z)
  have hdecomp : (fun z : PParabolic.Space n × ℝ => -(M + A*b.toFun z.1 +
      L*abs (z.2-t0)) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        (φ : PParabolic.Space n × ℝ → ℝ) z) = fun z => base z + constant z + kink z := by
    funext z
    dsimp [base, constant, kink]
    ring
  constructor
  · calc
      _ = ∫ z, (base z + constant z) + kink z ∂(volume.restrict D).prod volume := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun z => congrFun hdecomp z)
      _ = (∫ z, base z + constant z ∂(volume.restrict D).prod volume) +
          ∫ z, kink z ∂(volume.restrict D).prod volume :=
            integral_add (htimeDerivativeInt.add hconstDerivativeInt) hkinkTimeInt
      _ = (∫ z, base z ∂(volume.restrict D).prod volume) +
          ∫ z, constant z ∂(volume.restrict D).prod volume +
          ∫ z, kink z ∂(volume.restrict D).prod volume := by rw [integral_add htimeDerivativeInt hconstDerivativeInt]
      _ = L * ∫ z, step z.2 * (φ : PParabolic.Space n × ℝ → ℝ) z ∂(volume.restrict D).prod volume := by
        have hb0 : (∫ z, base z ∂(volume.restrict D).prod volume) = 0 := by
          simpa [base] using hbaseTime'
        have hc0 : (∫ z, constant z ∂(volume.restrict D).prod volume) = 0 := by
          simpa [constant] using hconstTime
        rw [hb0, hc0, hkinkTime]
        simp [μD]
  · exact hsignLower

/-- A smooth strictly superharmonic spatial profile, with its actual weak
gradient, gives the signed absolute-time barriers on every bounded subcylinder. -/
private theorem dd32_time_cap_of_bounds {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (f : PParabolic.Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hGne : ∀ x ∈ D,
      PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)) ≠ 0)
    (c : ℝ) (hdiv : ∀ x ∈ D,
      (∑ i : Fin n, fderiv ℝ
        (fun y => PParabolic.Equation.pFlux p
          (PParabolic.HilbertVec.ofVec (fun j => fderiv ℝ f y (PParabolic.FunctionSpaces.Internal.basisVec j))) i)
        x (PParabolic.FunctionSpaces.Internal.basisVec i)) ≤ -c)
    (a d t0 A L : ℝ) (_had : a < d) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hAL : L ≤ A^(p.val-1)*c) :
    PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a d)
      (fun z => A*f z.1 + L*|z.2-t0|) ∧
    PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a d)
      (fun z => -(A*f z.1 + L*|z.2-t0|)) ∧
    (∀ V : Set (PParabolic.Space n), IsOpen V → Bornology.IsBounded V → V ⊆ D →
      PParabolic.IsWeakSupersolution p (V ×ˢ Ioo a d)
        (fun z => A*f z.1 + L*|z.2-t0|) ∧
      PParabolic.IsWeakSubsolution p (V ×ˢ Ioo a d)
        (fun z => -(A*f z.1 + L*|z.2-t0|))) := by
  let b : PParabolic.FunctionSpaces.W1pFunction D p.q := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.c1W1p p hD hDb f
    (hf.of_le (by norm_num))
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a d
  let u : PParabolic.Space n × ℝ → ℝ := fun z => A*f z.1 + L*|z.2-t0|
  let Gx : PParabolic.Space n → PParabolic.HilbertVec n := fun x => A • PParabolic.HilbertVec.ofVec (b.grad x)
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => Gx z.1
  let μD : Measure (PParabolic.Space n) := volume.restrict D
  have henergy := dd32_lateralTimeBarrier_hasEnergyOn p hD hDb b 0 A L t0 a d
  have hGmem : MemLp Gx p.q μD := by
    apply MemLp.of_eval_piLp
    intro i
    simpa [Gx, μD, Pi.smul_apply, smul_eq_mul] using (b.gradMemLp i).const_mul A
  have hRawEnergy : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G := by
    refine ⟨?_, ?_, ?_⟩
    · rw [show U = D ×ˢ Ioo a d by rfl, Measure.volume_eq_prod,
        ← Measure.prod_restrict]
      simpa [u, b, PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.c1W1p,
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using henergy.value_memLp.aestronglyMeasurable
    · rw [show U = D ×ˢ Ioo a d by rfl, Measure.volume_eq_prod,
        ← Measure.prod_restrict]
      change AEStronglyMeasurable
        (fun z => A • PParabolic.HilbertVec.ofVec (b.grad z.1))
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d)
      exact henergy.gradient_memLp.aestronglyMeasurable
    · intro V hV hVc s T hst hsub
      have hVD : V ⊆ D := by
        intro x hx
        have hmid : (x,(s+T)/2) ∈ closure V ×ˢ Icc s T := by
          exact ⟨subset_closure hx, by constructor <;> dsimp <;> linarith⟩
        exact (hsub hmid).1
      let bV : PParabolic.FunctionSpaces.W1pFunction V p.q := {
        toFun := b.toFun
        grad := b.grad
        memLp := b.memLp.mono_measure (Measure.restrict_mono hVD le_rfl)
        gradMemLp := fun i => b.gradMemLp i |>.mono_measure
          (Measure.restrict_mono hVD le_rfl)
        hasWeakGradient := PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono hVD b.hasWeakGradient }
      have hbV : Bornology.IsBounded V := hVc.isBounded.subset subset_closure
      have hEV := dd32_lateralTimeBarrier_hasEnergyOn p hV hbV bV 0 A L t0 s T
      change PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p V s T
        (fun z => A*f z.1 + L*|z.2-t0|)
        (fun z => A • PParabolic.HilbertVec.ofVec (b.grad z.1))
      simpa [u, bV, b, PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.c1W1p,
        PParabolic.Equation.Internal.Comparison.lateralTimeBarrier] using hEV
  have hRawSuper : PParabolic.IsWeakSupersolutionWith p U u G := by
    refine ⟨hRawEnergy, ?_⟩
    intro φ hφpos
    let step : ℝ → ℝ := fun t => if t < t0 then (-1 : ℝ) else 1
    have htime := dd32_lateralTimeBarrier_time_pairing p D hD hDb b 0 A L t0 a d φ hφpos
    have hTimeInt : Integrable (fun z => -u z *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z) (μD.prod volume) := by
      let : ENNReal.HolderConjugate p.q (ENNReal.ofReal p.conjugate) :=
        (Real.HolderConjugate.conjExponent p.one_lt).ennrealOfReal
      let : IsFiniteMeasure (volume.restrict (Ioo a d)) :=
        isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
      let : IsFiniteMeasure μD := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
      let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d) := inferInstanceAs
        (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a d))))
      have htd := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1
        (ENNReal.ofReal p.conjugate) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d)
      have hprod := henergy.value_memLp.neg.integrable_mul htd
      have hprod' : Integrable (fun z => -u z *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z)
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d) := by
        have heq : (fun z => -(0 + A*b.toFun z.1 + L*|z.2-t0|) *
            PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z) =
            (fun z => -u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
              (φ : PParabolic.Space n × ℝ → ℝ) z) := by
          funext z
          simp [u, b, PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.c1W1p]
        exact hprod.congr (Eventually.of_forall (fun z => congrFun heq z))
      apply PParabolic.Elliptic.Internal.Comparison.integrable_full_time_of_slab μD a d _ hprod'
      intro z hz
      have hd := fderiv_of_notMem_tsupport ℝ (fun hm => hz (φ.property.2.2 hm).2)
      change -u z * fderiv ℝ (φ : PParabolic.Space n × ℝ → ℝ) z (0,1) = 0
      rw [hd, zero_apply, mul_zero]
    have hFluxInt := PParabolic.Elliptic.Internal.Comparison.stationary_flux_pairing_integrable p D hDb Gx hGmem a d
      (φ : PParabolic.Space n × ℝ → ℝ) φ.property.1 φ.property.2.1 φ.property.2.2
    have hfluxTestNeg : ∀ χ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ →
        HasCompactSupport χ → tsupport χ ⊆ D → (∀ x, 0 ≤ χ x) →
        (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (-(Gx x)))
          (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ χ x (PParabolic.FunctionSpaces.Internal.basisVec i)))) ≤
          -(A^(p.val-1)*c) * ∫ x in D, χ x := by
      intro χ hχ hcχ hsχ hχpos
      simpa [Gx, b, PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.c1W1p] using
        dd32_scaled_negative_flux_test_bound p f hf D hD hGne c hdiv
          A hA χ hχ hcχ hsχ hχpos
    have hGnegMem : MemLp (fun x => -(Gx x)) p.q μD := hGmem.neg
    have hfluxNeg := PParabolic.Elliptic.Internal.Comparison.stationary_joint_flux_bound p D hDb
      (fun x => -(Gx x)) hGnegMem (-(A^(p.val-1)*c)) a d hfluxTestNeg
      (φ : PParabolic.Space n × ℝ → ℝ) φ.property.1 φ.property.2.1 φ.property.2.2 hφpos
    have hPFluxNeg (v : PParabolic.HilbertVec n) : PParabolic.Equation.pFlux p (-v) = -PParabolic.Equation.pFlux p v := by
      simp only [PParabolic.Equation.pFlux, norm_neg, smul_neg]
    have hnegFluxEq : (∫ z, inner ℝ (PParabolic.Equation.pFlux p (-(Gx z.1)))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z)
        ∂(μD.prod volume)) = -(∫ z, inner ℝ (PParabolic.Equation.pFlux p (Gx z.1))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z)
          ∂(μD.prod volume)) := by
      rw [← integral_neg]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      simp [hPFluxNeg, inner_neg_left]
    have hfluxLower : (A^(p.val-1)*c) *
        ∫ z, (φ : PParabolic.Space n × ℝ → ℝ) z ∂(μD.prod volume) ≤
        ∫ z, inner ℝ (PParabolic.Equation.pFlux p (Gx z.1))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z)
          ∂(μD.prod volume) := by
      have hn : -(∫ z, inner ℝ (PParabolic.Equation.pFlux p (Gx z.1))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z)
          ∂(μD.prod volume)) ≤
          -((A^(p.val-1)*c) * ∫ z, (φ : PParabolic.Space n × ℝ → ℝ) z
            ∂(μD.prod volume)) := by
        calc
          _ = ∫ z, inner ℝ (PParabolic.Equation.pFlux p (-(Gx z.1)))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ : PParabolic.Space n × ℝ → ℝ) z)
              ∂(μD.prod volume) := hnegFluxEq.symm
          _ ≤ -(A^(p.val-1)*c) * ∫ z, (φ : PParabolic.Space n × ℝ → ℝ) z
              ∂(μD.prod volume) := hfluxNeg
          _ = -((A^(p.val-1)*c) * ∫ z, (φ : PParabolic.Space n × ℝ → ℝ) z
              ∂(μD.prod volume)) := by ring
      linarith
    have hmeasure : volume.restrict U = PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d := by
      change volume.restrict (D ×ˢ Ioo a d) = _
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
    have hrawCylinder : (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) =
        ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z
          ∂(PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d) := by
      rw [hmeasure]
    have hwhole : (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z
        ∂(volume.prod volume)) =
        ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z ∂(μD.prod volume) := by
      have hz : ∀ z, z ∉ D ×ˢ (univ : Set ℝ) →
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z = 0 := by
        intro z hz
        apply PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ
        intro hs
        exact hz ⟨(φ.property.2.2 hs).1, mem_univ _⟩
      calc
        _ = ∫ z in D ×ˢ (univ : Set ℝ), PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z := by
          symm
          exact setIntegral_eq_integral_of_forall_compl_eq_zero hz
        _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z
            ∂((volume.prod volume).restrict (D ×ˢ (univ : Set ℝ))) := rfl
        _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z ∂(μD.prod volume) := by
          rw [← Measure.prod_restrict, Measure.restrict_univ]
    have hweakEq : (fun z => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) =
        (fun z => -u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z +
          inner ℝ (PParabolic.Equation.pFlux p (Gx z.1)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z)) := by
      funext z
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, u, G, Gx]
    have hweakInt : (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z
        ∂(μD.prod volume)) =
        (∫ z, -u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z ∂(μD.prod volume)) +
        ∫ z, inner ℝ (PParabolic.Equation.pFlux p (Gx z.1))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z) ∂(μD.prod volume) := by
      rw [hweakEq, integral_add hTimeInt hFluxInt]
    have hphiNonneg : 0 ≤ ∫ z, (φ : PParabolic.Space n × ℝ → ℝ) z ∂(μD.prod volume) :=
      integral_nonneg (fun z => hφpos z)
    have htimeLower : -L * ∫ z, (φ : PParabolic.Space n × ℝ → ℝ) z
        ∂(μD.prod volume) ≤
        L * ∫ z, step z.2 * (φ : PParabolic.Space n × ℝ → ℝ) z ∂(μD.prod volume) := by
      have h := mul_le_mul_of_nonneg_left htime.2 hL
      calc
        -L * ∫ z, (φ : PParabolic.Space n × ℝ → ℝ) z ∂(μD.prod volume) =
            L * (-(∫ z, (φ : PParabolic.Space n × ℝ → ℝ) z ∂(μD.prod volume))) := by ring
        _ ≤ L * ∫ z, step z.2 * (φ : PParabolic.Space n × ℝ → ℝ) z
            ∂(μD.prod volume) := h
    have htimeEq : (∫ z, -u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z
        ∂(μD.prod volume)) =
        L * ∫ z, step z.2 * (φ : PParabolic.Space n × ℝ → ℝ) z ∂(μD.prod volume) := by
      simpa [u, b, PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.c1W1p, step] using htime.1
    have htotal : 0 ≤ (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z
        ∂(μD.prod volume)) := by
      rw [hweakInt, htimeEq]
      calc
        0 ≤ (A^(p.val-1)*c-L) *
            ∫ z, (φ : PParabolic.Space n × ℝ → ℝ) z ∂(μD.prod volume) :=
          mul_nonneg (sub_nonneg.mpr hAL) hphiNonneg
        _ = (A^(p.val-1)*c) *
              ∫ z, (φ : PParabolic.Space n × ℝ → ℝ) z ∂(μD.prod volume) +
            (-L * ∫ z, (φ : PParabolic.Space n × ℝ → ℝ) z ∂(μD.prod volume)) := by ring
        _ ≤ (∫ z, inner ℝ (PParabolic.Equation.pFlux p (Gx z.1))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z) ∂(μD.prod volume)) +
            L * ∫ z, step z.2 * (φ : PParabolic.Space n × ℝ → ℝ) z ∂(μD.prod volume) :=
              add_le_add hfluxLower htimeLower
        _ = L * ∫ z, step z.2 * (φ : PParabolic.Space n × ℝ → ℝ) z
              ∂(μD.prod volume) +
            ∫ z, inner ℝ (PParabolic.Equation.pFlux p (Gx z.1))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z) ∂(μD.prod volume) := by ring
    have hcompact := PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_eq_integral p u G
      φ.property.2.2
    have hrawToD : (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) =
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z ∂(μD.prod volume)) := by
      calc
        _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z
            ∂(PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d) := hrawCylinder
        _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z ∂(volume.prod volume) := hcompact
        _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z ∂(μD.prod volume) := hwhole
    have htotalRaw : 0 ≤ (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) := by
      rw [hrawToD]
      exact htotal
    exact htotalRaw
  have hSuper := PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution hRawSuper
  have hSub := (PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub p U u).mp hSuper
  refine ⟨hSuper, hSub, ?_⟩
  intro V _hVopen _hVbounded hVD
  have hVU : V ×ˢ Ioo a d ⊆ U := Set.prod_mono hVD (subset_rfl)
  have hSubV := PParabolic.IsWeakSubsolution.Internal.mono_source hSub hVU
  have hSuperV := (PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub p
    (V ×ˢ Ioo a d) u).mpr hSubV
  exact ⟨hSuperV, hSubV⟩


/-- The absolute-time cap is Lipschitz, absolutely continuous, and has the
source derivative bounds away from its single kink. -/
private theorem dd32_absolute_time_facts (a d t0 L : ℝ) (hL : 0 ≤ L) :
    AbsolutelyContinuousOnInterval (fun t : ℝ => L * |t-t0|) a d ∧
    (∀ᵐ t ∂volume,
      -L ≤ deriv (fun r : ℝ => L * |r-t0|) t ∧
      deriv (fun r : ℝ => L * |r-t0|) t ≤ L) := by
  have hLip : LipschitzWith ⟨L,hL⟩ (fun t : ℝ => L * |t-t0|) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq]
    rw [← mul_sub, abs_mul, abs_of_nonneg hL]
    apply mul_le_mul_of_nonneg_left _ hL
    have habs : |abs (x-t0) - abs (y-t0)| ≤ |x-y| := by
      have h₁ : |x-t0| ≤ |x-y| + |y-t0| := by
        calc
          |x-t0| = |(x-y)+(y-t0)| := by congr 1; ring
          _ ≤ |x-y| + |y-t0| := abs_add_le _ _
      have h₂ : |y-t0| ≤ |x-y| + |x-t0| := by
        calc
          |y-t0| = |(y-x)+(x-t0)| := by congr 1; ring
          _ ≤ |y-x| + |x-t0| := abs_add_le _ _
          _ = |x-y| + |x-t0| := by rw [abs_sub_comm]
      rw [abs_le]
      constructor <;> linarith
    simpa only [sub_sub_sub_cancel_right] using habs
  have hLipOn : LipschitzOnWith ⟨L,hL⟩ (fun t : ℝ => L * |t-t0|) (uIcc a d) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    exact hLip.dist_le_mul x y
  have hAC : AbsolutelyContinuousOnInterval (fun t : ℝ => L * |t-t0|) a d :=
    hLipOn.absolutelyContinuousOnInterval
  have hne : ∀ᵐ t ∂volume, t ≠ t0 := by
    simp [ae_iff, measure_singleton]
  have hderiv : ∀ᵐ t ∂volume,
      -L ≤ deriv (fun r : ℝ => L * |r-t0|) t ∧
      deriv (fun r : ℝ => L * |r-t0|) t ≤ L := by
    filter_upwards [hne] with t hne
    by_cases hlt : t < t0
    · have harg : t-t0 < 0 := by linarith
      have hshift : HasDerivAt (fun r : ℝ => r-t0) 1 t := by
        simpa using (hasDerivAt_id t).sub_const t0
      have habs : HasDerivAt (fun r : ℝ => |r-t0|) (-1) t := by
        have hcomp := (hasDerivAt_abs_neg harg).comp t hshift
        have heq : (fun r : ℝ => |r-t0|) =ᶠ[𝓝 t]
            ((fun x : ℝ => |x|) ∘ fun r => r-t0) :=
          Filter.Eventually.of_forall (fun _ => rfl)
        simpa only [mul_one] using hcomp.congr_of_eventuallyEq heq
      have hformula : deriv (fun r : ℝ => L * |r-t0|) t = -L := by
        simpa using (habs.const_mul L).deriv
      rw [hformula]
      constructor <;> linarith
    · have hgt : t0 < t := by
        exact lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne)
      have harg : 0 < t-t0 := by linarith
      have hshift : HasDerivAt (fun r : ℝ => r-t0) 1 t := by
        simpa using (hasDerivAt_id t).sub_const t0
      have habs : HasDerivAt (fun r : ℝ => |r-t0|) 1 t := by
        have hcomp := (hasDerivAt_abs_pos harg).comp t hshift
        have heq : (fun r : ℝ => |r-t0|) =ᶠ[𝓝 t]
            ((fun x : ℝ => |x|) ∘ fun r => r-t0) :=
          Filter.Eventually.of_forall (fun _ => rfl)
        simpa only [mul_one] using hcomp.congr_of_eventuallyEq heq
      have hformula : deriv (fun r : ℝ => L * |r-t0|) t = L := by
        simpa using (habs.const_mul L).deriv
      rw [hformula]
      constructor <;> linarith
  exact ⟨hAC,hderiv⟩

/-- The time-cap construction gives a normalized source profile from the box
and boundary point. It is smooth, has nonzero gradient, and is strictly
`p`-superharmonic; its flux, kink, residual, and weak-barrier
claims for that same profile. -/
private theorem DD32_time_cap {n : ℕ} (p : PParabolic.Exponent)
    (lo hi x0 : PParabolic.Space n) (hbox : ∀ j, lo j < hi j)
    (hx0 : x0 ∈ frontier (PParabolic.Analysis.Comparison.spatialBox lo hi))
    (R : ℝ) (hR : 0 < R) :
    ∃ (b : PParabolic.Space n → ℝ) (c : ℝ) (i : Fin n) (s ε μ : ℝ),
      b = (fun x => μ * PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε x) ∧
      (s = -1 ∨ s = 1) ∧ 0 < ε ∧ 0 < μ ∧
      (((closure (PParabolic.Analysis.Comparison.spatialBox lo hi) \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R).Nonempty ∧
        ∃ m : ℝ, 0 < m ∧ μ = max 1 m⁻¹ ∧
          (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R,
            m ≤ PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε x) ∧
          ∃ y, y ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R ∧
            m = PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε y) ∨
        (¬(closure (PParabolic.Analysis.Comparison.spatialBox lo hi) \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R).Nonempty ∧ μ = 1)) ∧
      0 < c ∧
      ContDiff ℝ (⊤ : ℕ∞) b ∧ b x0 = 0 ∧
      (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi), x ≠ x0 → 0 < b x) ∧
      (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R, 1 ≤ b x) ∧
      (∀ x ∈ PParabolic.Analysis.Comparison.spatialBox lo hi,
        (∑ k : Fin n, fderiv ℝ (fun y : PParabolic.Space n =>
          PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (fun j => fderiv ℝ b y (PParabolic.FunctionSpaces.Internal.basisVec j))) k)
          x (PParabolic.FunctionSpaces.Internal.basisVec k)) ≤ -c) ∧
      (∀ x ∈ PParabolic.Analysis.Comparison.spatialBox lo hi,
        PParabolic.HilbertVec.ofVec (fun j => fderiv ℝ b x (PParabolic.FunctionSpaces.Internal.basisVec j)) ≠ 0) ∧
      (∀ t0 L : ℝ, 0 ≤ L → ∀ A : ℝ, 0 ≤ A → L ≤ A^(p.val-1)*c →
        (∀ x : PParabolic.Space n,
          PParabolic.HilbertVec.ofVec (fun j => fderiv ℝ (fun y => A*b y) x (PParabolic.FunctionSpaces.Internal.basisVec j)) =
            A • PParabolic.HilbertVec.ofVec (fun j => fderiv ℝ b x (PParabolic.FunctionSpaces.Internal.basisVec j))) ∧
        (∀ x : PParabolic.Space n,
          PParabolic.Equation.pFlux p (A • PParabolic.HilbertVec.ofVec (fun j => fderiv ℝ b x (PParabolic.FunctionSpaces.Internal.basisVec j))) =
            A^(p.val-1) • PParabolic.Equation.pFlux p
              (PParabolic.HilbertVec.ofVec (fun j => fderiv ℝ b x (PParabolic.FunctionSpaces.Internal.basisVec j)))) ∧
        (∀ ξ : PParabolic.HilbertVec n, PParabolic.Equation.pFlux p (-ξ) = -PParabolic.Equation.pFlux p ξ) ∧
        (0 ≤ -L + A^(p.val-1)*c) ∧
        (∀ a d : ℝ, a < d →
          AbsolutelyContinuousOnInterval (fun t : ℝ => L*|t-t0|) a d ∧
          (∀ᵐ t ∂volume,
            -L ≤ deriv (fun r : ℝ => L*|r-t0|) t ∧
            deriv (fun r : ℝ => L*|r-t0|) t ≤ L) ∧
          (∀ᵐ t ∂volume,
            0 ≤ deriv (fun r : ℝ => L*|r-t0|) t + A^(p.val-1)*c) ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a d),
              (∀ y, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) y) →
              (∫ z, -(A*b z.1 + L*|z.2-t0|) *
                PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z
                ∂(volume.restrict (PParabolic.Analysis.Comparison.spatialBox lo hi)).prod volume) =
                L * ∫ z, (if z.2 < t0 then (-1 : ℝ) else 1) *
                  (φ : PParabolic.Space n × ℝ → ℝ) z
                  ∂(volume.restrict (PParabolic.Analysis.Comparison.spatialBox lo hi)).prod volume ∧
              -(∫ z, (φ : PParabolic.Space n × ℝ → ℝ) z
                  ∂(volume.restrict (PParabolic.Analysis.Comparison.spatialBox lo hi)).prod volume) ≤
                ∫ z, (if z.2 < t0 then (-1 : ℝ) else 1) *
                  (φ : PParabolic.Space n × ℝ → ℝ) z
                  ∂(volume.restrict (PParabolic.Analysis.Comparison.spatialBox lo hi)).prod volume) ∧
          PParabolic.IsWeakSupersolution p
            (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a d)
            (fun z => A*b z.1 + L*|z.2-t0|) ∧
          PParabolic.IsWeakSubsolution p
            (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a d)
            (fun z => -(A*b z.1 + L*|z.2-t0|)) ∧
          (∀ V : Set (PParabolic.Space n), IsOpen V → Bornology.IsBounded V →
            V ⊆ PParabolic.Analysis.Comparison.spatialBox lo hi →
            PParabolic.IsWeakSupersolution p (V ×ˢ Ioo a d)
              (fun z => A*b z.1 + L*|z.2-t0|) ∧
            PParabolic.IsWeakSubsolution p (V ×ˢ Ioo a d)
              (fun z => -(A*b z.1 + L*|z.2-t0|))))) := by
  obtain ⟨i,s,_H,ε,μ,_c₀,c,hs,_hH,hε,hμ,hμrule,_hc₀,_hcEq,
      hc,_hcFormula,_hprofileNonneg,_hprofileZero,_hprofilePositive,
      _hprofileGradScale,_hprofileFluxScale,hbSmooth,hbzero,hbpositive,
      hbfar,hdiv,hgradne⟩ := DD32_strictness p lo hi x0 hbox hx0 R hR
  let b : PParabolic.Space n → ℝ := fun x => μ * PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε x
  have hbSmooth' : ContDiff ℝ (⊤ : ℕ∞) b := by simpa [b] using hbSmooth
  have hbzero' : b x0 = 0 := by simpa [b] using hbzero
  have hbpositive' : ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi), x ≠ x0 → 0 < b x := by
    simpa [b] using hbpositive
  have hbfar' : ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R, 1 ≤ b x := by
    simpa [b] using hbfar
  have hgradne' : ∀ x ∈ PParabolic.Analysis.Comparison.spatialBox lo hi,
      PParabolic.HilbertVec.ofVec (fun j => fderiv ℝ b x (PParabolic.FunctionSpaces.Internal.basisVec j)) ≠ 0 := by
    simpa [b] using hgradne
  have hdiv' : ∀ x ∈ PParabolic.Analysis.Comparison.spatialBox lo hi,
      (∑ k : Fin n, fderiv ℝ (fun y : PParabolic.Space n =>
        PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (fun j => fderiv ℝ b y (PParabolic.FunctionSpaces.Internal.basisVec j))) k)
        x (PParabolic.FunctionSpaces.Internal.basisVec k)) ≤ -c := by
    simpa [b] using hdiv
  have hboxOpen : IsOpen (PParabolic.Analysis.Comparison.spatialBox lo hi) := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi
  have hboxBounded : Bornology.IsBounded (PParabolic.Analysis.Comparison.spatialBox lo hi) :=
    (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset subset_closure
  refine ⟨b,c,i,s,ε,μ,by rfl,hs,hε,hμ,hμrule,hc,hbSmooth',hbzero',hbpositive',hbfar',hdiv',hgradne',?_⟩
  intro t0 L hL A hA hAL
  have hres : 0 ≤ -L + A^(p.val-1)*c := by linarith
  have hgradA (x : PParabolic.Space n) :
      PParabolic.HilbertVec.ofVec (fun j => fderiv ℝ (fun y => A*b y) x (PParabolic.FunctionSpaces.Internal.basisVec j)) =
        A • PParabolic.HilbertVec.ofVec (fun j => fderiv ℝ b x (PParabolic.FunctionSpaces.Internal.basisVec j)) := by
    apply PiLp.ext
    intro j
    change fderiv ℝ (fun y => A*b y) x (PParabolic.FunctionSpaces.Internal.basisVec j) =
      A * fderiv ℝ b x (PParabolic.FunctionSpaces.Internal.basisVec j)
    rw [fderiv_const_mul (hbSmooth'.differentiable (by norm_num) x) A]
    simp only [smul_apply, smul_eq_mul]
  have hfluxScale (x : PParabolic.Space n) :
      PParabolic.Equation.pFlux p (A • PParabolic.HilbertVec.ofVec (fun j => fderiv ℝ b x (PParabolic.FunctionSpaces.Internal.basisVec j))) =
        A^(p.val-1) • PParabolic.Equation.pFlux p
          (PParabolic.HilbertVec.ofVec (fun j => fderiv ℝ b x (PParabolic.FunctionSpaces.Internal.basisVec j))) :=
    PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.pFlux_smul_nonneg p hA _
  refine ⟨hgradA, hfluxScale, ?_, hres, ?_⟩
  · intro ξ
    simp only [PParabolic.Equation.pFlux, norm_neg, smul_neg]
  intro a d had
  have htimeFacts := dd32_absolute_time_facts a d t0 L hL
  have hpair := dd32_lateralTimeBarrier_time_pairing p (PParabolic.Analysis.Comparison.spatialBox lo hi)
      hboxOpen hboxBounded
      (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.c1W1p p hboxOpen hboxBounded b
        (hbSmooth'.of_le (by norm_num))) 0 A L t0 a d
  refine ⟨htimeFacts.1, htimeFacts.2, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [htimeFacts.2] with t ht
    rcases ht with ⟨hderiv,_⟩
    linarith
  · intro φ hφpos
    simpa [PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.c1W1p] using hpair φ hφpos
  · have htime := dd32_time_cap_of_bounds p (PParabolic.Analysis.Comparison.spatialBox lo hi) hboxOpen
      hboxBounded b hbSmooth' hgradne' c hdiv' a d t0 A L had hA hL hAL
    exact htime.1
  · have htime := dd32_time_cap_of_bounds p (PParabolic.Analysis.Comparison.spatialBox lo hi) hboxOpen
      hboxBounded b hbSmooth' hgradne' c hdiv' a d t0 A L had hA hL hAL
    exact htime.2.1
  · have htime := dd32_time_cap_of_bounds p (PParabolic.Analysis.Comparison.spatialBox lo hi) hboxOpen
      hboxBounded b hbSmooth' hgradne' c hdiv' a d t0 A L had hA hL hAL
    exact htime.2.2

/-- The lateral barrier retains the normalized source profile and all of its
pointwise and weak conclusions. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.DD32_full_range_lateral_barrier {n : ℕ} (p : PParabolic.Exponent)
    (lo hi x0 : PParabolic.Space n) (hbox : ∀ j, lo j < hi j)
    (hx0 : x0 ∈ frontier (PParabolic.Analysis.Comparison.spatialBox lo hi))
    (R : ℝ) (hR : 0 < R) :
    ∃ (b : PParabolic.Space n → ℝ) (c : ℝ) (i : Fin n) (s ε μ : ℝ),
      b = (fun x => μ * PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε x) ∧
      (s = -1 ∨ s = 1) ∧ 0 < ε ∧ 0 < μ ∧
      (((closure (PParabolic.Analysis.Comparison.spatialBox lo hi) \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R).Nonempty ∧
        ∃ m : ℝ, 0 < m ∧ μ = max 1 m⁻¹ ∧
          (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R,
            m ≤ PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε x) ∧
          ∃ y, y ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R ∧
            m = PParabolic.Dirichlet.Internal.Comparison.faceExponentialProfile i s x0 ε y) ∨
        (¬(closure (PParabolic.Analysis.Comparison.spatialBox lo hi) \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R).Nonempty ∧ μ = 1)) ∧
      0 < c ∧
      ContDiff ℝ (⊤ : ℕ∞) b ∧ b x0 = 0 ∧
      (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi), x ≠ x0 → 0 < b x) ∧
      (∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox lo hi) \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R, 1 ≤ b x) ∧
      (∀ x ∈ PParabolic.Analysis.Comparison.spatialBox lo hi,
        (∑ k : Fin n, fderiv ℝ (fun y : PParabolic.Space n =>
          PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (fun j => fderiv ℝ b y (PParabolic.FunctionSpaces.Internal.basisVec j))) k)
          x (PParabolic.FunctionSpaces.Internal.basisVec k)) ≤ -c) ∧
      (∀ x ∈ PParabolic.Analysis.Comparison.spatialBox lo hi,
        PParabolic.HilbertVec.ofVec (fun j => fderiv ℝ b x (PParabolic.FunctionSpaces.Internal.basisVec j)) ≠ 0) ∧
      (∀ t0 L : ℝ, 0 ≤ L → ∀ A : ℝ, 0 ≤ A → L ≤ A^(p.val-1)*c →
        (∀ x : PParabolic.Space n,
          PParabolic.HilbertVec.ofVec (fun j => fderiv ℝ (fun y => A*b y) x (PParabolic.FunctionSpaces.Internal.basisVec j)) =
            A • PParabolic.HilbertVec.ofVec (fun j => fderiv ℝ b x (PParabolic.FunctionSpaces.Internal.basisVec j))) ∧
        (∀ x : PParabolic.Space n,
          PParabolic.Equation.pFlux p (A • PParabolic.HilbertVec.ofVec (fun j => fderiv ℝ b x (PParabolic.FunctionSpaces.Internal.basisVec j))) =
            A^(p.val-1) • PParabolic.Equation.pFlux p
              (PParabolic.HilbertVec.ofVec (fun j => fderiv ℝ b x (PParabolic.FunctionSpaces.Internal.basisVec j)))) ∧
        (∀ ξ : PParabolic.HilbertVec n, PParabolic.Equation.pFlux p (-ξ) = -PParabolic.Equation.pFlux p ξ) ∧
        (0 ≤ -L + A^(p.val-1)*c) ∧
        (∀ a d : ℝ, a < d →
          AbsolutelyContinuousOnInterval (fun t : ℝ => L*|t-t0|) a d ∧
          (∀ᵐ t ∂volume,
            -L ≤ deriv (fun r : ℝ => L*|r-t0|) t ∧
            deriv (fun r : ℝ => L*|r-t0|) t ≤ L) ∧
          (∀ᵐ t ∂volume,
            0 ≤ deriv (fun r : ℝ => L*|r-t0|) t + A^(p.val-1)*c) ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a d),
              (∀ y, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) y) →
              (∫ z, -(A*b z.1 + L*|z.2-t0|) *
                PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ : PParabolic.Space n × ℝ → ℝ) z
                ∂(volume.restrict (PParabolic.Analysis.Comparison.spatialBox lo hi)).prod volume) =
                L * ∫ z, (if z.2 < t0 then (-1 : ℝ) else 1) *
                  (φ : PParabolic.Space n × ℝ → ℝ) z
                  ∂(volume.restrict (PParabolic.Analysis.Comparison.spatialBox lo hi)).prod volume ∧
              -(∫ z, (φ : PParabolic.Space n × ℝ → ℝ) z
                  ∂(volume.restrict (PParabolic.Analysis.Comparison.spatialBox lo hi)).prod volume) ≤
                ∫ z, (if z.2 < t0 then (-1 : ℝ) else 1) *
                  (φ : PParabolic.Space n × ℝ → ℝ) z
                  ∂(volume.restrict (PParabolic.Analysis.Comparison.spatialBox lo hi)).prod volume) ∧
          PParabolic.IsWeakSupersolution p
            (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a d)
            (fun z => A*b z.1 + L*|z.2-t0|) ∧
          PParabolic.IsWeakSubsolution p
            (PParabolic.Analysis.Comparison.spatialBox lo hi ×ˢ Ioo a d)
            (fun z => -(A*b z.1 + L*|z.2-t0|)) ∧
          (∀ V : Set (PParabolic.Space n), IsOpen V → Bornology.IsBounded V →
            V ⊆ PParabolic.Analysis.Comparison.spatialBox lo hi →
            PParabolic.IsWeakSupersolution p (V ×ˢ Ioo a d)
              (fun z => A*b z.1 + L*|z.2-t0|) ∧
            PParabolic.IsWeakSubsolution p (V ×ˢ Ioo a d)
              (fun z => -(A*b z.1 + L*|z.2-t0|))))) := by
  exact Wiener.Comparison.DD32_time_cap p lo hi x0 hbox hx0 R hR

end Wiener.Comparison
