/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Final comparison and resolvent estimates. -/
module

public import PParabolic.FunctionSpaces.ParabolicSobolev.Data.Poly
public import PParabolic.FunctionSpaces.ParabolicSobolev.Data.Cutoff
public import PParabolic.Equation.Resolutivity.Data.Uniform
public import PParabolic.Equation.Resolutivity.Data.Source
import PParabolic.FunctionSpaces.Sobolev.GlobalSobolevChain
import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
import PParabolic.FunctionSpaces.Sobolev.Periodic.LocalDatum
import PParabolic.Equation.Resolutivity.Data.Periodic.BallUpgrade
import PParabolic.Equation.Resolutivity.Data.Periodic.BoundedSource
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Data
end Wiener.Resolutivity.Data


@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff BigOperators

namespace Wiener.Resolutivity.Data

private def finalFinToSum {n : ℕ} : Fin (n + 1) → Fin n ⊕ Unit :=
  Fin.cases (Sum.inr ()) Sum.inl

private def finalFinCoordinates {n : ℕ} (z : PParabolic.Space n × ℝ) :
    Fin (n + 1) → ℝ :=
  Fin.cases z.2 (fun i => z.1 i)

private theorem final_eval_rename
    {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℝ)
    (z : PParabolic.Space n × ℝ) :
    MvPolynomial.eval (Sum.elim z.1 (fun _ => z.2))
        (MvPolynomial.rename finalFinToSum P) =
      MvPolynomial.eval (finalFinCoordinates z) P := by
  have hcoord (i : Fin (n + 1)) :
      Sum.elim z.1 (fun _ => z.2) (finalFinToSum i) = finalFinCoordinates z i := by
    induction i using Fin.cases with
    | zero => rfl
    | succ j => rfl
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP, hcoord]

private theorem final_clm_norm_le_sum_basis {n : ℕ}
    (L : PParabolic.Space n →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ i : Fin n, ‖L (PParabolic.FunctionSpaces.Internal.basisVec i)‖ := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun i _ => norm_nonneg _) fun x => ?_
  have hx : x = ∑ i : Fin n, x i • PParabolic.FunctionSpaces.Internal.basisVec i := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, PParabolic.FunctionSpaces.Internal.basisVec_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ j (fun i => x i)]
    simp
  calc
    ‖L x‖ = ‖L (∑ i : Fin n, x i • PParabolic.FunctionSpaces.Internal.basisVec i)‖ := by rw [← hx]
    _ = ‖∑ i : Fin n, x i • L (PParabolic.FunctionSpaces.Internal.basisVec i)‖ := by
      rw [map_sum]
      simp only [map_smul]
    _ ≤ ∑ i : Fin n, ‖x i • L (PParabolic.FunctionSpaces.Internal.basisVec i)‖ := norm_sum_le _ _
    _ = ∑ i : Fin n, ‖x i‖ * ‖L (PParabolic.FunctionSpaces.Internal.basisVec i)‖ := by simp only [norm_smul]
    _ ≤ ∑ i : Fin n, ‖x‖ * ‖L (PParabolic.FunctionSpaces.Internal.basisVec i)‖ :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (norm_le_pi_norm x i) (norm_nonneg _)
    _ = (∑ i : Fin n, ‖L (PParabolic.FunctionSpaces.Internal.basisVec i)‖) * ‖x‖ := by
      rw [← Finset.mul_sum]
      ring

private theorem final_spatial_slice_fderiv
    {n : ℕ} {G : PParabolic.Space n × ℝ → ℝ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (x : PParabolic.Space n) (t : ℝ) :
    fderiv ℝ (fun y : PParabolic.Space n => G (y,t)) x =
      (fderiv ℝ G (x,t)).comp
        (ContinuousLinearMap.prod (ContinuousLinearMap.id ℝ (PParabolic.Space n)) 0) := by
  have hinner : DifferentiableAt ℝ (fun y : PParabolic.Space n => (y,t)) x := by fun_prop
  have houter : DifferentiableAt ℝ G (x,t) := hG.differentiable (by norm_num) _
  have hcomp := fderiv_comp (f := fun y : PParabolic.Space n => (y,t)) (x := x) houter hinner
  have hid : DifferentiableAt ℝ (fun y : PParabolic.Space n => y) x := by fun_prop
  have hconst : DifferentiableAt ℝ (fun _ : PParabolic.Space n => t) x := by fun_prop
  have hprod : fderiv ℝ (fun y : PParabolic.Space n => (y,t)) x =
      ContinuousLinearMap.prod (ContinuousLinearMap.id ℝ (PParabolic.Space n)) 0 := by
    simpa using (DifferentiableAt.fderiv_prodMk hid hconst)
  change fderiv ℝ (G ∘ (fun y : PParabolic.Space n => (y,t))) x = _
  rw [hcomp, hprod]

private theorem final_time_slice_deriv
    {n : ℕ} {G : PParabolic.Space n × ℝ → ℝ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (x : PParabolic.Space n) (t : ℝ) :
    deriv (fun s : ℝ => G (x,s)) t = (fderiv ℝ G (x,t)) (0,1) := by
  have hinner : DifferentiableAt ℝ (fun s : ℝ => (x,s)) t := by fun_prop
  have houter : DifferentiableAt ℝ G (x,t) := hG.differentiable (by norm_num) _
  have hcomp := fderiv_comp (f := fun s : ℝ => (x,s)) (x := t) houter hinner
  have hconst : DifferentiableAt ℝ (fun _ : ℝ => x) t := by fun_prop
  have hid : DifferentiableAt ℝ (fun s : ℝ => s) t := differentiableAt_id
  have hprod : fderiv ℝ (fun s : ℝ => (x,s)) t =
      ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ ℝ) := by
    simpa using (DifferentiableAt.fderiv_prodMk hconst hid)
  change (fderiv ℝ (G ∘ (fun s : ℝ => (x,s))) t) 1 = _
  rw [hcomp, hprod]
  simp [ContinuousLinearMap.comp_apply]

private noncomputable def finalSpaceGeometryConstant (n : ℕ) : ℝ :=
  ‖(PParabolic.HilbertVec.continuousLinearEquivVec n).toContinuousLinearMap‖

private theorem final_space_norm_le_spatialLength {n : ℕ} (v : PParabolic.Space n) :
    ‖v‖ ≤ finalSpaceGeometryConstant n * PParabolic.spatialLength v := by
  change ‖v‖ ≤ ‖(PParabolic.HilbertVec.continuousLinearEquivVec n).toContinuousLinearMap‖ *
    PParabolic.spatialLength v
  calc
    ‖v‖ = ‖PParabolic.HilbertVec.toVec (PParabolic.HilbertVec.ofVec v)‖ := by
      simp only [PParabolic.HilbertVec.toVec_ofVec]
    _ ≤ ‖(PParabolic.HilbertVec.continuousLinearEquivVec n).toContinuousLinearMap‖ *
        ‖PParabolic.HilbertVec.ofVec v‖ :=
      (PParabolic.HilbertVec.continuousLinearEquivVec n).toContinuousLinearMap.le_opNorm _
    _ = ‖(PParabolic.HilbertVec.continuousLinearEquivVec n).toContinuousLinearMap‖ *
        PParabolic.spatialLength v := by rw [PParabolic.Analysis.spatialLength_eq_norm]

private theorem final_cutoff_spatial_lipschitz
    {n : ℕ} {T C₁ : ℝ} {G : PParabolic.Space n × ℝ → ℝ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hC₁ : 0 ≤ C₁)
    (hgrad : ∀ z, z.2 ∈ Icc (0 : ℝ) T →
      ‖PParabolic.HilbertVec.ofVec
        (fun i => (fderiv ℝ G z) (PParabolic.FunctionSpaces.Internal.basisVec i, 0))‖ ≤ C₁) :
    ∀ t : Icc (0 : ℝ) T, ∀ x y,
      |G (x,t) - G (y,t)| ≤
        ((n : ℝ) * C₁ * finalSpaceGeometryConstant n) *
          PParabolic.spatialLength (x-y) := by
  intro t x y
  let f : PParabolic.Space n → ℝ := fun z => G (z,t)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
    hG.comp (contDiff_id.prodMk contDiff_const)
  let C : ℝ := (n : ℝ) * C₁
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) hC₁
  have hderiv (z : PParabolic.Space n) : ‖fderiv ℝ f z‖ ≤ C := by
    have hgradz := hgrad (z,t) t.property
    calc
      ‖fderiv ℝ f z‖ ≤ ∑ i : Fin n, ‖(fderiv ℝ f z) (PParabolic.FunctionSpaces.Internal.basisVec i)‖ :=
        final_clm_norm_le_sum_basis _
      _ ≤ ∑ i : Fin n, C₁ := by
        apply Finset.sum_le_sum
        intro i hi
        have hcomponent :
            (fderiv ℝ f z) (PParabolic.FunctionSpaces.Internal.basisVec i) =
              (fderiv ℝ G (z,t)) (PParabolic.FunctionSpaces.Internal.basisVec i, 0) := by
          rw [final_spatial_slice_fderiv hG z t]
          simp [ContinuousLinearMap.comp_apply]
        rw [hcomponent]
        have hcoord := PiLp.norm_apply_le
          (PParabolic.HilbertVec.ofVec
            (fun j => (fderiv ℝ G (z,t)) (PParabolic.FunctionSpaces.Internal.basisVec j, 0))) i
        exact hcoord.trans hgradz
      _ = C := by simp [C, Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
  have hLip : LipschitzWith C.toNNReal f := by
    apply lipschitzWith_of_nnnorm_fderiv_le (hf.differentiable (by norm_num))
    intro z
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hC]
    exact hderiv z
  have hspace : ‖x-y‖ ≤ finalSpaceGeometryConstant n * PParabolic.spatialLength (x-y) :=
    final_space_norm_le_spatialLength (x-y)
  have habs : |f x-f y| ≤ C * ‖x-y‖ := by
    calc
      |f x-f y| = dist (f x) (f y) := by rw [Real.dist_eq]
      _ ≤ (C.toNNReal : ℝ) * dist x y := hLip.dist_le_mul x y
      _ = C * ‖x-y‖ := by rw [Real.coe_toNNReal _ hC, dist_eq_norm]
  calc
    |G (x,t)-G (y,t)| = |f x-f y| := rfl
    _ ≤ C * ‖x-y‖ := habs
    _ ≤ C * (finalSpaceGeometryConstant n * PParabolic.spatialLength (x-y)) :=
      mul_le_mul_of_nonneg_left hspace hC
    _ = ((n : ℝ) * C₁ * finalSpaceGeometryConstant n) *
        PParabolic.spatialLength (x-y) := by simp [C]; ring

private theorem final_cutoff_time_lipschitz
    {n : ℕ} {T C₂ : ℝ} {G : PParabolic.Space n × ℝ → ℝ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hC₂ : 0 ≤ C₂)
    (hgrad : ∀ z, z.2 ∈ Icc (0 : ℝ) T →
      ‖fderiv ℝ G z (0,1)‖ ≤ C₂) :
    ∀ x : PParabolic.Space n, ∀ s t : Icc (0 : ℝ) T,
      |G (x,t)-G (x,s)| ≤ C₂ * |(t : ℝ)-(s : ℝ)| := by
  intro x s t
  let f : ℝ → ℝ := fun u => G (x,u)
  have hf : ContDiff ℝ 1 f :=
    (hG.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)
  have hLip : LipschitzOnWith C₂.toNNReal f (Icc (0 : ℝ) T) := by
    apply Convex.lipschitzOnWith_of_nnnorm_deriv_le
    · intro u hu
      exact (hf.differentiable (by norm_num)).differentiableAt
    · intro u hu
      have hD := hgrad (x,u) hu
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hC₂]
      rw [show deriv f u = (fderiv ℝ G (x,u)) (0,1) by
        exact final_time_slice_deriv hG x u]
      exact hD
    · exact convex_Icc _ _
  have hdist := hLip.dist_le_mul t t.property s s.property
  calc
    |G (x,t)-G (x,s)| = dist (f t) (f s) := by rw [Real.dist_eq]
    _ ≤ (C₂.toNNReal : ℝ) * dist t s := hdist
    _ = C₂ * |(t : ℝ)-(s : ℝ)| := by
      change (C₂.toNNReal : ℝ) * dist (t : ℝ) (s : ℝ) = _
      rw [Real.coe_toNNReal _ hC₂, Real.dist_eq]

private theorem final_smooth_slice_sobolev
    {n : ℕ} {T : ℝ} (p : PParabolic.Exponent) {G : PParabolic.Space n × ℝ → ℝ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hSupport : ∃ K : Set (PParabolic.Space n), IsCompact K ∧
      ∀ t x, x ∉ K → G (x,t) = 0)
    (t : Icc (0 : ℝ) T) :
    ∃ z : PParabolic.Sobolev p
        (isOpen_univ : IsOpen (Set.univ : Set (PParabolic.Space n))),
      ((z.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume] fun x => G (x,t)) ∧
      ((z.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume]
        PParabolic.FunctionSpaces.smoothSpatialGradient (fun x => G (x,t))) := by
  classical
  let g : PParabolic.Space n → ℝ := fun x => G (x,t)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := by
    exact hG.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨K,hK,hzero⟩ := hSupport
  have hgc : HasCompactSupport g := by
    apply HasCompactSupport.intro hK
    intro x hx
    exact hzero t x hx
  have hvm : MemLp g p.q (volume.restrict (Set.univ : Set (PParabolic.Space n))) :=
    (hg.continuous.memLp_of_hasCompactSupport hgc).restrict Set.univ
  have hgm : MemLp (PParabolic.FunctionSpaces.smoothSpatialGradient g) p.q
      (volume.restrict (Set.univ : Set (PParabolic.Space n))) :=
    PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient (D := Set.univ) p hg hgc
  let pair : PParabolic.FunctionSpaces.SobolevLpPair p Set.univ :=
    PParabolic.FunctionSpaces.Internal.supportedSmoothPair p Set.univ g hg hgc
  have hv : (pair.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict Set.univ] g := by
    simpa only [pair, PParabolic.FunctionSpaces.Internal.supportedSmoothPair, WithLp.toLp_fst,
      Lp.toLp_coeFn] using hvm.coeFn_toLp
  have hgAE : (pair.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict Set.univ]
      PParabolic.FunctionSpaces.smoothSpatialGradient g := by
    simpa only [pair, PParabolic.FunctionSpaces.Internal.supportedSmoothPair, WithLp.toLp_snd,
      Lp.toLp_coeFn] using hgm.coeFn_toLp
  have hweak : PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ g
      (fun x i => (fderiv ℝ g x) (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    PParabolic.FunctionSpaces.Internal.hasWeakGradientOn_supportedSmooth hg hgc (subset_univ _)
  have hpair : pair ∈ PParabolic.FunctionSpaces.Internal.sobolevGraph p
      (isOpen_univ : IsOpen (Set.univ : Set (PParabolic.Space n))) := by
    change PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ (pair.fst : PParabolic.Space n → ℝ)
      (fun x i => pair.snd x i)
    apply PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae hv.symm
    · intro i
      filter_upwards [hgAE.symm] with x hx
      exact congrArg (fun v : PParabolic.HilbertVec n => v i) hx
    · exact hweak
  refine ⟨⟨pair,hpair⟩, ?_, ?_⟩
  · simpa only [pair, PParabolic.FunctionSpaces.Internal.supportedSmoothPair, WithLp.toLp_fst,
      Lp.toLp_coeFn, Measure.restrict_univ] using hvm.coeFn_toLp
  · simpa only [pair, PParabolic.FunctionSpaces.Internal.supportedSmoothPair, WithLp.toLp_snd,
      Lp.toLp_coeFn, Measure.restrict_univ] using hgm.coeFn_toLp

/-- One fixed smooth cutoff datum and one resolvent parameter yield the
boundary approximation and bounded distributional source in E:final.  The
spatial field is the canonical difference-quotient weak gradient of this same
continuous resolvent representative. -/
theorem _root_.PParabolic.Equation.Internal.Resolutivity.Data.exists_final_boundary_approximation_with_bounded_source
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {T r : ℝ} (hT : 0 < T) (hr : 0 < r) (x : PParabolic.Space n)
    (Θ : Set (PParabolic.Space n × ℝ)) (_hΘopen : IsOpen Θ)
    (hΘbdd : Bornology.IsBounded Θ)
    (hΘQ : closure Θ ⊆
      ({y : PParabolic.Space n | PParabolic.spatialLength (y-x) < r} ×ˢ Ioo (0 : ℝ) T))
    (f : C(frontier Θ, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : PParabolic.Space n × Icc (0 : ℝ) T → ℝ,
      let D₀ : Set (PParabolic.Space n) :=
        {y | PParabolic.spatialLength (y-x) < r}
      let Q : Set (PParabolic.Space n × ℝ) := D₀ ×ˢ Ioo (0 : ℝ) T
      let Fbar : PParabolic.Space n × ℝ → ℝ :=
        PParabolic.Equation.Internal.Resolutivity.Data.clampedExtension hT F
      let a : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
        PParabolic.Equation.Internal.Resolutivity.Data.spatialDifferenceQuotientLimit Fbar
      let b : PParabolic.Space n × ℝ → ℝ :=
        PParabolic.Equation.Internal.Resolutivity.Data.temporalDifferenceQuotientLimit Fbar
      let boundaryTime : frontier Θ → Icc (0 : ℝ) T := fun z =>
        ⟨z.val.2, ⟨(hΘQ (frontier_subset_closure z.property)).2.1.le,
          (hΘQ (frontier_subset_closure z.property)).2.2.le⟩⟩
      let boundaryError : frontier Θ → ℝ := fun z =>
        ‖F (z.val.1, boundaryTime z) - f z‖
      ContinuousOn F (closure D₀ ×ˢ (Set.univ : Set (Icc (0 : ℝ) T))) ∧
      sSup (Set.range boundaryError) < ε ∧
      Measurable a ∧ MemLp Fbar (⊤ : ℝ≥0∞) (volume.restrict Q) ∧
      MemLp a (⊤ : ℝ≥0∞) (volume.restrict Q) ∧
      MemLp a p.q (volume.restrict Q) ∧
      MemLp b (⊤ : ℝ≥0∞) (volume.restrict Q) ∧
      (∀ t : Icc (0 : ℝ) T, ∀ i : Fin n,
        PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn D₀ i (fun y => F (y,t))
          (fun y => a (y,t) i)) ∧
      (∀ φ : PParabolic.Space n × ℝ → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Q →
        -(∫ z in Q, Fbar z * (fderiv ℝ φ z (0,1)) ∂volume) =
          ∫ z in Q, b z * φ z ∂volume) ∧
      ∃ source : PParabolic.Space n × ℝ → ℝ,
        Measurable source ∧
        (∀ φ : PParabolic.Space n × ℝ → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Q →
          ∫ z in Q,
            (-Fbar z * (fderiv ℝ φ z (0,1)) +
              inner ℝ (PParabolic.Equation.pFlux p (a z))
                (PParabolic.Equation.Internal.Resolutivity.Data.sourceSpatialGradient φ z)) ∂volume =
          ∫ z in Q, source z * φ z ∂volume) ∧
        ∃ C : ℝ, ∀ᵐ z ∂(volume.restrict Q), |source z| ≤ C := by
  classical
  let D₀ : Set (PParabolic.Space n) := {y | PParabolic.spatialLength (y-x) < r}
  have hD₀open : IsOpen D₀ := by
    have hc : Continuous (fun y : PParabolic.Space n => PParabolic.spatialLength (y-x)) := by
      have hvec : Continuous (fun y : PParabolic.Space n => PParabolic.HilbertVec.ofVec (y-x)) :=
        (PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)
      simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using hvec.norm
    exact isOpen_Iio.preimage hc
  let Cgeom : ℝ := Wiener.Resolutivity.Data.finalSpaceGeometryConstant n
  have hCgeom : 0 ≤ Cgeom := norm_nonneg _
  have hD₀bdd : Bornology.IsBounded D₀ := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨‖x‖ + Cgeom*r, ?_⟩
    intro y hy
    have hxy : ‖y-x‖ ≤ Cgeom * PParabolic.spatialLength (y-x) :=
      Wiener.Resolutivity.Data.final_space_norm_le_spatialLength (y-x)
    calc
      ‖y‖ = ‖x + (y-x)‖ := by congr 1; abel
      _ ≤ ‖x‖ + ‖y-x‖ := norm_add_le _ _
      _ ≤ ‖x‖ + Cgeom * PParabolic.spatialLength (y-x) := add_le_add_right hxy ‖x‖
      _ ≤ ‖x‖ + Cgeom*r :=
        add_le_add_right (mul_le_mul_of_nonneg_left hy.le hCgeom) (‖x‖)
  have hKΘ : IsCompact (frontier Θ) :=
    hΘbdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  let boundaryTime : frontier Θ → Icc (0 : ℝ) T := fun z =>
    ⟨z.val.2, ⟨(hΘQ (frontier_subset_closure z.property)).2.1.le,
      (hΘQ (frontier_subset_closure z.property)).2.2.le⟩⟩
  let c : Fin (n+1) → C(frontier Θ, ℝ) := Fin.cases
    ⟨fun z => z.val.2, continuous_snd.comp continuous_subtype_val⟩
    (fun i => ⟨fun z => z.val.1 i,
      (continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)⟩)
  have hε3 : 0 < ε/3 := by positivity
  have hpoly := PParabolic.FunctionSpaces.Internal.exists_polynomial_uniform_approximation_on_compact_set
    hn (frontier Θ) hKΘ f (ε/3) hε3
  dsimp only at hpoly
  change ∃ P : MvPolynomial (Fin (n+1)) ℝ,
      sSup (Set.range fun z : frontier Θ => ‖(MvPolynomial.aeval c P - f) z‖) < ε/3 ∧
      (¬ (frontier Θ).Nonempty → P = 0) at hpoly
  obtain ⟨P,hPsup,_hPempty⟩ := hpoly
  have hErrCont : Continuous
      (fun z : frontier Θ => ‖(MvPolynomial.aeval c P - f) z‖) := by fun_prop
  have : CompactSpace (frontier Θ) := (isCompact_iff_compactSpace).mp hKΘ
  have hErrBdd : BddAbove
      (Set.range fun z : frontier Θ => ‖(MvPolynomial.aeval c P - f) z‖) := by
    rw [← image_univ]
    exact (isCompact_univ.image hErrCont).bddAbove
  have hPpoint : ∀ z : frontier Θ,
      |MvPolynomial.eval (Wiener.Resolutivity.Data.finalFinCoordinates z.val) P - f z| < ε/3 := by
    intro z
    have hle := le_csSup hErrBdd ⟨z,rfl⟩
    have hstrict := lt_of_le_of_lt hle hPsup
    have heval : (MvPolynomial.aeval c P) z =
        MvPolynomial.eval (Wiener.Resolutivity.Data.finalFinCoordinates z.val) P := by
      calc
        (MvPolynomial.aeval c P) z =
            MvPolynomial.eval (fun i => c i z) P :=
          MvPolynomial.comp_aeval_apply c (ContinuousMap.evalAlgHom ℝ ℝ z) P
        _ = MvPolynomial.eval (Wiener.Resolutivity.Data.finalFinCoordinates z.val) P := by
          have hcoords : (fun i => c i z) = Wiener.Resolutivity.Data.finalFinCoordinates z.val := by
            funext i
            induction i using Fin.cases with
            | zero => simp [c, Wiener.Resolutivity.Data.finalFinCoordinates]
            | succ j => simp [c, Wiener.Resolutivity.Data.finalFinCoordinates]
          rw [hcoords]
    have hstrict' : |(MvPolynomial.aeval c P) z - f z| < ε/3 := by
      simpa only [Real.norm_eq_abs, ContinuousMap.sub_apply] using hstrict
    rw [heval] at hstrict'
    exact hstrict'
  obtain ⟨G₀,hG₀smooth,⟨K,hK,hGzero⟩,
    hG₀near,
    ⟨_C₀,C₁,C₂,C₃,hCsign,_hG₀bound,hG₀grad,hG₀time,hEnergy⟩⟩ :=
      PParabolic.FunctionSpaces.Internal.Resolutivity.exists_spaceTime_polynomial_cutoff p hn x r T hr hT
        (MvPolynomial.rename Wiener.Resolutivity.Data.finalFinToSum P)
  open PParabolic.FunctionSpaces.Internal.Periodic in
  open PParabolic.Equation.Internal.Resolutivity.Periodic in
  obtain ⟨ell, hell, hcube⟩ :=
    exists_period_for_compact_sets x hK hD₀bdd.isCompact_closure
  let _ : Fact (0 < ell) := ⟨hell⟩
  have hKcube : K ⊆ cube ell x := fun y hy => hcube (Or.inl hy)
  have hDcube : closure D₀ ⊆ cube ell x := fun y hy => hcube (Or.inr hy)
  have hDsub : D₀ ⊆ cube ell x := subset_closure.trans hDcube
  let Gtor : FlatTorus n ell × ℝ → ℝ := periodize ell G₀
  obtain ⟨hGsmooth, hGnear⟩ :=
    periodize_closed_slab_datum x D₀ hDcube hG₀smooth hK hKcube (fun y t hy => hGzero t y hy) hG₀near
  let G : FlatTorus n ell × Icc (0 : ℝ) T → ℝ := fun z => Gtor (z.1,z.2)
  obtain ⟨M,Lx,Lt,B,hM,hLx,hLt,hB,hG,hGslice,hGabs,hGsp,hGt,hGE⟩ :=
    smooth_torus_datum_bounds (T := T) p Gtor hGsmooth
  obtain ⟨δ,hδ,huniform⟩ := torus_resolvent_slab_uniform p G hLx hGsp B hB hGE (ε/3) hε3
  let lam := δ / 2
  have hlam : 0 < lam := half_pos hδ
  have hlamδ : lam < δ := half_lt_self hδ
  obtain ⟨S⟩ := exists_torus_resolvent_slab p hlam G M Lx Lt hLx hLt hGslice hGabs hGsp hGt
  have hsmall := huniform lam hlam hlamδ S
  have hprops := torus_chart_bounded_source hT hlam hLx hLt hG hGabs S x hD₀open hD₀bdd hDsub
  let F : PParabolic.Space n × Icc (0 : ℝ) T → ℝ := pullbackSlab S.rep
  let boundaryError : frontier Θ → ℝ := fun w =>
    ‖F (w.val.1,boundaryTime w) - f w‖
  have hboundaryPoint : ∀ w : frontier Θ, boundaryError w < 2*ε/3 := by
    intro w
    have hcut : periodize ell G₀ (quotient ell w.val.1,w.val.2) =
        MvPolynomial.eval (Sum.elim w.val.1 (fun _ => w.val.2))
          (MvPolynomial.rename Wiener.Resolutivity.Data.finalFinToSum P) := by
      exact subset_of_mem_nhdsSet hGnear
        ⟨subset_closure (hΘQ (frontier_subset_closure w.property)).1,
          (boundaryTime w).property⟩
    have hcutval : G (quotient ell w.val.1,boundaryTime w) =
        MvPolynomial.eval (Wiener.Resolutivity.Data.finalFinCoordinates w.val) P :=
      hcut.trans (Wiener.Resolutivity.Data.final_eval_rename P w.val)
    change ‖F (w.val.1,boundaryTime w) - f w‖ < 2*ε/3
    rw [Real.norm_eq_abs]
    calc
      |F (w.val.1,boundaryTime w) - f w| ≤
          |F (w.val.1,boundaryTime w) - G (quotient ell w.val.1,boundaryTime w)| +
          |G (quotient ell w.val.1,boundaryTime w) - f w| := abs_sub_le _ _ _
      _ < ε/3 + ε/3 := add_lt_add (hsmall (quotient ell w.val.1,boundaryTime w))
          (hcutval ▸ hPpoint w)
      _ = 2*ε/3 := by ring
  have hBoundary : sSup (Set.range boundaryError) < ε := by
    by_cases hne : (frontier Θ).Nonempty
    · obtain ⟨w,hw⟩ := hne
      let z : frontier Θ := ⟨w,hw⟩
      apply lt_of_le_of_lt ?_ (by linarith : 2*ε/3 < ε)
      apply csSup_le
      · exact ⟨boundaryError z, z, rfl⟩
      · rintro q ⟨w,rfl⟩
        exact (hboundaryPoint w).le
    · have hrange : Set.range boundaryError = ∅ := by
        ext q
        constructor
        · rintro ⟨w,hw⟩
          exact hne ⟨w.val,w.property⟩
        · simp
      rw [hrange, Real.sSup_empty]
      exact hε
  rcases hprops with ⟨hF, hA, hFtop, hAtop, hAp, hBtop, hWeak, hTime, hMeas, hPDE, hBound⟩
  exact ⟨F, hF.continuousOn, hBoundary, hA, hFtop, hAtop, hAp, hBtop, hWeak, hTime, _, hMeas, hPDE,
    Lt + 2 * M / lam, hBound⟩

end Wiener.Resolutivity.Data
end
