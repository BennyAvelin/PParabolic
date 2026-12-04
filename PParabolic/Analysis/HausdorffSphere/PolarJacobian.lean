/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import PParabolic.Analysis.HausdorffSphere.Tangency
public import Mathlib.Analysis.InnerProductSpace.ProdL2
namespace SpherePolar
end SpherePolar

public section
noncomputable section
open Set Metric Module MeasureTheory
open scoped InnerProductSpace ContDiff ENNReal
namespace SpherePolar
 theorem _root_.PParabolic.Analysis.Internal.SpherePolar.det_gram_radial {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : E) (w : Fin d → E)
    (hv : ‖v‖ = 1) (hw : ∀ i, ⟪v, w i⟫_ℝ = 0) :
    (Matrix.gram ℝ (Fin.cons v w)).det = (Matrix.gram ℝ w).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [Matrix.gram, hv, hw, Matrix.submatrix]

 theorem _root_.PParabolic.Analysis.Internal.SpherePolar.scaled_det_gram_radial {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : E) (w : Fin d → E) (r : ℝ)
    (hv : ‖v‖ = 1) (hw : ∀ i, ⟪v, w i⟫_ℝ = 0) :
    (Matrix.gram ℝ (Fin.cons v (fun i => r • w i))).det =
      r ^ (2*d) * (Matrix.gram ℝ w).det := by
  rw [PParabolic.Analysis.Internal.SpherePolar.det_gram_radial v _ hv (by intro i; simp [inner_smul_right, hw])]
  have h : Matrix.gram ℝ (fun i => r • w i) = (r*r) • Matrix.gram ℝ w := by
    ext i j
    simp [Matrix.gram_apply, inner_smul_left, inner_smul_right, mul_assoc]
  rw [h, Matrix.det_smul]
  simp [mul_pow, ← pow_add, two_mul]
private theorem abs_det_of_radial_columns {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d+1)))
    (L : EuclideanSpace ℝ (Fin (d+1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d+1)))
    (b : OrthonormalBasis (Fin (d+1)) ℝ (EuclideanSpace ℝ (Fin (d+1))))
    (a : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin (d+1))) (r : ℝ) (hr : 0 ≤ r)
    (hv : ‖v‖ = 1) (hw : ∀ i, ⟪v, A (a i)⟫_ℝ = 0)
    (hL : (fun i => L (b i)) = Fin.cons v (fun j => r • A (a j))) :
    |L.det| = r^d * A.normDet := by
  have hsq := L.normDet_sq_eq_det_gram b
  have heq : (fun i => L (b i)) = Fin.cons v (fun j => r • A (a j)) := hL
  rw [heq, PParabolic.Analysis.Internal.SpherePolar.scaled_det_gram_radial v _ r hv hw,
    ← A.normDet_sq_eq_det_gram a] at hsq
  rw [L.normDet_eq_abs_det] at hsq
  have hn := A.normDet_nonneg
  have hp : 0 ≤ r^d * A.normDet := mul_nonneg (pow_nonneg hr _) hn
  apply (sq_eq_sq₀ (abs_nonneg _) hp).mp
  calc
    |L.det|^2 = r^(2*d) * A.normDet^2 := by exact_mod_cast hsq
    _ = (r^d * A.normDet)^2 := by ring
end SpherePolar
namespace SpherePolar
/-- Square polar Jacobian in orthonormal coordinates, radial coordinate first. -/
private theorem abs_det_polar_chart {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d+1)))
    (U : Set (EuclideanSpace ℝ (Fin d))) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (hs : ∀ u ∈ U, ‖f u‖ = 1)
    (p : EuclideanSpace ℝ (Fin (d+1)) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin (d+1)) →L[ℝ] ℝ)
    (b : OrthonormalBasis (Fin (d+1)) ℝ (EuclideanSpace ℝ (Fin (d+1))))
    (a : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (hp0 : p (b 0) = 0) (hq0 : q (b 0) = 1)
    (hps : ∀ i, p (b i.succ) = a i) (hqs : ∀ i : Fin d, q (b i.succ) = 0)
    (x : EuclideanSpace ℝ (Fin (d+1))) (hx : p x ∈ U) (hr : 0 < q x) :
    |(fderiv ℝ (fun y => q y • f (p y)) x).det| =
      (q x)^d * (fderiv ℝ f (p x)).toLinearMap.normDet := by
  have hfd : DifferentiableAt ℝ f (p x) :=
    (hf.differentiableOn (by norm_num) (p x) hx).differentiableAt (hU.mem_nhds hx)
  have hd := q.hasFDerivAt.smul (hfd.hasFDerivAt.comp x p.hasFDerivAt)
  change HasFDerivAt (fun y => q y • f (p y)) _ x at hd
  apply abs_det_of_radial_columns (fderiv ℝ f (p x)).toLinearMap
    (fderiv ℝ (fun y => q y • f (p y)) x).toLinearMap b a (f (p x)) (q x)
    hr.le (hs (p x) hx)
  · intro i
    exact PParabolic.Analysis.Internal.SpherePolar.tangent_of_unit_norm hU hx hfd hs (a i)
  · rw [hd.fderiv]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [hp0, hq0]
    · simp [hps, hqs]
end SpherePolar
namespace SpherePolar
/-- Split the first (radial) coordinate from the tangent coordinates. -/
@[expose] def _root_.PParabolic.Analysis.Internal.SpherePolar.radialSplit (d : ℕ) :
    EuclideanSpace ℝ (Fin (d+1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin d) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d+1) => ℝ)).trans
    (Fin.consLinearEquiv ℝ (fun _ : Fin (d+1) => ℝ)).symm.toContinuousLinearEquiv).trans
      (ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm)

@[simp] theorem _root_.PParabolic.Analysis.Internal.SpherePolar.radialSplit_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin (d+1))) :
    PParabolic.Analysis.Internal.SpherePolar.radialSplit d x = (x 0, WithLp.toLp 2 (fun i => x i.succ)) := rfl

@[simp] theorem _root_.PParabolic.Analysis.Internal.SpherePolar.radialSplit_symm_apply (d : ℕ) (r : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    (PParabolic.Analysis.Internal.SpherePolar.radialSplit d).symm (r,u) = WithLp.toLp 2 (Fin.cons r (WithLp.ofLp u)) := rfl

@[expose] def _root_.PParabolic.Analysis.Internal.SpherePolar.tangentProjection (d : ℕ) :
    EuclideanSpace ℝ (Fin (d+1)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))).comp (PParabolic.Analysis.Internal.SpherePolar.radialSplit d).toContinuousLinearMap

@[expose] def _root_.PParabolic.Analysis.Internal.SpherePolar.radialProjection (d : ℕ) : EuclideanSpace ℝ (Fin (d+1)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))).comp (PParabolic.Analysis.Internal.SpherePolar.radialSplit d).toContinuousLinearMap

@[simp] theorem _root_.PParabolic.Analysis.Internal.SpherePolar.tangentProjection_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin (d+1))) :
    PParabolic.Analysis.Internal.SpherePolar.tangentProjection d x = WithLp.toLp 2 (fun i => x i.succ) := rfl
@[simp] theorem _root_.PParabolic.Analysis.Internal.SpherePolar.radialProjection_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin (d+1))) :
    PParabolic.Analysis.Internal.SpherePolar.radialProjection d x = x 0 := rfl

@[expose] def _root_.PParabolic.Analysis.Internal.SpherePolar.squarePolar {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d+1)))
    (x : EuclideanSpace ℝ (Fin (d+1))) : EuclideanSpace ℝ (Fin (d+1)) :=
  PParabolic.Analysis.Internal.SpherePolar.radialProjection d x • f (PParabolic.Analysis.Internal.SpherePolar.tangentProjection d x)

theorem _root_.PParabolic.Analysis.Internal.SpherePolar.abs_det_squarePolar {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d+1)))
    (U : Set (EuclideanSpace ℝ (Fin d))) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (hs : ∀ u ∈ U, ‖f u‖ = 1)
    (x : EuclideanSpace ℝ (Fin (d+1)))
    (hx : PParabolic.Analysis.Internal.SpherePolar.tangentProjection d x ∈ U) (hr : 0 < PParabolic.Analysis.Internal.SpherePolar.radialProjection d x) :
    |(fderiv ℝ (PParabolic.Analysis.Internal.SpherePolar.squarePolar f) x).det| =
      (PParabolic.Analysis.Internal.SpherePolar.radialProjection d x)^d * (fderiv ℝ f (PParabolic.Analysis.Internal.SpherePolar.tangentProjection d x)).toLinearMap.normDet := by
  apply SpherePolar.abs_det_polar_chart f U hU hf hs (PParabolic.Analysis.Internal.SpherePolar.tangentProjection d) (PParabolic.Analysis.Internal.SpherePolar.radialProjection d)
    (EuclideanSpace.basisFun (Fin (d+1)) ℝ) (EuclideanSpace.basisFun (Fin d) ℝ)
    ?_ ?_ ?_ ?_ x hx hr
  · ext i
    simp [EuclideanSpace.basisFun_apply]
  · simp [EuclideanSpace.basisFun_apply]
  · intro i
    ext j
    simp [EuclideanSpace.basisFun_apply, PiLp.single_apply]
  · intro i
    simp [EuclideanSpace.basisFun_apply]
end SpherePolar
namespace SpherePolar
open MeasureTheory
open scoped ENNReal

theorem _root_.PParabolic.Analysis.Internal.SpherePolar.measurePreserving_radialSplit (d : ℕ) : MeasurePreserving (PParabolic.Analysis.Internal.SpherePolar.radialSplit d) := by
  have h := ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (PiLp.volume_preserving_toLp (Fin d))).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0).comp
      (PiLp.volume_preserving_ofLp (Fin (d+1))))
  rw [Measure.volume_eq_prod]
  convert h using 1
  funext x
  apply Prod.ext
  · rfl
  · ext i
    rfl
end SpherePolar
namespace SpherePolar
 theorem _root_.PParabolic.Analysis.Internal.SpherePolar.differentiableAt_squarePolar {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d+1)))
    (x : EuclideanSpace ℝ (Fin (d+1)))
    (hf : DifferentiableAt ℝ f (PParabolic.Analysis.Internal.SpherePolar.tangentProjection d x)) :
    DifferentiableAt ℝ (PParabolic.Analysis.Internal.SpherePolar.squarePolar f) x :=
  (PParabolic.Analysis.Internal.SpherePolar.radialProjection d).differentiableAt.smul
    (hf.comp x (PParabolic.Analysis.Internal.SpherePolar.tangentProjection d).differentiableAt)
end SpherePolar
namespace SpherePolar
open MeasureTheory
open scoped ENNReal
/-- The literal chart polar map on the usual product parameter space. -/
@[expose] def _root_.PParabolic.Analysis.Internal.SpherePolar.polar {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d+1)))
    (z : EuclideanSpace ℝ (Fin d) × ℝ) : EuclideanSpace ℝ (Fin (d+1)) := z.2 • f z.1

@[expose] def _root_.PParabolic.Analysis.Internal.SpherePolar.chartCoordinates (d : ℕ) :
    EuclideanSpace ℝ (Fin (d+1)) ≃L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ :=
  (PParabolic.Analysis.Internal.SpherePolar.radialSplit d).trans (ContinuousLinearEquiv.prodComm ℝ ℝ (EuclideanSpace ℝ (Fin d)))

private theorem polar_comp_chartCoordinates {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d+1))) :
    PParabolic.Analysis.Internal.SpherePolar.polar f ∘ PParabolic.Analysis.Internal.SpherePolar.chartCoordinates d = PParabolic.Analysis.Internal.SpherePolar.squarePolar f := rfl
end SpherePolar
namespace SpherePolar
open MeasureTheory
 theorem _root_.PParabolic.Analysis.Internal.SpherePolar.abs_det_polar_in_coordinates {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d+1)))
    (U : Set (EuclideanSpace ℝ (Fin d))) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (hs : ∀ u ∈ U, ‖f u‖ = 1)
    (u : EuclideanSpace ℝ (Fin d)) (hu : u ∈ U) (r : ℝ) (hr : 0 < r) :
    |(fderiv ℝ (PParabolic.Analysis.Internal.SpherePolar.polar f ∘ PParabolic.Analysis.Internal.SpherePolar.chartCoordinates d) ((PParabolic.Analysis.Internal.SpherePolar.chartCoordinates d).symm (u,r))).det| =
      r^d * (fderiv ℝ f u).toLinearMap.normDet := by
  have hp : PParabolic.Analysis.Internal.SpherePolar.tangentProjection d ((PParabolic.Analysis.Internal.SpherePolar.chartCoordinates d).symm (u,r)) = u := by
    change (PParabolic.Analysis.Internal.SpherePolar.radialSplit d ((PParabolic.Analysis.Internal.SpherePolar.radialSplit d).symm (r,u))).2 = u
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have hq : PParabolic.Analysis.Internal.SpherePolar.radialProjection d ((PParabolic.Analysis.Internal.SpherePolar.chartCoordinates d).symm (u,r)) = r := by
    change (PParabolic.Analysis.Internal.SpherePolar.radialSplit d ((PParabolic.Analysis.Internal.SpherePolar.radialSplit d).symm (r,u))).1 = r
    rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [SpherePolar.polar_comp_chartCoordinates]
  simpa only [hp,hq] using PParabolic.Analysis.Internal.SpherePolar.abs_det_squarePolar f U hU hf hs
    ((PParabolic.Analysis.Internal.SpherePolar.chartCoordinates d).symm (u,r)) (by rwa [hp]) (by rwa [hq])
end SpherePolar
namespace SpherePolar
/-- Assuming `hU` is open, `hu` lies in `U`, `hf` is differentiable at `u`,
`hs` maps `U` to the unit sphere, and `hr` is positive, the norm determinant
of the polar map at `(u,r)` is `r^d` times the norm determinant of `f` at `u`. -/
private theorem normDet_fderiv_polar (d : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d+1)))
    (U : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (hU : IsOpen U) (hu : u ∈ U) (hf : DifferentiableAt ℝ f u)
    (hs : ∀ v ∈ U, ‖f v‖ = 1) (hr : 0 < r) :
    (fderiv ℝ (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) =>
      z.snd • f z.fst) (WithLp.toLp 2 (u,r))).toLinearMap.normDet =
      r^d * (fderiv ℝ f u).toLinearMap.normDet := by
  let P := WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)
  let a := EuclideanSpace.basisFun (Fin d) ℝ
  let b := a.prod (OrthonormalBasis.singleton (Fin 1) ℝ)
  let p : P →L[ℝ] EuclideanSpace ℝ (Fin d) := WithLp.fstL 2 ℝ _ _
  let q : P →L[ℝ] ℝ := WithLp.sndL 2 ℝ _ _
  let L : P →L[ℝ] EuclideanSpace ℝ (Fin (d+1)) :=
    r • (fderiv ℝ f u).comp p + q.smulRight (f u)
  have hf' : HasFDerivAt f (fderiv ℝ f u) (p (WithLp.toLp 2 (u,r))) := hf.hasFDerivAt
  have hd : HasFDerivAt (fun z : P => z.snd • f z.fst) L (WithLp.toLp 2 (u,r)) :=
    q.hasFDerivAt.smul (hf'.comp (WithLp.toLp 2 (u,r)) p.hasFDerivAt)
  rw [hd.fderiv]
  have hc : ∀ i, L (b i) = Sum.elim (fun j => r • fderiv ℝ f u (a j)) (fun _ => f u) i := by
    intro i
    simp only [b, OrthonormalBasis.prod_apply]
    cases i with
    | inl j =>
      change r • fderiv ℝ f u (a j) + (0:ℝ) • f u = r • fderiv ℝ f u (a j)
      simp
    | inr j =>
      simp only [Sum.elim_inr, Function.comp_apply, OrthonormalBasis.singleton_apply]
      change r • fderiv ℝ f u 0 + (1:ℝ) • f u = f u
      simp
  have hg : Matrix.gram ℝ (fun i => L (b i)) = Matrix.fromBlocks
      ((r*r) • Matrix.gram ℝ (fun i => fderiv ℝ f u (a i)))
      (0 : Matrix (Fin d) (Fin 1) ℝ) 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [hc, Matrix.gram_apply, inner_smul_left, inner_smul_right, mul_assoc]
    · have ht : ⟪fderiv ℝ f u (a i), f u⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact PParabolic.Analysis.Internal.SpherePolar.tangent_of_unit_norm hU hu hf hs (a i)
      simpa [hc, Matrix.gram_apply, inner_smul_left] using congrArg (fun t : ℝ => r*t) ht
    · simp [hc, Matrix.gram_apply, inner_smul_right, PParabolic.Analysis.Internal.SpherePolar.tangent_of_unit_norm hU hu hf hs]
    · simp [hc, Matrix.gram_apply, hs u hu, Subsingleton.elim i j]
  have hsq := L.toLinearMap.normDet_sq_eq_det_gram b
  change L.toLinearMap.normDet^2 = (Matrix.gram ℝ (fun i => L (b i))).det at hsq
  have ha := (fderiv ℝ f u).toLinearMap.normDet_sq_eq_det_gram a
  change (fderiv ℝ f u).toLinearMap.normDet^2 =
    (Matrix.gram ℝ (fun i => fderiv ℝ f u (a i))).det at ha
  rw [hg, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, Matrix.det_smul, ← ha] at hsq
  simp only [Fintype.card_fin] at hsq
  have hn : 0 ≤ r^d * (fderiv ℝ f u).toLinearMap.normDet :=
    mul_nonneg (pow_nonneg hr.le d) (LinearMap.normDet_nonneg _)
  apply (sq_eq_sq₀ (LinearMap.normDet_nonneg _) hn).mp
  calc
    L.toLinearMap.normDet^2 = (r*r)^d * (fderiv ℝ f u).toLinearMap.normDet^2 := by
      exact_mod_cast hsq
    _ = (r^d * (fderiv ℝ f u).toLinearMap.normDet)^2 := by ring
end SpherePolar
