/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Classes
public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingSolution
public import PParabolic.Elliptic.PoissonTimeData
public import PParabolic.Dirichlet.LipschitzCylinder.DirichletBarriers.LateralCapData
public import PParabolic.Dirichlet.LipschitzCylinder.DirichletBarriers.BottomBarriers
public import PParabolic.Analysis.SmoothCompactApproximation
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.LocallyUniformLimit
public import PParabolic.Dirichlet.Comparison.ContinuousDirichlet.PoissonConstruction
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.Regularity
public import PParabolic.FunctionSpaces.Sobolev.CompactSobolevLocality
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open Wiener.Replacement Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Comparison

private theorem poisson_contDiff_one_w1p {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (f : PParabolic.Space n → ℝ) (hf : ContDiff ℝ 1 f) :
    ∃ u : PParabolic.FunctionSpaces.W1pFunction D p.q, u.toFun = f ∧
      u.grad = (fun x i => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
  refine ⟨{
    toFun := f
    grad := fun x i => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)
    memLp := PParabolic.Elliptic.Internal.Comparison.continuous_memLp_bounded_domain p hD hDb f hf.continuous
    gradMemLp := fun i => PParabolic.Elliptic.Internal.Comparison.continuous_memLp_bounded_domain p hD hDb _
      ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const)
    hasWeakGradient := PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono (subset_univ D)
      (fun i => PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn.of_contDiff_univ (i := i) hf) }, rfl, rfl⟩

private theorem poisson_bottom_slice_gradient {n : ℕ} (p : PParabolic.Exponent)
    (x0 : PParabolic.Space n) (K : ℝ) (y : PParabolic.Space n) :
    PParabolic.HilbertVec.ofVec
      (fun i => fderiv ℝ (fun z : PParabolic.Space n => PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 0 K 0 (z,0))
        y (PParabolic.FunctionSpaces.Internal.basisVec i)) =
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 0 K 0) (y,0) := by
  have he : HasFDerivAt (fun z : PParabolic.Space n => (z,0))
      ((ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod (0 : PParabolic.Space n →L[ℝ] ℝ)) y := by
    exact (hasFDerivAt_id y).prodMk (hasFDerivAt_const (0 : ℝ) y)
  have hcomp := (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_hasFDerivAt p x0 0 K 0 (y,0)).comp y he
  have hjoint := (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_hasFDerivAt p x0 0 K 0 (y,0)).fderiv
  have hslice :
      fderiv ℝ (fun z : PParabolic.Space n => PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 0 K 0 (z,0)) y =
        (fderiv ℝ (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 0 K 0) (y,0)).comp
          ((ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod (0 : PParabolic.Space n →L[ℝ] ℝ)) := by
    have hh := hcomp.fderiv
    rw [← hjoint] at hh
    simpa [Function.comp_def] using hh
  apply PiLp.ext
  intro i
  change fderiv ℝ (fun z : PParabolic.Space n => PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 0 K 0 (z,0)) y
      (PParabolic.FunctionSpaces.Internal.basisVec i) =
    fderiv ℝ (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 0 K 0) (y,0) (PParabolic.FunctionSpaces.Internal.basisVec i,0)
  have hh := congrArg (fun F : PParabolic.Space n →L[ℝ] ℝ => F (PParabolic.FunctionSpaces.Internal.basisVec i)) hslice
  simpa using hh

private theorem poisson_w10p_coordinate_moment_centered {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (T : PParabolic.FunctionSpaces.W10pFunction D p.q) (x0 : PParabolic.Space n) (i : Fin n) :
    (∫ y in D, (y i - x0 i) * T.grad y i) = -(∫ y in D, T.toW1pFunction.toFun y) := by
  obtain ⟨χ, hχ, hcχ, _, _, hone⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff
    hDb.isCompact_closure isOpen_univ (subset_univ (closure D))
  have hχval (y : PParabolic.Space n) (hy : y ∈ D) : χ y = 1 :=
    subset_of_mem_nhdsSet hone (subset_closure hy)
  have hχder (y : PParabolic.Space n) (hy : y ∈ D) : fderiv ℝ χ y = 0 := by
    have he : χ =ᶠ[𝓝 y] (fun _ => (1 : ℝ)) :=
      eventually_nhdsSet_iff_forall.1 hone y (subset_closure hy)
    exact he.fderiv_eq.trans (fderiv_const_apply _)
  let c : PParabolic.Space n → ℝ := fun y => y i - x0 i
  let ψ : PParabolic.Space n → ℝ := fun y => χ y * c y
  have hc : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) c := by
    dsimp [c]
    exact (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).sub contDiff_const
  have hψ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) ψ := by
    dsimp [ψ]
    exact hχ.mul hc
  have hcψ : HasCompactSupport ψ := by
    dsimp [ψ]
    exact hcχ.mul_right
  have hψval (y : PParabolic.Space n) (hy : y ∈ D) : ψ y = y i - x0 i := by
    simp [ψ, c, hχval y hy]
  have hproj (y : PParabolic.Space n) :
      fderiv ℝ (fun z : PParabolic.Space n => z i) y (PParabolic.FunctionSpaces.Internal.basisVec i) = 1 := by
    change fderiv ℝ
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)
        y (PParabolic.FunctionSpaces.Internal.basisVec i) = 1
    rw [ContinuousLinearMap.fderiv]
    simp [PParabolic.FunctionSpaces.Internal.basisVec]
  have hcoordder (y : PParabolic.Space n) :
      fderiv ℝ (fun z : PParabolic.Space n => z i - x0 i) y (PParabolic.FunctionSpaces.Internal.basisVec i) = 1 := by
    change fderiv ℝ ((fun z : PParabolic.Space n => z i) - (fun _ : PParabolic.Space n => x0 i))
      y (PParabolic.FunctionSpaces.Internal.basisVec i) = 1
    rw [fderiv_sub (by fun_prop : DifferentiableAt ℝ (fun z : PParabolic.Space n => z i) y)
      (differentiableAt_const (x0 i))]
    simp [hproj]
  have hψder (y : PParabolic.Space n) (hy : y ∈ D) : fderiv ℝ ψ y (PParabolic.FunctionSpaces.Internal.basisVec i) = 1 := by
    change fderiv ℝ (χ * c) y (PParabolic.FunctionSpaces.Internal.basisVec i) = 1
    have hχD : DifferentiableAt ℝ χ y := (hχ.differentiable (by norm_num)).differentiableAt
    have hcD : DifferentiableAt ℝ c y := (hc.differentiable (by norm_num)).differentiableAt
    rw [fderiv_mul hχD hcD]
    rw [hχder y hy, hχval y hy]
    simpa only [one_smul, smul_zero, add_zero] using hcoordder y
  have hweak := PParabolic.Elliptic.Internal.Comparison.w10p_zero_extension_weakGradient p hD T
  have hpart := hweak i ψ hψ hcψ (subset_univ _)
  simp only [Measure.restrict_univ] at hpart
  have hleft : (fun y => D.indicator T.toW1pFunction.toFun y *
      fderiv ℝ ψ y (PParabolic.FunctionSpaces.Internal.basisVec i)) =
      D.indicator (fun y => T.toW1pFunction.toFun y * fderiv ℝ ψ y (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
    funext y
    by_cases hy : y ∈ D <;> simp [hy]
  have hright : (fun y => D.indicator (fun z => T.grad z i) y * ψ y) =
      D.indicator (fun y => T.grad y i * ψ y) := by
    funext y
    by_cases hy : y ∈ D <;> simp [hy]
  rw [hleft, hright, integral_indicator hD.measurableSet,
    integral_indicator hD.measurableSet] at hpart
  have hT : (∫ y in D, T.toW1pFunction.toFun y) =
      -(∫ y in D, T.grad y i * ψ y) := by
    calc
      (∫ y in D, T.toW1pFunction.toFun y) =
          ∫ y in D, T.toW1pFunction.toFun y * fderiv ℝ ψ y (PParabolic.FunctionSpaces.Internal.basisVec i) := by
            apply integral_congr_ae
            filter_upwards [ae_restrict_mem hD.measurableSet] with y hy
            rw [hψder y hy]
            ring
      _ = -(∫ y in D, T.grad y i * ψ y) := hpart
  calc
    (∫ y in D, (y i - x0 i) * T.grad y i) =
        ∫ y in D, T.grad y i * ψ y := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem hD.measurableSet] with y hy
          rw [hψval y hy]
          ring
    _ = -(∫ y in D, T.toW1pFunction.toFun y) := by linarith [hT]

private theorem poisson_radial_field_weak {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (x0 : PParabolic.Space n) (T : PParabolic.FunctionSpaces.W10pFunction D p.q) :
    (∫ y in D, inner ℝ (-((1/(n:ℝ)) • PParabolic.HilbertVec.ofVec (y-x0)))
      (PParabolic.HilbertVec.ofVec (T.grad y))) = ∫ y in D, T.toW1pFunction.toFun y := by
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hcoordLp (i : Fin n) :
      MemLp (fun y : PParabolic.Space n => y i - x0 i) p.dual.q (volume.restrict D) :=
    PParabolic.Elliptic.Internal.Comparison.continuous_memLp_bounded_domain p.dual hD hDb (fun y => y i - x0 i) (by fun_prop)
  have hcoordInt (i : Fin n) :
      Integrable (fun y : PParabolic.Space n => (y i - x0 i) * T.grad y i) (volume.restrict D) :=
    (hcoordLp i).integrable_mul (T.gradMemLp i)
  have hsum : (∫ y in D, ∑ i : Fin n, (y i - x0 i) * T.grad y i) =
      ∑ i : Fin n, (∫ y in D, (y i - x0 i) * T.grad y i) := by
    rw [integral_finsetSum]
    intro i hi
    exact hcoordInt i
  have hpair (y : PParabolic.Space n) :
      inner ℝ (-((1/(n:ℝ)) • PParabolic.HilbertVec.ofVec (y-x0)))
        (PParabolic.HilbertVec.ofVec (T.grad y)) =
      -(1/(n:ℝ)) * ∑ i, (y i-x0 i) * T.grad y i := by
    rw [inner_neg_left, real_inner_smul_left, ← PParabolic.Analysis.Internal.spatialPairing_eq_inner]
    simp only [PParabolic.Analysis.Internal.spatialPairing]
    simp only [Pi.sub_apply]
    ring
  calc
    (∫ y in D, inner ℝ (-((1/(n:ℝ)) • PParabolic.HilbertVec.ofVec (y-x0)))
        (PParabolic.HilbertVec.ofVec (T.grad y))) =
        ∫ y in D, (-(1/(n:ℝ))) * ∑ i, (y i-x0 i) * T.grad y i := by
          apply integral_congr_ae
          exact Eventually.of_forall hpair
    _ = (-(1/(n:ℝ))) * ∑ i : Fin n,
        (∫ y in D, (y i-x0 i) * T.grad y i) := by
          rw [integral_const_mul, hsum]
    _ = (-(1/(n:ℝ))) * ∑ i : Fin n, (-(∫ y in D, T.toW1pFunction.toFun y)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro i hi
          exact poisson_w10p_coordinate_moment_centered p hD hDb T x0 i
    _ = ∫ y in D, T.toW1pFunction.toFun y := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          field_simp [hn0.ne']

private theorem exists_centered_poisson_torsion {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDl : PParabolic.Analysis.HasLipschitzBoundary D) (x0 : PParabolic.Space n) (R : ℝ) (_hR : 0 < R) :
    ∃ H : PParabolic.FunctionSpaces.W1pFunction D p.q,
      H.toFun = (fun y =>
        ((1/(n:ℝ))^(1/(p.val-1))/(p.val/(p.val-1))) *
          (R^(p.val/(p.val-1)) - PParabolic.spatialLength (y-x0)^(p.val/(p.val-1)))) ∧
      PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl H := by
  let q : ℝ := p.val/(p.val-1)
  let K : ℝ := (1/(n:ℝ))^(1/(p.val-1))/q
  have hq : 0 < q := by dsimp [q]; exact div_pos p.pos (sub_pos.mpr p.one_lt)
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hbase : 0 < 1/(n:ℝ) := one_div_pos.mpr hn0
  have hK : 0 < K := by
    dsimp [K]
    exact div_pos (Real.rpow_pos_of_pos hbase _) hq
  have hmul : K*q = (1/(n:ℝ))^(1/(p.val-1)) := by
    dsimp [K, q]
    exact div_mul_cancel₀ _ (ne_of_gt (div_pos p.pos (sub_pos.mpr p.one_lt)))
  have hexp : (1/(p.val-1))*(p.val-1) = 1 := by
    field_simp [ne_of_gt (sub_pos.mpr p.one_lt)]
  have hpow : ((1/(n:ℝ))^(1/(p.val-1)))^(p.val-1) = 1/(n:ℝ) := by
    calc
      ((1/(n:ℝ))^(1/(p.val-1)))^(p.val-1) =
          (1/(n:ℝ))^((1/(p.val-1))*(p.val-1)) := by
            rw [Real.rpow_mul hbase.le]
      _ = 1/(n:ℝ) := by rw [hexp, Real.rpow_one]
  have hfluxcoef : (K*q)^(p.val-1) = 1/(n:ℝ) := by rw [hmul, hpow]
  let J : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 0 K 0
  let B : PParabolic.Space n → ℝ := fun y => J (y,0)
  let f : PParabolic.Space n → ℝ := fun y => K*R^q-B y
  have hJ : ContDiff ℝ 1 J := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_contDiff p x0 0 K 0
  have hemb : ContDiff ℝ 1 (fun y : PParabolic.Space n => (y,(0:ℝ))) := contDiff_id.prodMk contDiff_const
  have hB : ContDiff ℝ 1 B := by dsimp [B,J]; exact hJ.comp hemb
  have hf : ContDiff ℝ 1 f := by dsimp [f]; exact contDiff_const.sub hB
  obtain ⟨H,hHval,hHgrad⟩ := poisson_contDiff_one_w1p p hD hDb f hf
  have hFd (y : PParabolic.Space n) : fderiv ℝ f y = -fderiv ℝ B y := by
    have hBAt : DifferentiableAt ℝ B y := (hB.differentiable (by norm_num)).differentiableAt
    have hder := (hasFDerivAt_const (K*R^q) y).sub hBAt.hasFDerivAt
    change fderiv ℝ ((fun _ : PParabolic.Space n => K*R^q)-B) y = -fderiv ℝ B y
    simpa only [zero_sub] using hder.fderiv
  have hgrad (y : PParabolic.Space n) :
      PParabolic.HilbertVec.ofVec (H.grad y) = -PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient J (y,0) := by
    rw [hHgrad]
    have hgf : PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f y (PParabolic.FunctionSpaces.Internal.basisVec i)) =
        -PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ B y (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
      apply PiLp.ext
      intro i
      change fderiv ℝ f y (PParabolic.FunctionSpaces.Internal.basisVec i) = -(fderiv ℝ B y (PParabolic.FunctionSpaces.Internal.basisVec i))
      rw [hFd]
      rfl
    rw [hgf]
    have hs := poisson_bottom_slice_gradient p x0 K y
    simpa using congrArg Neg.neg hs
  have hHflux (y : PParabolic.Space n) :
      PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (H.grad y)) =
        -((1/(n:ℝ)) • PParabolic.HilbertVec.ofVec (y-x0)) := by
    rw [hgrad y]
    have hodd (z : PParabolic.HilbertVec n) : PParabolic.Equation.pFlux p (-z) = -PParabolic.Equation.pFlux p z := by
      simp only [PParabolic.Equation.pFlux, norm_neg, smul_neg]
    rw [hodd, PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_flux p x0 0 K 0 hK.le (y,0), hfluxcoef]
  have hHeq : PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl H := by
    intro T
    calc
      (∫ y in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (H.grad y)))
          (PParabolic.HilbertVec.ofVec (T.grad y))) =
        ∫ y in D, inner ℝ (-((1/(n:ℝ)) • PParabolic.HilbertVec.ofVec (y-x0)))
          (PParabolic.HilbertVec.ofVec (T.grad y)) := by
            apply integral_congr_ae
            exact Eventually.of_forall (fun y => congrArg (fun z : PParabolic.HilbertVec n =>
              inner ℝ z (PParabolic.HilbertVec.ofVec (T.grad y))) (hHflux y))
      _ = ∫ y in D, T.toW1pFunction.toFun y := poisson_radial_field_weak hn p hD hDb x0 T
  refine ⟨H, ?_, hHeq⟩
  funext y
  rw [hHval]
  dsimp [f,B,J,PParabolic.Equation.Internal.Comparison.bottomPowerBarrier,q,K]
  ring

/-- A positive interior torsion profile is a lower comparison function for the
continuous Poisson representative. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.poisson_extension_strictly_positive {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDl : PParabolic.Analysis.HasLipschitzBoundary D) (g : PParabolic.Space n → ℝ)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q) (heq : PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl b)
    (F : PParabolic.Space n → ℝ) (hFae : F =ᵐ[volume.restrict D] b.toFun)
    (hFcont : ContinuousOn F (closure D))
    (hFboundary : ∀ y ∈ frontier D, F y = g y)
    (hboundary : ∀ y ∈ frontier D, 0 ≤ g y) :
    ∀ x ∈ D, 0 < F x := by
  intro x hx
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds hx)
  let R : ℝ := ρ/2
  have hR : 0 < R := by dsimp [R]; linarith
  have hRρ : R ≤ ρ := by dsimp [R]; linarith
  obtain ⟨H,hHval,hHeq⟩ := Wiener.Comparison.exists_centered_poisson_torsion hn p D hD hDb hDl x R hR
  let q : ℝ := p.val/(p.val-1)
  let K : ℝ := (1/(n:ℝ))^(1/(p.val-1))/q
  have hq : 0 < q := by dsimp [q]; exact div_pos p.pos (sub_pos.mpr p.one_lt)
  have hK : 0 < K := by
    dsimp [K,q]
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    exact div_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hn0) _) (div_pos p.pos (sub_pos.mpr p.one_lt))
  have hHval' : H.toFun = (fun y => K*(R^q-PParabolic.spatialLength (y-x)^q)) := by
    simpa [K,q] using hHval
  let J : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x 0 K 0
  let B : PParabolic.Space n → ℝ := fun y => J (y,0)
  have hJ : ContDiff ℝ 1 J := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_contDiff p x 0 K 0
  have hemb : ContDiff ℝ 1 (fun y : PParabolic.Space n => (y,(0:ℝ))) := contDiff_id.prodMk contDiff_const
  have hB : ContDiff ℝ 1 B := by dsimp [B,J]; exact hJ.comp hemb
  have hprofile : (fun y => K*(R^q-PParabolic.spatialLength (y-x)^q)) =
      fun y => K*R^q-B y := by
    funext y
    simp [B,J,PParabolic.Equation.Internal.Comparison.bottomPowerBarrier]
    ring
  have hHcont : ContinuousOn H.toFun (closure D) := by
    rw [hHval', hprofile]
    exact (continuous_const.sub hB.continuous).continuousOn
  have hHboundary (y : PParabolic.Space n) (hy : y ∈ frontier D) : H.toFun y ≤ F y := by
    have hyout : y ∉ D := by
      intro hyD
      have hyInt : y ∈ interior D := by simpa only [hD.interior_eq] using hyD
      exact hy.2 hyInt
    have hdistbound : dist y x ≤ PParabolic.spatialLength (y-x) := by
      calc
        dist y x = ‖y-x‖ := by rw [dist_eq_norm]
        _ ≤ PParabolic.spatialLength (y-x) := by
          rw [PParabolic.Analysis.spatialLength_eq_norm]
          apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
          intro i
          exact PiLp.norm_apply_le (PParabolic.HilbertVec.ofVec (y-x)) i
    have hdist : ρ ≤ PParabolic.spatialLength (y-x) := by
      apply le_of_not_gt
      intro hlt
      apply hyout
      apply hball
      exact Metric.mem_ball.mpr (hdistbound.trans_lt hlt)
    have hpow : R^q ≤ PParabolic.spatialLength (y-x)^q :=
      Real.rpow_le_rpow (le_of_lt hR) (hRρ.trans hdist) hq.le
    have hHnonpos : H.toFun y ≤ 0 := by
      rw [hHval']
      exact mul_nonpos_of_nonneg_of_nonpos hK.le (sub_nonpos.mpr hpow)
    calc
      H.toFun y ≤ 0 := hHnonpos
      _ ≤ F y := by rw [hFboundary y hy]; exact hboundary y hy
  have hraw : (fun y => H.toFun y-b.toFun y) =ᵐ[volume.restrict D]
      (fun y => H.toFun y-F y) := by
    filter_upwards [hFae] with y hy
    rw [hy]
  let nb : PParabolic.FunctionSpaces.W1pFunction D p.q := {
    toFun := fun y => -b.toFun y
    grad := fun y i => -b.grad y i
    memLp := b.memLp.neg
    gradMemLp := fun i => (b.gradMemLp i).neg
    hasWeakGradient := by
      simpa only [Pi.smul_apply,smul_eq_mul,neg_one_mul] using
        PParabolic.FunctionSpaces.Internal.weakGradient_smul (-1) b.hasWeakGradient }
  let d : PParabolic.FunctionSpaces.W1pFunction D p.q := {
    toFun := fun y => H.toFun y-F y
    grad := fun y i => H.grad y i-b.grad y i
    memLp := MemLp.ae_eq hraw (H.memLp.sub b.memLp)
    gradMemLp := fun i => (H.gradMemLp i).sub (b.gradMemLp i)
    hasWeakGradient := by
      have hadd := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp hD p H.memLp nb.memLp
        H.gradMemLp nb.gradMemLp H.hasWeakGradient nb.hasWeakGradient
      have hsub : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun y => H.toFun y-b.toFun y)
          (fun y i => H.grad y i-b.grad y i) := by
        simpa only [Pi.add_apply,sub_eq_add_neg] using hadd
      exact (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hsub) hraw (fun _ => EventuallyEq.rfl)) }
  have hdcont : ContinuousOn d.toFun (closure D) := by
    change ContinuousOn (fun y => H.toFun y-F y) (closure D)
    exact hHcont.sub hFcont
  have hdboundary : ∀ y ∈ frontier D, d y ≤ 0 := by
    intro y hy
    exact sub_nonpos.mpr (hHboundary y hy)
  obtain ⟨z,hzval,_⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.exists_w10p_positivePart_of_continuous_boundary_nonpos
      p hD hDb d hdcont hdboundary
  have hz : z.toW1pFunction.toFun =ᵐ[volume.restrict D]
      (fun y => max (H.toFun y-b.toFun y) 0) := by
    filter_upwards [hFae] with y hy
    rw [hzval]
    change max (H.toFun y-F y) 0 = max (H.toFun y-b.toFun y) 0
    rw [hy]
  have hcomp := PParabolic.Elliptic.Internal.Comparison.elliptic_comparison_of_positivePart_zeroTrace hn p hD hDb H b
    (fun T => (hHeq T).trans (heq T).symm) z hz
  have hba : H.toFun ≤ᵐ[volume.restrict D] F := by
    filter_upwards [hcomp,hFae] with y hy hb
    rw [hb]
    exact hy
  have hpoint := PParabolic.Dirichlet.Internal.Comparison.continuous_ae_order_on_open_spatial D hD H.toFun F
    (hHcont.mono subset_closure) (hFcont.mono subset_closure) hba
  have hcenter : H.toFun x = K*R^q := by
    rw [hHval']
    change K*(R^q-PParabolic.spatialLength (x-x)^q) = K*R^q
    have hlen0 : PParabolic.spatialLength (x-x) = 0 := by simp [PParabolic.spatialLength]
    rw [hlen0, Real.zero_rpow (ne_of_gt hq)]
    ring
  have hKR : 0 < K*R^q := mul_pos hK (Real.rpow_pos_of_pos hR q)
  exact lt_of_lt_of_le (hcenter ▸ hKR) (hpoint x hx)

/-- Smooth boundary data on a bounded Lipschitz domain admit a weak Poisson
solution with a continuous representative on the closure. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.exists_continuous_poisson_solution {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDc : IsConnected D)
    (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (g : PParabolic.Space n → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∃ (b : PParabolic.FunctionSpaces.W1pFunction D p.q) (v : PParabolic.Space n → ℝ),
      PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b ∧ PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl b ∧
      v =ᵐ[volume.restrict D] b.toFun ∧ ContinuousOn v (closure D) ∧
      (∀ x ∈ frontier D, v x = g x) ∧
      (∀ w : PParabolic.FunctionSpaces.W1pFunction D p.q, PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g w →
        PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl w → w.toFun =ᵐ[volume.restrict D] b.toFun) ∧
      ((∀ x ∈ frontier D, 0 ≤ g x) →
        (∀ x ∈ closure D, 0 ≤ v x) ∧ (∀ x ∈ D, 0 < v x)) := by
  have hpreg : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := by
    rcases lt_or_gt_of_ne hp2 with hbelow | habove
    · exact Or.inl ⟨hp,hbelow⟩
    · exact Or.inr habove
  have hreg := PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_homogeneous_regularity hn p hpreg
  obtain ⟨b,v,htrace,heq,hvae,hcont,hboundary,huniq⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.exists_continuous_poisson_solution_base hn p hp hp2 D hD hDc hDb hDl g hg hreg
  refine ⟨b,v,htrace,heq,hvae,hcont,hboundary,huniq,?_⟩
  intro hnonneg
  have hclosure := PParabolic.Dirichlet.Internal.Comparison.poisson_extension_nonnegative_on_closure p D hD hDb hDl g b heq
    v hvae hcont hboundary hnonneg
  have hinterior := PParabolic.Dirichlet.Internal.Comparison.poisson_extension_strictly_positive hn p D hD hDb hDl g b heq
    v hvae hcont hboundary hnonneg
  exact ⟨hclosure,hinterior⟩

end Wiener.Comparison
end
