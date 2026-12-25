/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.StrictCap
public import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.LateralBarriers
public import PParabolic.Dirichlet.Comparison.ContinuousDirichlet.Poisson
public import PParabolic.Dirichlet.Comparison.ContinuousDirichlet.PoissonConstruction
public import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.SmoothSingle
public import PParabolic.Dirichlet.LipschitzCylinder.DirichletBarriers.BottomBarriers
public import PParabolic.Elliptic.PoissonTimeData
public import PParabolic.Elliptic.EllipticBoundaryCaps
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
namespace Wiener.Comparison
open Set MeasureTheory Filter Wiener
open Wiener.Replacement Wiener.Evolution LocalEnergy.Weak
open scoped Topology ENNReal ContDiff

/-- The original affine power functional has an explicit coercive lower bound
in the zero-trace Dirichlet variable. -/
private theorem poisson_functional_zeroTrace_coercivity {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (g : PParabolic.Space n → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∃ u : PParabolic.FunctionSpaces.W1pFunction D p.q, u.toFun = g ∧
    ∃ C : ℝ, ∀ z : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb,
      let G : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb →ₗᵢ[ℝ]
          Lp (PParabolic.HilbertVec n) p.q (volume.restrict D) :=
        PParabolic.FunctionSpaces.DirichletSpace.gradientLinearIsometry
      let hu : MemLp (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) p.q
          (volume.restrict D) := MemLp.of_eval_piLp u.gradMemLp
      let a : Lp (PParabolic.HilbertVec n) p.q (volume.restrict D) :=
        hu.toLp (fun x => PParabolic.HilbertVec.ofVec (u.grad x))
      (max (‖z‖-‖a‖) 0)^p.val/(2*p.val)-C ≤
        ‖a+G z‖^p.val/p.val - (∫ x in D, z.scalarLp x) -
          ∫ x in D, u.toFun x := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  obtain ⟨u,hu,_⟩ := PParabolic.Elliptic.Internal.Comparison.exists_smooth_lifting_w1p p hD hDb g hg
  let X := PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb
  let G : X →ₗᵢ[ℝ] Lp (PParabolic.HilbertVec n) p.q (volume.restrict D) :=
    PParabolic.FunctionSpaces.DirichletSpace.gradientLinearIsometry
  have hGu : MemLp (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) p.q (volume.restrict D) :=
    MemLp.of_eval_piLp u.gradMemLp
  let a := hGu.toLp (fun x => PParabolic.HilbertVec.ofVec (u.grad x))
  let Q : X →L[ℝ] Lp ℝ p.q (volume.restrict D) :=
    ⟨PParabolic.FunctionSpaces.DirichletSpace.scalarLpLinear,PParabolic.FunctionSpaces.DirichletSpace.continuous_scalarLp⟩
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have h1 : MemLp (fun _ : PParabolic.Space n => (1:ℝ)) p.dual.q (volume.restrict D) := memLp_const 1
  let P := (ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict D) p.dual.q p.q
  let L : X →L[ℝ] ℝ := (P (h1.toLp (fun _ => (1:ℝ)))).comp Q
  have hL (z : X) : L z = ∫ x in D, z.scalarLp x := by
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [h1.coeFn_toLp] with x hx
    change h1.toLp _ x*(Q z) x = z.scalarLp x
    rw [hx,one_mul]
    rfl
  obtain ⟨K,hK⟩ := PParabolic.Elliptic.Internal.Comparison.affine_power_functional_lower_bound p D G a L
  refine ⟨u,hu, K+∫ x in D, u.toFun x, ?_⟩
  intro z
  change (max (‖z‖-‖a‖) 0)^p.val/(2*p.val)-(K+∫ x in D, u.toFun x) ≤
    ‖a+G z‖^p.val/p.val - (∫ x in D, z.scalarLp x) -
      ∫ x in D, u.toFun x
  have hnorm : ‖z‖ ≤ ‖a+G z‖+‖a‖ := by
    calc
      ‖z‖ = ‖G z‖ := (G.norm_map z).symm
      _ = ‖(a+G z)-a‖ := by congr 1; abel
      _ ≤ ‖a+G z‖+‖a‖ := norm_sub_le _ _
  have hmax : max (‖z‖-‖a‖) 0 ≤ ‖a+G z‖ := by
    apply max_le
    · linarith
    · exact norm_nonneg _
  have hpow := Real.rpow_le_rpow (le_max_right _ _) hmax p.pos.le
  have hdiv : (max (‖z‖-‖a‖) 0)^p.val/(2*p.val) ≤
      ‖a+G z‖^p.val/(2*p.val) := by
    have hden : 0 < 2*p.val := mul_pos (by norm_num) p.pos
    exact div_le_div_of_nonneg_right hpow hden.le
  have hbound := hK z
  rw [hL z] at hbound
  linarith

/-- Ordered forcing comparison from the positive-part test, without equal flux pairings. -/
private theorem elliptic_comparison_of_ordered_positivePart_zeroTrace {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b1 b2 : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (horder : ∀ T : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (∀ᵐ x ∂volume.restrict D, 0 ≤ T.toFun x) →
      (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b1.grad x)))
        (PParabolic.HilbertVec.ofVec (T.grad x))) ≤
      ∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b2.grad x)))
        (PParabolic.HilbertVec.ofVec (T.grad x)))
    (v : PParabolic.FunctionSpaces.W10pFunction D p.q)
    (hv : v.toFun =ᵐ[volume.restrict D]
      (fun x => max (b1.toFun x-b2.toFun x) 0)) :
    ∀ᵐ x ∂volume.restrict D, b1.toFun x ≤ b2.toFun x := by
  let d : PParabolic.FunctionSpaces.W1pFunction D p.q := {
    toFun := fun x => b1.toFun x-b2.toFun x
    grad := fun x i => b1.grad x i-b2.grad x i
    memLp := b1.memLp.sub b2.memLp
    gradMemLp := fun i => (b1.gradMemLp i).sub (b2.gradMemLp i)
    hasWeakGradient := by
      let nb : PParabolic.FunctionSpaces.W1pFunction D p.q := {
        toFun := fun x => -b2.toFun x
        grad := fun x i => -b2.grad x i
        memLp := b2.memLp.neg
        gradMemLp := fun i => (b2.gradMemLp i).neg
        hasWeakGradient := by
          simpa only [Pi.smul_apply, smul_eq_mul, neg_one_mul] using
            PParabolic.FunctionSpaces.Internal.weakGradient_smul (-1) b2.hasWeakGradient }
      have h := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp ho p b1.memLp nb.memLp
        b1.gradMemLp nb.gradMemLp b1.hasWeakGradient nb.hasWeakGradient
      simpa only [Pi.add_apply, sub_eq_add_neg] using h }
  let dp := PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartW1p p ho d
  have hvweak : PParabolic.FunctionSpaces.HasWeakGradientOn D dp.toFun v.grad :=
    (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := v.hasWeakGradient) hv (fun _ => EventuallyEq.rfl))
  have hvg := PParabolic.FunctionSpaces.Internal.weakGradient_eq_ae_of_memLp p ho v.gradMemLp dp.gradMemLp hvweak dp.hasWeakGradient
  have hGv : (fun x => PParabolic.HilbertVec.ofVec (v.grad x)) =ᵐ[volume.restrict D]
      (fun x => if b2.toFun x < b1.toFun x then
        PParabolic.HilbertVec.ofVec (b1.grad x)-PParabolic.HilbertVec.ofVec (b2.grad x) else 0) := by
    filter_upwards [eventually_all.mpr hvg] with x hx
    apply PiLp.ext
    intro i
    change v.grad x i = _
    rw [hx i]
    change (if 0 < b1.toFun x-b2.toFun x then b1.grad x i-b2.grad x i else 0) = _
    simp only [sub_pos]
    split_ifs <;> rfl
  have hG1 : MemLp (fun x => PParabolic.HilbertVec.ofVec (b1.grad x)) p.q (volume.restrict D) :=
    MemLp.of_eval_piLp b1.gradMemLp
  have hG2 : MemLp (fun x => PParabolic.HilbertVec.ofVec (b2.grad x)) p.q (volume.restrict D) :=
    MemLp.of_eval_piLp b2.gradMemLp
  have hGtest : MemLp (fun x => PParabolic.HilbertVec.ofVec (v.grad x)) p.q (volume.restrict D) :=
    MemLp.of_eval_piLp v.gradMemLp
  let f := fun x => inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b1.grad x))-
    PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b2.grad x))) (PParabolic.HilbertVec.ofVec (v.grad x))
  have hfi : Integrable f (volume.restrict D) := by
    simpa only [f, inner_sub_left, Pi.sub_apply] using!
      (PParabolic.Equation.Internal.integrable_pFlux_inner p hG1 hGtest).sub (PParabolic.Equation.Internal.integrable_pFlux_inner p hG2 hGtest)
  have hpos : ∀ᵐ x ∂volume.restrict D, 0 ≤ f x := by
    filter_upwards [hGv] with x hx
    dsimp only [f]
    rw [hx]
    split_ifs
    · exact PParabolic.Equation.Internal.pFlux_monotone p _ _
    · simp only [inner_zero_right, le_refl]
  have hvpos : ∀ᵐ x ∂volume.restrict D, 0 ≤ v.toFun x := by
    filter_upwards [hv] with x hx
    rw [hx]
    exact le_max_right _ _
  have horderV := horder v hvpos
  have hnonneg := integral_nonneg_of_ae hpos
  have hzero : (∫ x in D, f x) = 0 := by
    have hsub : (∫ x in D, f x) =
        (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b1.grad x)))
          (PParabolic.HilbertVec.ofVec (v.grad x))) -
        (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b2.grad x)))
          (PParabolic.HilbertVec.ofVec (v.grad x))) := by
      dsimp only [f]
      rw [integral_congr_ae]
      · rw [integral_sub (PParabolic.Equation.Internal.integrable_pFlux_inner p hG1 hGtest)
          (PParabolic.Equation.Internal.integrable_pFlux_inner p hG2 hGtest)]
      · filter_upwards [] with x
        rw [inner_sub_left]
    linarith only [hnonneg,horderV,hsub]
  have hfzero := (integral_eq_zero_iff_of_nonneg_ae hpos hfi).mp hzero
  have hgradzero : (fun x => PParabolic.HilbertVec.ofVec (v.grad x)) =ᵐ[volume.restrict D] 0 := by
    filter_upwards [hfzero,hGv] with x hfx hx
    by_cases hlt : b2.toFun x < b1.toFun x
    · dsimp only [f] at hfx
      rw [hx,if_pos hlt] at hfx
      have hg := PParabolic.Elliptic.Internal.Comparison.eq_of_pFlux_pairing_zero p _ _ hfx
      rw [hx,if_pos hlt,hg,sub_self]
      rfl
    · rw [hx,if_neg hlt]
      rfl
  let i : Fin n := ⟨0, by omega⟩
  have hvzero := PParabolic.Elliptic.Internal.Comparison.w10p_value_zero_of_gradient_coord_zero p hb v i
    (hgradzero.mono fun x hx => congrArg (fun z : PParabolic.HilbertVec n => z i) hx)
  filter_upwards [hv,hvzero] with x hx hz
  have hle := le_max_left (b1.toFun x-b2.toFun x) 0
  rw [← hx,hz] at hle
  exact sub_nonpos.mp hle

/-- The complete minimizer, Euler, uniqueness, and ordered-forcing comparison composition. -/
private theorem exists_poisson_minimizer_and_ordered_comparison {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (g : PParabolic.Space n → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    (∃ b : PParabolic.FunctionSpaces.W1pFunction D p.q, PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b ∧
      PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl b ∧
      (∀ v : PParabolic.FunctionSpaces.W1pFunction D p.q, PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g v →
        PParabolic.Elliptic.Internal.Comparison.poissonFunctional p D hD hDb hDl b ≤ PParabolic.Elliptic.Internal.Comparison.poissonFunctional p D hD hDb hDl v) ∧
      (∀ v : PParabolic.FunctionSpaces.W1pFunction D p.q, PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g v →
        PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl v → v.toFun =ᵐ[volume.restrict D] b.toFun)) ∧
    (∃ u : PParabolic.FunctionSpaces.W1pFunction D p.q, u.toFun = g ∧
      ∃ C : ℝ, ∀ z : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb,
        let G : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb →ₗᵢ[ℝ]
            Lp (PParabolic.HilbertVec n) p.q (volume.restrict D) :=
          PParabolic.FunctionSpaces.DirichletSpace.gradientLinearIsometry
        let hu : MemLp (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) p.q
            (volume.restrict D) := MemLp.of_eval_piLp u.gradMemLp
        let a : Lp (PParabolic.HilbertVec n) p.q (volume.restrict D) :=
          hu.toLp (fun x => PParabolic.HilbertVec.ofVec (u.grad x))
        (max (‖z‖-‖a‖) 0)^p.val/(2*p.val)-C ≤
          ‖a+G z‖^p.val/p.val - (∫ x in D, z.scalarLp x) -
            ∫ x in D, u.toFun x) ∧
    (∀ b1 b2 : PParabolic.FunctionSpaces.W1pFunction D p.q,
      (∀ T : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (∀ᵐ x ∂volume.restrict D, 0 ≤ T.toFun x) →
        (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b1.grad x)))
          (PParabolic.HilbertVec.ofVec (T.grad x))) ≤
        ∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b2.grad x)))
          (PParabolic.HilbertVec.ofVec (T.grad x))) →
      (∃ v : PParabolic.FunctionSpaces.W10pFunction D p.q,
        v.toFun =ᵐ[volume.restrict D]
          (fun x => max (b1.toFun x-b2.toFun x) 0)) →
      ∀ᵐ x ∂volume.restrict D, b1.toFun x ≤ b2.toFun x) := by
  refine ⟨(PParabolic.Elliptic.Internal.Comparison.exists_poisson_minimizer_and_comparison hn p D hD hDb hDl g hg).1,
    ?_, ?_⟩
  · exact poisson_functional_zeroTrace_coercivity hn p D hD hDb g hg
  · intro b1 b2 horder hv
    rcases hv with ⟨v,hv⟩
    exact elliptic_comparison_of_ordered_positivePart_zeroTrace hn p hD hDb b1 b2
      horder v hv

private theorem poisson_contDiff_one_w1p_for_composition {n : ℕ} (p : PParabolic.Exponent)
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

private theorem poisson_bottom_slice_gradient_for_composition {n : ℕ} (p : PParabolic.Exponent)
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

private theorem poisson_w10p_coordinate_moment_centered_for_composition {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (T : PParabolic.FunctionSpaces.W10pFunction D p.q) (x0 : PParabolic.Space n) (i : Fin n) :
    (∫ y in D, (y i-x0 i) * T.grad y i) = -(∫ y in D, T.toW1pFunction.toFun y) := by
  obtain ⟨χ,hχ,hcχ,_,_,hone⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff
    hDb.isCompact_closure isOpen_univ (subset_univ (closure D))
  have hχval (y : PParabolic.Space n) (hy : y ∈ D) : χ y = 1 :=
    subset_of_mem_nhdsSet hone (subset_closure hy)
  have hχder (y : PParabolic.Space n) (hy : y ∈ D) : fderiv ℝ χ y = 0 := by
    have he : χ =ᶠ[𝓝 y] (fun _ => (1 : ℝ)) :=
      eventually_nhdsSet_iff_forall.1 hone y (subset_closure hy)
    exact he.fderiv_eq.trans (fderiv_const_apply _)
  let c : PParabolic.Space n → ℝ := fun y => y i-x0 i
  let ψ : PParabolic.Space n → ℝ := fun y => χ y*c y
  have hc : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) c := by
    dsimp [c]
    exact (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).sub contDiff_const
  have hψ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) ψ := by
    dsimp [ψ]
    exact hχ.mul hc
  have hcψ : HasCompactSupport ψ := by dsimp [ψ]; exact hcχ.mul_right
  have hψval (y : PParabolic.Space n) (hy : y ∈ D) : ψ y = y i-x0 i := by
    simp [ψ,c,hχval y hy]
  have hproj (y : PParabolic.Space n) :
      fderiv ℝ (fun z : PParabolic.Space n => z i) y (PParabolic.FunctionSpaces.Internal.basisVec i) = 1 := by
    change fderiv ℝ
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)
        y (PParabolic.FunctionSpaces.Internal.basisVec i) = 1
    rw [ContinuousLinearMap.fderiv]
    simp [PParabolic.FunctionSpaces.Internal.basisVec]
  have hcoordder (y : PParabolic.Space n) :
      fderiv ℝ (fun z : PParabolic.Space n => z i-x0 i) y (PParabolic.FunctionSpaces.Internal.basisVec i) = 1 := by
    change fderiv ℝ ((fun z : PParabolic.Space n => z i)-(fun _ : PParabolic.Space n => x0 i))
      y (PParabolic.FunctionSpaces.Internal.basisVec i) = 1
    rw [fderiv_sub (by fun_prop : DifferentiableAt ℝ (fun z : PParabolic.Space n => z i) y)
      (differentiableAt_const (x0 i))]
    simp [hproj]
  have hψder (y : PParabolic.Space n) (hy : y ∈ D) : fderiv ℝ ψ y (PParabolic.FunctionSpaces.Internal.basisVec i) = 1 := by
    change fderiv ℝ (χ*c) y (PParabolic.FunctionSpaces.Internal.basisVec i) = 1
    have hχD : DifferentiableAt ℝ χ y := (hχ.differentiable (by norm_num)).differentiableAt
    have hcD : DifferentiableAt ℝ c y := (hc.differentiable (by norm_num)).differentiableAt
    rw [fderiv_mul hχD hcD]
    rw [hχder y hy,hχval y hy]
    simpa only [one_smul,smul_zero,add_zero] using hcoordder y
  have hweak := PParabolic.Elliptic.Internal.Comparison.w10p_zero_extension_weakGradient p hD T
  have hpart := hweak i ψ hψ hcψ (subset_univ _)
  simp only [Measure.restrict_univ] at hpart
  have hleft : (fun y => D.indicator T.toW1pFunction.toFun y *
      fderiv ℝ ψ y (PParabolic.FunctionSpaces.Internal.basisVec i)) =
      D.indicator (fun y => T.toW1pFunction.toFun y * fderiv ℝ ψ y (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
    funext y
    by_cases hy : y ∈ D <;> simp [hy]
  have hright : (fun y => D.indicator (fun z => T.grad z i) y * ψ y) =
      D.indicator (fun y => T.grad y i*ψ y) := by
    funext y
    by_cases hy : y ∈ D <;> simp [hy]
  rw [hleft,hright,integral_indicator hD.measurableSet,
    integral_indicator hD.measurableSet] at hpart
  have hT : (∫ y in D, T.toW1pFunction.toFun y) =
      -(∫ y in D, T.grad y i*ψ y) := by
    calc
      (∫ y in D, T.toW1pFunction.toFun y) =
          ∫ y in D, T.toW1pFunction.toFun y*fderiv ℝ ψ y (PParabolic.FunctionSpaces.Internal.basisVec i) := by
            apply integral_congr_ae
            filter_upwards [ae_restrict_mem hD.measurableSet] with y hy
            rw [hψder y hy]
            ring
      _ = -(∫ y in D, T.grad y i*ψ y) := hpart
  calc
    (∫ y in D, (y i-x0 i)*T.grad y i) =
        ∫ y in D, T.grad y i*ψ y := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem hD.measurableSet] with y hy
          rw [hψval y hy]
          ring
    _ = -(∫ y in D, T.toW1pFunction.toFun y) := by linarith [hT]

private theorem poisson_radial_field_weak_at_center_for_composition {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (x0 : PParabolic.Space n) (T : PParabolic.FunctionSpaces.W10pFunction D p.q) :
    (∫ y in D, inner ℝ (-((1/(n:ℝ)) • PParabolic.HilbertVec.ofVec (y-x0)))
      (PParabolic.HilbertVec.ofVec (T.grad y))) = ∫ y in D, T.toW1pFunction.toFun y := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hcoordLp (i : Fin n) :
      MemLp (fun y : PParabolic.Space n => y i-x0 i) p.dual.q (volume.restrict D) :=
    PParabolic.Elliptic.Internal.Comparison.continuous_memLp_bounded_domain p.dual hD hDb (fun y => y i-x0 i) (by fun_prop)
  have hcoordInt (i : Fin n) :
      Integrable (fun y : PParabolic.Space n => (y i-x0 i)*T.grad y i) (volume.restrict D) :=
    (hcoordLp i).integrable_mul (T.gradMemLp i)
  have hsum : (∫ y in D, ∑ i : Fin n, (y i-x0 i)*T.grad y i) =
      ∑ i : Fin n, (∫ y in D, (y i-x0 i)*T.grad y i) := by
    rw [integral_finsetSum]
    intro i hi
    exact hcoordInt i
  have hpair (y : PParabolic.Space n) :
      inner ℝ (-((1/(n:ℝ)) • PParabolic.HilbertVec.ofVec (y-x0)))
        (PParabolic.HilbertVec.ofVec (T.grad y)) =
      -(1/(n:ℝ))*∑ i, (y i-x0 i)*T.grad y i := by
    rw [inner_neg_left,real_inner_smul_left,← PParabolic.Analysis.Internal.spatialPairing_eq_inner]
    simp only [PParabolic.Analysis.Internal.spatialPairing,Pi.sub_apply]
    ring
  calc
    (∫ y in D, inner ℝ (-((1/(n:ℝ)) • PParabolic.HilbertVec.ofVec (y-x0)))
        (PParabolic.HilbertVec.ofVec (T.grad y))) =
        ∫ y in D, (-(1/(n:ℝ)))*∑ i, (y i-x0 i)*T.grad y i := by
          apply integral_congr_ae
          exact Eventually.of_forall hpair
    _ = (-(1/(n:ℝ)))*∑ i : Fin n,
        (∫ y in D, (y i-x0 i)*T.grad y i) := by rw [integral_const_mul,hsum]
    _ = (-(1/(n:ℝ)))*∑ i : Fin n,
        (-(∫ y in D, T.toW1pFunction.toFun y)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro i hi
          exact poisson_w10p_coordinate_moment_centered_for_composition p hD hDb T x0 i
    _ = ∫ y in D, T.toW1pFunction.toFun y := by
          rw [Finset.sum_const,Finset.card_fin,nsmul_eq_mul]
          field_simp [hn0.ne']

private theorem exists_radial_poisson_majorant_at_center_for_composition {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (x0 : PParabolic.Space n) (M R : ℝ) (_hR : 0 < R) :
    ∃ H : PParabolic.FunctionSpaces.W1pFunction D p.q,
      H.toFun = (fun y => M +
        ((1/(n:ℝ))^(1/(p.val-1))/(p.val/(p.val-1))) *
          (R^(p.val/(p.val-1))-PParabolic.spatialLength (y-x0)^(p.val/(p.val-1)))) ∧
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
    dsimp [K,q]
    exact div_mul_cancel₀ _ (ne_of_gt (div_pos p.pos (sub_pos.mpr p.one_lt)))
  have hexp : (1/(p.val-1))*(p.val-1) = 1 := by
    field_simp [ne_of_gt (sub_pos.mpr p.one_lt)]
  have hpow : ((1/(n:ℝ))^(1/(p.val-1)))^(p.val-1) = 1/(n:ℝ) := by
    calc
      ((1/(n:ℝ))^(1/(p.val-1)))^(p.val-1) =
          (1/(n:ℝ))^((1/(p.val-1))*(p.val-1)) := by rw [Real.rpow_mul hbase.le]
      _ = 1/(n:ℝ) := by rw [hexp,Real.rpow_one]
  have hfluxcoef : (K*q)^(p.val-1) = 1/(n:ℝ) := by rw [hmul,hpow]
  let J : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 0 K 0
  let B : PParabolic.Space n → ℝ := fun y => J (y,0)
  let f : PParabolic.Space n → ℝ := fun y => M+K*R^q-B y
  have hJ : ContDiff ℝ 1 J := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_contDiff p x0 0 K 0
  have hemb : ContDiff ℝ 1 (fun y : PParabolic.Space n => (y,(0:ℝ))) :=
    contDiff_id.prodMk contDiff_const
  have hB : ContDiff ℝ 1 B := by dsimp [B,J]; exact hJ.comp hemb
  have hf : ContDiff ℝ 1 f := by dsimp [f]; exact contDiff_const.sub hB
  obtain ⟨H,hHval,hHgrad⟩ := poisson_contDiff_one_w1p_for_composition p hD hDb f hf
  have hFd (y : PParabolic.Space n) : fderiv ℝ f y = -fderiv ℝ B y := by
    have hBAt : DifferentiableAt ℝ B y := (hB.differentiable (by norm_num)).differentiableAt
    have hder := (hasFDerivAt_const (M+K*R^q) y).sub hBAt.hasFDerivAt
    change fderiv ℝ ((fun _ : PParabolic.Space n => M+K*R^q)-B) y = -fderiv ℝ B y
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
    have hs := poisson_bottom_slice_gradient_for_composition p x0 K y
    simpa using congrArg Neg.neg hs
  have hHflux (y : PParabolic.Space n) :
      PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (H.grad y)) =
        -((1/(n:ℝ)) • PParabolic.HilbertVec.ofVec (y-x0)) := by
    rw [hgrad y]
    have hodd (z : PParabolic.HilbertVec n) : PParabolic.Equation.pFlux p (-z) = -PParabolic.Equation.pFlux p z := by
      simp only [PParabolic.Equation.pFlux,norm_neg,smul_neg]
    rw [hodd,PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_flux p x0 0 K 0 hK.le (y,0),hfluxcoef]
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
      _ = ∫ y in D, T.toW1pFunction.toFun y :=
        poisson_radial_field_weak_at_center_for_composition hn p hD hDb x0 T
  refine ⟨H,?_,hHeq⟩
  funext y
  rw [hHval]
  dsimp [f,B,J,PParabolic.Equation.Internal.Comparison.bottomPowerBarrier,q,K]
  ring

/-- The arbitrary-bound torsion comparison from the original affine data. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.exists_poisson_bound_with_given_ball {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDc : IsConnected D)
    (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (g : PParabolic.Space n → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (m M : ℝ) (y : PParabolic.Space n) (R : ℝ) (hR : 0 < R)
    (hball : closure D ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall y R)
    (hboundary : ∀ x ∈ frontier D, m ≤ g x ∧ g x ≤ M) :
    ∃ b : PParabolic.FunctionSpaces.W1pFunction D p.q, ∃ v : PParabolic.Space n → ℝ,
      PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b ∧ PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl b ∧
      v =ᵐ[volume.restrict D] b.toFun ∧ ContinuousOn v (closure D) ∧
      (∀ x ∈ frontier D, v x = g x) ∧
      (∀ w : PParabolic.FunctionSpaces.W1pFunction D p.q, PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g w →
        PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl w → w.toFun =ᵐ[volume.restrict D] b.toFun) ∧
      (∀ᵐ x ∂volume.restrict D,
        m ≤ b.toFun x ∧ b.toFun x ≤ M +
          ((1/(n:ℝ))^(1/(p.val-1))/(p.val/(p.val-1))) *
            (R^(p.val/(p.val-1))-PParabolic.spatialLength (x-y)^(p.val/(p.val-1)))) ∧
      MemLp b.toFun 2 (volume.restrict D) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂volume.restrict D, |b.toFun x| ≤ C) ∧
      PParabolic.IsWeakSolution p (D ×ˢ (univ : Set ℝ))
        (fun z => b.toFun z.1-z.2) ∧
      (∀ a d : ℝ, a < d → PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a d
        (fun z => b.toFun z.1-z.2)
        (fun z => PParabolic.HilbertVec.ofVec (b.grad z.1))) ∧
      (∀ x ∈ closure D, 0 ≤
        ((1/(n:ℝ))^(1/(p.val-1))/(p.val/(p.val-1))) *
          (R^(p.val/(p.val-1))-PParabolic.spatialLength (x-y)^(p.val/(p.val-1)))) ∧
      (∃ H₀ : PParabolic.FunctionSpaces.W1pFunction D p.q,
        H₀.toFun = (fun x => M +
          ((1/(n:ℝ))^(1/(p.val-1))/(p.val/(p.val-1))) *
            (R^(p.val/(p.val-1))-PParabolic.spatialLength (x-y)^(p.val/(p.val-1)))) ∧
        PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl H₀) := by
  obtain ⟨b,v,htrace,heq,hvae,hcont,hbdry,huniq,_hpositive⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.exists_continuous_poisson_solution hn p hp hp2 D hD hDc hDb hDl g hg
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let c : PParabolic.FunctionSpaces.W1pFunction D p.q := {
    toFun := fun _ => m
    grad := fun _ _ => 0
    memLp := memLp_const m
    gradMemLp := fun _ => MemLp.zero
    hasWeakGradient := PParabolic.Equation.Internal.LocalEnergy.Weak.weakGradient_const D m }
  have horderLower : ∀ T : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (∀ᵐ x ∂volume.restrict D, 0 ≤ T.toFun x) →
      (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (c.grad x)))
        (PParabolic.HilbertVec.ofVec (T.grad x))) ≤
      ∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x)))
        (PParabolic.HilbertVec.ofVec (T.grad x)) := by
    intro T hT
    have hcgrad (x : PParabolic.Space n) : PParabolic.HilbertVec.ofVec (c.grad x) = 0 := by
      apply PiLp.ext
      intro i
      simp [c]
    have hleft : (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (c.grad x)))
        (PParabolic.HilbertVec.ofVec (T.grad x))) = 0 := by
      calc
        (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (c.grad x)))
            (PParabolic.HilbertVec.ofVec (T.grad x))) = ∫ x in D, (0:ℝ) := by
              apply setIntegral_congr_ae
              · exact hD.measurableSet
              · filter_upwards [] with x _
                rw [hcgrad]
                simp [PParabolic.Equation.pFlux]
        _ = 0 := by simp
    have hright : (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x)))
        (PParabolic.HilbertVec.ofVec (T.grad x))) = ∫ x in D, T.toFun x := heq T
    have hTnonneg := integral_nonneg_of_ae hT
    rw [hleft,hright]
    exact hTnonneg
  let nb : PParabolic.FunctionSpaces.W1pFunction D p.q := {
    toFun := fun x => -b.toFun x
    grad := fun x i => -b.grad x i
    memLp := b.memLp.neg
    gradMemLp := fun i => (b.gradMemLp i).neg
    hasWeakGradient := by
      simpa only [Pi.smul_apply,smul_eq_mul,neg_one_mul] using
        PParabolic.FunctionSpaces.Internal.weakGradient_smul (-1) b.hasWeakGradient }
  have hLowerAE : (fun x => c.toFun x-b.toFun x) =ᵐ[volume.restrict D]
      (fun x => m-v x) := by
    filter_upwards [hvae] with x hx
    simp [c,hx]
  let dLower : PParabolic.FunctionSpaces.W1pFunction D p.q := {
    toFun := fun x => m-v x
    grad := fun x i => c.grad x i-b.grad x i
    memLp := MemLp.ae_eq hLowerAE (c.memLp.sub b.memLp)
    gradMemLp := fun i => (c.gradMemLp i).sub (b.gradMemLp i)
    hasWeakGradient := by
      have h := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp hD p c.memLp nb.memLp
        c.gradMemLp nb.gradMemLp c.hasWeakGradient nb.hasWeakGradient
      have hraw : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => c.toFun x-b.toFun x)
          (fun x i => c.grad x i-b.grad x i) := by
        simpa only [Pi.add_apply,sub_eq_add_neg] using h
      exact (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hraw) hLowerAE (fun _ => EventuallyEq.rfl)) }
  have hdLowerCont : ContinuousOn dLower.toFun (closure D) := by
    change ContinuousOn (fun x => m-v x) (closure D)
    exact continuousOn_const.sub hcont
  have hdLowerBoundary : ∀ x ∈ frontier D, dLower x ≤ 0 := by
    intro x hx
    change m-v x ≤ 0
    rw [hbdry x hx]
    exact sub_nonpos.mpr (hboundary x hx).1
  obtain ⟨zLower,hzLower,_⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.exists_w10p_positivePart_of_continuous_boundary_nonpos p hD hDb
      dLower hdLowerCont hdLowerBoundary
  have hzLower' : zLower.toFun =ᵐ[volume.restrict D]
      (fun x => max (m-b.toFun x) 0) := by
    filter_upwards [hvae] with x hb
    rw [hzLower]
    change max (dLower.toFun x) 0 = max (m-b.toFun x) 0
    change max (m-v x) 0 = max (m-b.toFun x) 0
    rw [hb]
  have hlow := Wiener.Comparison.elliptic_comparison_of_ordered_positivePart_zeroTrace hn p hD hDb
    c b horderLower zLower hzLower'
  obtain ⟨H,hHval,hHeq⟩ := Wiener.Comparison.exists_radial_poisson_majorant_at_center_for_composition
    hn p D hD hDb hDl y M R hR
  let q : ℝ := p.val/(p.val-1)
  let K : ℝ := (1/(n:ℝ))^(1/(p.val-1))/q
  have hq : 0 < q := by dsimp [q]; exact div_pos p.pos (sub_pos.mpr p.one_lt)
  have hK : 0 < K := by
    dsimp [K,q]
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    exact div_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hn0) _) (div_pos p.pos (sub_pos.mpr p.one_lt))
  have hrad (x : PParabolic.Space n) (hx : x ∈ closure D) :
      0 ≤ K*(R^q-PParabolic.spatialLength (x-y)^q) := by
    have hlen0 : 0 ≤ PParabolic.spatialLength (x-y) := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      exact norm_nonneg _
    have hlenR : PParabolic.spatialLength (x-y) < R := by
      have hh := hball hx
      change PParabolic.spatialLength (x-y) < R at hh
      simpa only [sub_sub_cancel] using hh
    have hpow := Real.rpow_le_rpow hlen0 hlenR.le hq.le
    exact mul_nonneg hK.le (sub_nonneg.mpr hpow)
  let J : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p y 0 K 0
  let B : PParabolic.Space n → ℝ := fun x => J (x,0)
  have hJ : ContDiff ℝ 1 J := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_contDiff p y 0 K 0
  have hemb : ContDiff ℝ 1 (fun x : PParabolic.Space n => (x,(0:ℝ))) :=
    contDiff_id.prodMk contDiff_const
  have hB : ContDiff ℝ 1 B := by dsimp [B,J]; exact hJ.comp hemb
  have hprofile : (fun x => K*(R^q-PParabolic.spatialLength (x-y)^q)) =
      fun x => K*R^q-B x := by
    funext x
    simp [B,J,PParabolic.Equation.Internal.Comparison.bottomPowerBarrier]
    ring
  have hHval' : H.toFun = (fun x => M+K*(R^q-PParabolic.spatialLength (x-y)^q)) := by
    simpa [q,K] using hHval
  have hprofile' : (fun x => M+K*(R^q-PParabolic.spatialLength (x-y)^q)) =
      fun x => M+(K*R^q-B x) := by
    funext x
    exact congrArg (fun z : ℝ => M+z) (congrFun hprofile x)
  have hHcont : ContinuousOn H.toFun (closure D) := by
    rw [hHval',hprofile']
    exact (continuous_const.add (continuous_const.sub hB.continuous)).continuousOn
  let nH : PParabolic.FunctionSpaces.W1pFunction D p.q := {
    toFun := fun x => -H.toFun x
    grad := fun x i => -H.grad x i
    memLp := H.memLp.neg
    gradMemLp := fun i => (H.gradMemLp i).neg
    hasWeakGradient := by
      simpa only [Pi.smul_apply,smul_eq_mul,neg_one_mul] using
        PParabolic.FunctionSpaces.Internal.weakGradient_smul (-1) H.hasWeakGradient }
  have hUpperAE : (fun x => b.toFun x-H.toFun x) =ᵐ[volume.restrict D]
      (fun x => v x-H.toFun x) := by
    filter_upwards [hvae] with x hx
    rw [hx]
  let dUpper : PParabolic.FunctionSpaces.W1pFunction D p.q := {
    toFun := fun x => v x-H.toFun x
    grad := fun x i => b.grad x i-H.grad x i
    memLp := MemLp.ae_eq hUpperAE (b.memLp.sub H.memLp)
    gradMemLp := fun i => (b.gradMemLp i).sub (H.gradMemLp i)
    hasWeakGradient := by
      have h := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp hD p b.memLp nH.memLp
        b.gradMemLp nH.gradMemLp b.hasWeakGradient nH.hasWeakGradient
      have hraw : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => b.toFun x-H.toFun x)
          (fun x i => b.grad x i-H.grad x i) := by
        simpa only [Pi.add_apply,sub_eq_add_neg] using h
      exact (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hraw) hUpperAE (fun _ => EventuallyEq.rfl)) }
  have hdUpperCont : ContinuousOn dUpper.toFun (closure D) := by
    change ContinuousOn (fun x => v x-H.toFun x) (closure D)
    exact hcont.sub hHcont
  have hdUpperBoundary : ∀ x ∈ frontier D, dUpper x ≤ 0 := by
    intro x hx
    have hxcl : x ∈ closure D := frontier_subset_closure hx
    have hHx : M ≤ H.toFun x := by
      rw [hHval']
      linarith [hrad x hxcl]
    change v x-H.toFun x ≤ 0
    rw [hbdry x hx]
    exact sub_nonpos.mpr (le_trans (hboundary x hx).2 hHx)
  obtain ⟨zUpper,hzUpper,_⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.exists_w10p_positivePart_of_continuous_boundary_nonpos p hD hDb
      dUpper hdUpperCont hdUpperBoundary
  have hzUpper' : zUpper.toFun =ᵐ[volume.restrict D]
      (fun x => max (b.toFun x-H.toFun x) 0) := by
    filter_upwards [hvae] with x hb
    rw [hzUpper]
    change max (dUpper.toFun x) 0 = max (b.toFun x-H.toFun x) 0
    change max (v x-H.toFun x) 0 = max (b.toFun x-H.toFun x) 0
    rw [hb]
  have horderUpper : ∀ T : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (∀ᵐ x ∂volume.restrict D, 0 ≤ T.toFun x) →
      (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x)))
        (PParabolic.HilbertVec.ofVec (T.grad x))) ≤
      ∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (H.grad x)))
        (PParabolic.HilbertVec.ofVec (T.grad x)) := by
    intro T _hT
    rw [heq T,hHeq T]
  have hupp := Wiener.Comparison.elliptic_comparison_of_ordered_positivePart_zeroTrace hn p hD hDb
    b H horderUpper zUpper hzUpper'
  obtain ⟨_m',_M',_R',_hR',_hball',_hgb',_hbound,hmemLp⟩ :=
    PParabolic.Elliptic.Internal.Comparison.poisson_bounded_from_original_data hn p D hD hDb hDl g hg b htrace heq
  refine ⟨b,v,htrace,heq,hvae,hcont,hbdry,huniq,?_,hmemLp,?_,?_,?_,?_,?_⟩
  · filter_upwards [hlow,hupp] with x hxlo hxhi
    refine ⟨hxlo,?_
      ⟩
    have hformula : H.toFun x = M +
        ((1/(n:ℝ))^(1/(p.val-1))/(p.val/(p.val-1))) *
          (R^(p.val/(p.val-1))-PParabolic.spatialLength (x-y)^(p.val/(p.val-1))) := by
      exact congrFun hHval x
    simpa only [hformula] using hxhi
  · let C : ℝ := max |m| |M+K*R^q|
    refine ⟨C,?_,?_⟩
    · dsimp [C]
      exact le_trans (abs_nonneg m) (le_max_left _ _)
    · filter_upwards [hlow,hupp] with x hxlo hxhi
      have hlen0 : 0 ≤ PParabolic.spatialLength (x-y) := by
        rw [PParabolic.Analysis.spatialLength_eq_norm]
        exact norm_nonneg _
      have hpow0 : 0 ≤ PParabolic.spatialLength (x-y)^q := Real.rpow_nonneg hlen0 q
      have hprofileUpper : K*(R^q-PParabolic.spatialLength (x-y)^q) ≤ K*R^q :=
        mul_le_mul_of_nonneg_left (by linarith) hK.le
      have hupper : b.toFun x ≤ M+K*R^q := by
        calc
          b.toFun x ≤ H.toFun x := hxhi
          _ = M+K*(R^q-PParabolic.spatialLength (x-y)^q) := by rw [hHval']
          _ ≤ M+K*R^q := add_le_add_right hprofileUpper M
      have hlower : -C ≤ b.toFun x := by
        dsimp [C]
        calc
          -max |m| |M+K*R^q| ≤ -|m| := neg_le_neg (le_max_left _ _)
          _ ≤ m := neg_abs_le m
          _ ≤ b.toFun x := hxlo
      have hupperC : b.toFun x ≤ C := by
        dsimp [C]
        exact le_trans hupper (le_trans (le_abs_self (M+K*R^q)) (le_max_right _ _))
      exact abs_le.mpr ⟨hlower,hupperC⟩
  · exact (PParabolic.Elliptic.Internal.Comparison.poisson_subtract_time_is_weak_solution p D hD hDb hDl b heq).1
  · exact (PParabolic.Elliptic.Internal.Comparison.poisson_subtract_time_is_weak_solution p D hD hDb hDl b heq).2
  · intro x hx
    simpa only [K,q] using hrad x hx
  · refine ⟨H,?_,hHeq⟩
    simpa [K,q] using hHval'

/-- One fixed neighborhood selects a radius first; the resulting cap then
retains all universal signs and is scaled to dominate that neighborhood. -/
private theorem exists_strict_lateral_cap_with_fixed_neighborhood {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDc : IsConnected D)
    (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (x0 : PParabolic.Space n) (hx0 : x0 ∈ frontier D)
    (a d t0 : ℝ) (had : a < d) (ht0 : t0 ∈ Ioo a d)
    (N : Set (PParabolic.Space n × ℝ)) (hN : N ∈ 𝓝 (x0,t0)) (M : ℝ) :
    ∃ (r : ℝ) (g : PParabolic.Space n → ℝ) (b : PParabolic.FunctionSpaces.W1pFunction D p.q)
      (v : PParabolic.Space n → ℝ) (A L : ℝ),
      0 < r ∧ ContDiff ℝ (⊤ : ℕ∞) g ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
      (∃ s : ℝ, 0 < s ∧ ∀ x, PParabolic.spatialLength (x-x0) < s → g x = 0) ∧
      (∀ x, r ≤ PParabolic.spatialLength (x-x0) → g x = 1) ∧
      PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b ∧ PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl b ∧
      v =ᵐ[volume.restrict D] b.toFun ∧ ContinuousOn v (closure D) ∧
      (∀ x ∈ frontier D, v x = g x) ∧ v x0 = 0 ∧
      (∀ x ∈ closure D, 0 ≤ v x) ∧ (∀ x ∈ D, 0 < v x) ∧
      (∀ x ∈ frontier D, r ≤ PParabolic.spatialLength (x-x0) → 1 ≤ v x) ∧
      (∀ (a' d' c ε A' L' t0' : ℝ), a' < d' → 0 ≤ A' → 0 ≤ L' →
        L' ≤ A'^(p.val-1) →
        let upper := fun z : PParabolic.Space n × ℝ => c+ε+A'*v z.1+L'*|z.2-t0'|
        let lower := fun z : PParabolic.Space n × ℝ => c-ε-A'*v z.1-L'*|z.2-t0'|
        let G := fun z : PParabolic.Space n × ℝ => A' • PParabolic.HilbertVec.ofVec (b.grad z.1)
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a' d' upper G ∧
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a' d' lower (fun z => -G z) ∧
        PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a' d') upper ∧
        PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a' d') lower ∧
        Tendsto upper (𝓝[closure D ×ˢ Icc a' d'] (x0,t0')) (𝓝 (c+ε)) ∧
        Tendsto lower (𝓝[closure D ×ˢ Icc a' d'] (x0,t0')) (𝓝 (c-ε))) ∧
      0 ≤ A ∧ 0 ≤ L ∧ L ≤ A^(p.val-1) ∧
      let B := fun z : PParabolic.Space n × ℝ => A*v z.1+L*|z.2-t0|
      ContinuousOn B (closure D ×ˢ Icc a d) ∧ B (x0,t0) = 0 ∧
      (∀ z ∈ closure D ×ˢ Icc a d, 0 ≤ B z) ∧
      PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a d) B ∧
      PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a d) (fun z => -B z) ∧
      (∀ z ∈ ((closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a d)) \ N,
        M ≤ B z) := by
  obtain ⟨ρ,hρ,hρN⟩ := PParabolic.Analysis.Internal.Comparison.spaceTimeBall_small (x0,t0) hN
  let r : ℝ := ρ/2
  have hr : 0 < r := by dsimp [r]; linarith
  let η : ℝ := min r ((t0-a)/2)
  have hη : 0 < η := by
    dsimp [η]
    exact lt_min hr (by linarith [ht0.1])
  have hηr : η ≤ r := min_le_left _ _
  have hηtime : η ≤ (t0-a)/2 := min_le_right _ _
  obtain ⟨L,hL0,hML,A,hA0,hAL,hMAraw⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.exists_lateral_cap_parameters p 1 η M (by norm_num) hη
  have hMA : M ≤ A := by simpa only [mul_one] using hMAraw
  obtain ⟨g,b,v,hg,hg01,hgnear,hgone,htrace,hpoisson,hvae,hvC,hvboundary,
      hvx0,hvnonneg,hvpos,hvfar,hstrict⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.exists_strict_lateral_poisson_cap hn p hp hp2 D hD hDc hDb hDl x0 hx0 r hr
  let B : PParabolic.Space n × ℝ → ℝ := fun z => A*v z.1+L*|z.2-t0|
  have hsign := hstrict a d 0 0 A L t0 had hA0 hL0 hAL
  have hspaceTimeBall (x : PParabolic.Space n) (t : ℝ)
      (hx : PParabolic.spatialLength (x-x0) < r) (ht : |t-t0| < r) :
      (x,t) ∈ PParabolic.Analysis.Internal.Comparison.spaceTimeBall (x0,t0) ρ := by
    change Real.sqrt (PParabolic.spatialLength (x-x0)^2+(t-t0)^2) < ρ
    apply (Real.sqrt_lt' hρ).mpr
    have hx0' : 0 ≤ PParabolic.spatialLength (x-x0) := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      exact norm_nonneg _
    have ht0' : 0 ≤ |t-t0| := abs_nonneg _
    have hxsq : PParabolic.spatialLength (x-x0)^2 ≤ r^2 := pow_le_pow_left₀ hx0' hx.le 2
    have htsq : (t-t0)^2 ≤ r^2 := by
      calc
        (t-t0)^2 = |t-t0|^2 := by rw [sq_abs]
        _ ≤ r^2 := pow_le_pow_left₀ ht0' ht.le 2
    dsimp [r] at hxsq htsq
    nlinarith only [hxsq,htsq,sq_pos_of_pos hρ]
  have hvContinuous : ContinuousOn (fun z : PParabolic.Space n × ℝ => v z.1)
      (closure D ×ˢ Icc a d) := by
    exact hvC.comp continuous_fst.continuousOn (by intro z hz; exact hz.1)
  have hspaceContinuous : ContinuousOn (fun z : PParabolic.Space n × ℝ => A*v z.1)
      (closure D ×ˢ Icc a d) := continuousOn_const.mul hvContinuous
  have htimeContinuous : Continuous (fun z : PParabolic.Space n × ℝ => L*|z.2-t0|) := by
    fun_prop
  have hBcont : ContinuousOn B (closure D ×ˢ Icc a d) := by
    apply ContinuousOn.congr (hspaceContinuous.add htimeContinuous.continuousOn)
    intro z hz
    rfl
  have hBzero : B (x0,t0) = 0 := by simp [B,hvx0]
  have hBnonneg : ∀ z ∈ closure D ×ˢ Icc a d, 0 ≤ B z := by
    intro z hz
    change 0 ≤ A*v z.1+L*|z.2-t0|
    exact add_nonneg (mul_nonneg hA0 (hvnonneg z.1 hz.1))
      (mul_nonneg hL0 (abs_nonneg _))
  have hBsup : PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a d) B := by
    simpa [B] using hsign.2.2.1
  have hBsub : PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a d)
      (fun z => -B z) := by
    convert hsign.2.2.2.1 using 1
    · ext z
      dsimp [B]
      ring
  have hBdom : ∀ z ∈ ((closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a d)) \ N,
      M ≤ B z := by
    intro z hz
    rcases hz.1 with hzbottom | hzside
    · rcases hzbottom with ⟨hx,hxt⟩
      have hzt : z.2 = a := Set.mem_singleton_iff.mp hxt
      have hηbottom : η ≤ t0-a := by linarith [hηtime]
      have htime : η ≤ |z.2-t0| := by
        rw [hzt,abs_of_neg (by linarith [ht0.1])]
        linarith [hηbottom]
      change M ≤ A*v z.1+L*|z.2-t0|
      calc
        M ≤ L*η := hML
        _ ≤ L*|z.2-t0| := mul_le_mul_of_nonneg_left htime hL0
        _ ≤ A*v z.1+L*|z.2-t0| :=
          le_add_of_nonneg_left (mul_nonneg hA0 (hvnonneg z.1 hx))
    · rcases hzside with ⟨hx,ht⟩
      by_cases hfar : r ≤ PParabolic.spatialLength (z.1-x0)
      · have hvlarge : 1 ≤ v z.1 := hvfar z.1 hx hfar
        change M ≤ A*v z.1+L*|z.2-t0|
        calc
          M ≤ A := hMA
          _ ≤ A*v z.1 := by
            calc
              A = A*1 := by rw [mul_one]
              _ ≤ A*v z.1 := mul_le_mul_of_nonneg_left hvlarge hA0
          _ ≤ A*v z.1+L*|z.2-t0| :=
            le_add_of_nonneg_right (mul_nonneg hL0 (abs_nonneg _))
      · have hnear : PParabolic.spatialLength (z.1-x0) < r := lt_of_not_ge hfar
        have htime : η ≤ |z.2-t0| := by
          by_contra htime
          have htclose : |z.2-t0| < r := lt_of_lt_of_le (lt_of_not_ge htime) hηr
          exact hz.2 (hρN (hspaceTimeBall z.1 z.2 hnear htclose))
        change M ≤ A*v z.1+L*|z.2-t0|
        calc
          M ≤ L*η := hML
          _ ≤ L*|z.2-t0| := mul_le_mul_of_nonneg_left htime hL0
          _ ≤ A*v z.1+L*|z.2-t0| :=
            le_add_of_nonneg_left (mul_nonneg hA0 (hvnonneg z.1 (frontier_subset_closure hx)))
  refine ⟨r,g,b,v,A,L,hr,hg,hg01,hgnear,hgone,htrace,hpoisson,hvae,hvC,
    hvboundary,hvx0,hvnonneg,hvpos,hvfar,hstrict,hA0,hL0,hAL,hBcont,hBzero,
    hBnonneg,hBsup,hBsub,hBdom⟩

/-- The same prescribed-radius cap carries the time kink, flux scaling, and neighborhood domination. -/
private theorem strict_lateral_cap_public_composition {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDc : IsConnected D)
    (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (x0 : PParabolic.Space n) (hx0 : x0 ∈ frontier D)
    (a d t0 : ℝ) (had : a < d) (ht0 : t0 ∈ Ioo a d)
    (N : Set (PParabolic.Space n × ℝ)) (hN : N ∈ 𝓝 (x0,t0)) (M : ℝ)
    (r : ℝ) (hr : 0 < r) :
    ∃ (g : PParabolic.Space n → ℝ) (b : PParabolic.FunctionSpaces.W1pFunction D p.q)
      (v : PParabolic.Space n → ℝ) (A L : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) g ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
      (∃ s : ℝ, 0 < s ∧ ∀ x, PParabolic.spatialLength (x-x0) < s → g x = 0) ∧
      (∀ x, r ≤ PParabolic.spatialLength (x-x0) → g x = 1) ∧
      PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b ∧ PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl b ∧
      v =ᵐ[volume.restrict D] b.toFun ∧ ContinuousOn v (closure D) ∧
      (∀ x ∈ frontier D, v x = g x) ∧ v x0 = 0 ∧
      (∀ x ∈ closure D, 0 ≤ v x) ∧ (∀ x ∈ D, 0 < v x) ∧
      (∀ x ∈ frontier D, r ≤ PParabolic.spatialLength (x-x0) → 1 ≤ v x) ∧
      (∀ (a' d' c ε A' L' t0' : ℝ), a' < d' → 0 ≤ A' → 0 ≤ L' →
        L' ≤ A'^(p.val-1) →
        let upper := fun z : PParabolic.Space n × ℝ => c+ε+A'*v z.1+L'*|z.2-t0'|
        let lower := fun z : PParabolic.Space n × ℝ => c-ε-A'*v z.1-L'*|z.2-t0'|
        let G := fun z : PParabolic.Space n × ℝ => A' • PParabolic.HilbertVec.ofVec (b.grad z.1)
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a' d' upper G ∧
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a' d' lower (fun z => -G z) ∧
        PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a' d') upper ∧
        PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a' d') lower ∧
        Tendsto upper (𝓝[closure D ×ˢ Icc a' d'] (x0,t0')) (𝓝 (c+ε)) ∧
        Tendsto lower (𝓝[closure D ×ˢ Icc a' d'] (x0,t0')) (𝓝 (c-ε))) ∧
      (∀ c' L' t0' a' d' : ℝ,
        AbsolutelyContinuousOnInterval
          (fun t : ℝ => c'+L'*|t-t0'|) a' d' ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a' d',
          HasDerivAt (fun s : ℝ => c'+L'*|s-t0'|)
            (if t.val < t0' then -L' else L') t.val)) ∧
      (∀ A' : ℝ, 0 ≤ A' → ∀ x : PParabolic.Space n,
        PParabolic.Equation.pFlux p (A' • PParabolic.HilbertVec.ofVec (b.grad x)) =
          A'^(p.val-1) • PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x))) ∧
      (∀ A' : ℝ, 0 ≤ A' → ∀ T : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (A' • PParabolic.HilbertVec.ofVec (b.grad x)))
          (PParabolic.HilbertVec.ofVec (T.grad x))) =
          A'^(p.val-1) * ∫ x in D, T.toW1pFunction.toFun x) ∧
      0 ≤ A ∧ 0 ≤ L ∧ L ≤ A^(p.val-1) ∧
      let B := fun z : PParabolic.Space n × ℝ => A*v z.1+L*|z.2-t0|
      ContinuousOn B (closure D ×ˢ Icc a d) ∧ B (x0,t0) = 0 ∧
      (∀ z ∈ closure D ×ˢ Icc a d, 0 ≤ B z) ∧
      PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a d) B ∧
      PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a d) (fun z => -B z) ∧
      (∀ z ∈ ((closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a d)) \ N,
        M ≤ B z) := by
  obtain ⟨ρ,hρ,hρN⟩ := PParabolic.Analysis.Internal.Comparison.spaceTimeBall_small (x0,t0) hN
  let rCut : ℝ := min r (ρ/2)
  have hrCut : 0 < rCut := by
    dsimp [rCut]
    exact lt_min hr (by linarith [hρ])
  have hrCutρ : rCut ≤ ρ/2 := min_le_right _ _
  have hrCutr : rCut ≤ r := min_le_left _ _
  let η : ℝ := min rCut ((t0-a)/2)
  have hη : 0 < η := by
    dsimp [η]
    exact lt_min hrCut (by linarith [ht0.1])
  have hηr : η ≤ rCut := min_le_left _ _
  have hηtime : η ≤ (t0-a)/2 := min_le_right _ _
  obtain ⟨g,b,v,hg,hg01,hgnear,hgone,htrace,hpoisson,hvae,hvC,hvboundary,
      hvx0,hvnonneg,hvpos,hvfar,hstrict⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.exists_strict_lateral_poisson_cap hn p hp hp2 D hD hDc hDb hDl x0 hx0 rCut hrCut
  have hcapr : ∀ x ∈ frontier D, r ≤ PParabolic.spatialLength (x-x0) → 1 ≤ v x := by
    intro x hx hxr
    exact hvfar x hx (le_trans hrCutr hxr)
  have hgoner : ∀ x, r ≤ PParabolic.spatialLength (x-x0) → g x = 1 := by
    intro x hxr
    exact hgone x (le_trans hrCutr hxr)
  obtain ⟨L,hL0,hML,A,hA0,hAL,hMAraw⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.exists_lateral_cap_parameters p 1 η M (by norm_num) hη
  have hMA : M ≤ A := by simpa only [mul_one] using hMAraw
  let B : PParabolic.Space n × ℝ → ℝ := fun z => A*v z.1+L*|z.2-t0|
  have hsign := hstrict a d 0 0 A L t0 had hA0 hL0 hAL
  have hspaceTimeBall (x : PParabolic.Space n) (t : ℝ)
      (hx : PParabolic.spatialLength (x-x0) < rCut) (ht : |t-t0| < rCut) :
      (x,t) ∈ PParabolic.Analysis.Internal.Comparison.spaceTimeBall (x0,t0) ρ := by
    change Real.sqrt (PParabolic.spatialLength (x-x0)^2+(t-t0)^2) < ρ
    apply (Real.sqrt_lt' hρ).mpr
    have hx0' : 0 ≤ PParabolic.spatialLength (x-x0) := by
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      exact norm_nonneg _
    have ht0' : 0 ≤ |t-t0| := abs_nonneg _
    have hrCutSq : rCut^2 ≤ (ρ/2)^2 :=
      pow_le_pow_left₀ (le_of_lt hrCut) hrCutρ 2
    have hxsq : PParabolic.spatialLength (x-x0)^2 ≤ (ρ/2)^2 :=
      (pow_le_pow_left₀ hx0' hx.le 2).trans hrCutSq
    have htsq : (t-t0)^2 ≤ (ρ/2)^2 := by
      calc
        (t-t0)^2 = |t-t0|^2 := by rw [sq_abs]
        _ ≤ rCut^2 := pow_le_pow_left₀ ht0' ht.le 2
        _ ≤ (ρ/2)^2 := hrCutSq
    nlinarith only [hxsq,htsq,sq_pos_of_pos hρ]
  have hvContinuous : ContinuousOn (fun z : PParabolic.Space n × ℝ => v z.1)
      (closure D ×ˢ Icc a d) := by
    exact hvC.comp continuous_fst.continuousOn (by intro z hz; exact hz.1)
  have hspaceContinuous : ContinuousOn (fun z : PParabolic.Space n × ℝ => A*v z.1)
      (closure D ×ˢ Icc a d) := continuousOn_const.mul hvContinuous
  have htimeContinuous : Continuous (fun z : PParabolic.Space n × ℝ => L*|z.2-t0|) := by
    fun_prop
  have hBcont : ContinuousOn B (closure D ×ˢ Icc a d) := by
    apply ContinuousOn.congr (hspaceContinuous.add htimeContinuous.continuousOn)
    intro z hz
    rfl
  have hBzero : B (x0,t0) = 0 := by simp [B,hvx0]
  have hBnonneg : ∀ z ∈ closure D ×ˢ Icc a d, 0 ≤ B z := by
    intro z hz
    change 0 ≤ A*v z.1+L*|z.2-t0|
    exact add_nonneg (mul_nonneg hA0 (hvnonneg z.1 hz.1))
      (mul_nonneg hL0 (abs_nonneg _))
  have hscaling : ∀ A' : ℝ, 0 ≤ A' → ∀ x : PParabolic.Space n,
      PParabolic.Equation.pFlux p (A' • PParabolic.HilbertVec.ofVec (b.grad x)) =
        A'^(p.val-1) • PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x)) := by
    intro A' hA' x
    by_cases hpos : 0 < A'
    · exact PParabolic.Equation.Internal.LocalEnergy.Scaling.pFlux_smul_pos p hpos _
    · have hz : A' = 0 := le_antisymm (le_of_not_gt hpos) hA'
      subst A'
      have hq : 0 < p.val-1 := by linarith [p.one_lt]
      simp [PParabolic.Equation.pFlux, Real.zero_rpow (ne_of_gt hq)]
  have hweakScaling : ∀ A' : ℝ, 0 ≤ A' → ∀ T : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (A' • PParabolic.HilbertVec.ofVec (b.grad x)))
        (PParabolic.HilbertVec.ofVec (T.grad x))) =
        A'^(p.val-1) * ∫ x in D, T.toW1pFunction.toFun x := by
    intro A' hA' T
    calc
      (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (A' • PParabolic.HilbertVec.ofVec (b.grad x)))
          (PParabolic.HilbertVec.ofVec (T.grad x))) =
        ∫ x in D, A'^(p.val-1) * inner ℝ
          (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x)))
          (PParabolic.HilbertVec.ofVec (T.grad x)) := by
            apply setIntegral_congr_ae
            · exact hD.measurableSet
            · filter_upwards [] with x _
              rw [hscaling A' hA' x, real_inner_smul_left]
      _ = A'^(p.val-1) * ∫ x in D,
          inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (b.grad x)))
            (PParabolic.HilbertVec.ofVec (T.grad x)) := by rw [integral_const_mul]
      _ = _ := by rw [hpoisson T]
  have htime : ∀ c' L' t0' a' d' : ℝ,
      AbsolutelyContinuousOnInterval (fun t : ℝ => c'+L'*|t-t0'|) a' d' ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a' d',
        HasDerivAt (fun s : ℝ => c'+L'*|s-t0'|)
          (if t.val < t0' then -L' else L') t.val) := by
    intro c' L' t0' a' d'
    exact PParabolic.Dirichlet.Internal.Evolution.absolute_time_factor_ac_derivative c' L' t0' a' d'
  have hBsup : PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a d) B := by
    simpa [B] using hsign.2.2.1
  have hBsub : PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a d)
      (fun z => -B z) := by
    convert hsign.2.2.2.1 using 1
    · ext z
      dsimp [B]
      ring
  have hBdom : ∀ z ∈ ((closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a d)) \ N,
      M ≤ B z := by
    intro z hz
    rcases hz.1 with hzbottom | hzside
    · rcases hzbottom with ⟨hx,hxt⟩
      have hzt : z.2 = a := Set.mem_singleton_iff.mp hxt
      have hηbottom : η ≤ t0-a := by linarith [hηtime]
      have htime : η ≤ |z.2-t0| := by
        rw [hzt,abs_of_neg (by linarith [ht0.1])]
        linarith [hηbottom]
      change M ≤ A*v z.1+L*|z.2-t0|
      calc
        M ≤ L*η := hML
        _ ≤ L*|z.2-t0| := mul_le_mul_of_nonneg_left htime hL0
        _ ≤ A*v z.1+L*|z.2-t0| :=
          le_add_of_nonneg_left (mul_nonneg hA0 (hvnonneg z.1 hx))
    · rcases hzside with ⟨hx,ht⟩
      by_cases hfar : rCut ≤ PParabolic.spatialLength (z.1-x0)
      · have hvlarge : 1 ≤ v z.1 := hvfar z.1 hx hfar
        change M ≤ A*v z.1+L*|z.2-t0|
        calc
          M ≤ A := hMA
          _ ≤ A*v z.1 := by
            calc
              A = A*1 := by rw [mul_one]
              _ ≤ A*v z.1 := mul_le_mul_of_nonneg_left hvlarge hA0
          _ ≤ A*v z.1+L*|z.2-t0| :=
            le_add_of_nonneg_right (mul_nonneg hL0 (abs_nonneg _))
      · have hnear : PParabolic.spatialLength (z.1-x0) < rCut := lt_of_not_ge hfar
        have htime : η ≤ |z.2-t0| := by
          by_contra htime
          have htclose : |z.2-t0| < rCut := lt_of_lt_of_le (lt_of_not_ge htime) hηr
          exact hz.2 (hρN (hspaceTimeBall z.1 z.2 hnear htclose))
        change M ≤ A*v z.1+L*|z.2-t0|
        calc
          M ≤ L*η := hML
          _ ≤ L*|z.2-t0| := mul_le_mul_of_nonneg_left htime hL0
          _ ≤ A*v z.1+L*|z.2-t0| :=
            le_add_of_nonneg_left (mul_nonneg hA0 (hvnonneg z.1 (frontier_subset_closure hx)))
  refine ⟨g,b,v,A,L,hg,hg01,hgnear,hgoner,htrace,hpoisson,hvae,hvC,
    hvboundary,hvx0,hvnonneg,hvpos,hcapr,hstrict,htime,hscaling,hweakScaling,
    hA0,hL0,hAL,hBcont,hBzero,
    hBnonneg,hBsup,hBsub,hBdom⟩

/-- The lateral cap and bottom radial barrier compositions for both point types. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.dirichlet_box_barriers_public_composition {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDc : IsConnected D)
    (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (a d : ℝ) (had : a < d) :
    (∀ (x0 : PParabolic.Space n), x0 ∈ frontier D → ∀ t0 : ℝ, t0 ∈ Ioo a d →
      ∀ (N : Set (PParabolic.Space n × ℝ)), N ∈ 𝓝 (x0,t0) → ∀ M : ℝ,
      ∃ (r : ℝ) (g : PParabolic.Space n → ℝ) (b : PParabolic.FunctionSpaces.W1pFunction D p.q)
        (v : PParabolic.Space n → ℝ) (A L : ℝ),
        0 < r ∧ ContDiff ℝ (⊤ : ℕ∞) g ∧
        (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
        (∃ s : ℝ, 0 < s ∧ ∀ x, PParabolic.spatialLength (x-x0) < s → g x = 0) ∧
        (∀ x, r ≤ PParabolic.spatialLength (x-x0) → g x = 1) ∧
        PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b ∧ PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl b ∧
        v =ᵐ[volume.restrict D] b.toFun ∧ ContinuousOn v (closure D) ∧
        (∀ x ∈ frontier D, v x = g x) ∧ v x0 = 0 ∧
        (∀ x ∈ closure D, 0 ≤ v x) ∧ (∀ x ∈ D, 0 < v x) ∧
        (∀ x ∈ frontier D, r ≤ PParabolic.spatialLength (x-x0) → 1 ≤ v x) ∧
        (∀ (a' d' c ε A' L' t0' : ℝ), a' < d' → 0 ≤ A' → 0 ≤ L' →
          L' ≤ A'^(p.val-1) →
          let upper := fun z : PParabolic.Space n × ℝ => c+ε+A'*v z.1+L'*|z.2-t0'|
          let lower := fun z : PParabolic.Space n × ℝ => c-ε-A'*v z.1-L'*|z.2-t0'|
          let G := fun z : PParabolic.Space n × ℝ => A' • PParabolic.HilbertVec.ofVec (b.grad z.1)
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a' d' upper G ∧
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a' d' lower (fun z => -G z) ∧
          PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a' d') upper ∧
          PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a' d') lower ∧
          Tendsto upper (𝓝[closure D ×ˢ Icc a' d'] (x0,t0')) (𝓝 (c+ε)) ∧
          Tendsto lower (𝓝[closure D ×ˢ Icc a' d'] (x0,t0')) (𝓝 (c-ε))) ∧
        0 ≤ A ∧ 0 ≤ L ∧ L ≤ A^(p.val-1) ∧
        let B := fun z : PParabolic.Space n × ℝ => A*v z.1+L*|z.2-t0|
        ContinuousOn B (closure D ×ˢ Icc a d) ∧ B (x0,t0) = 0 ∧
        (∀ z ∈ closure D ×ˢ Icc a d, 0 ≤ B z) ∧
        PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a d) B ∧
        PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a d) (fun z => -B z) ∧
        (∀ z ∈ ((closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a d)) \ N, M ≤ B z)) ∧
    (∀ (x0 : PParabolic.Space n), x0 ∈ closure D →
      ∀ (N : Set (PParabolic.Space n × ℝ)), N ∈ 𝓝 (x0,a) → ∀ M : ℝ,
      ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧
        (n:ℝ)*(K*(p.val/(p.val-1)))^(p.val-1) ≤ L ∧
        let B := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L
        Continuous B ∧ B (x0,a) = 0 ∧
        PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a d) B ∧
        PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a d) (fun z => -B z) ∧
        (∀ z, a ≤ z.2 → 0 ≤ B z) ∧
        (∀ z ∈ ((closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a d)) \ N,
          M ≤ B z)) := by
  constructor
  · intro x0 hx0 t0 ht0 N hN M
    exact Wiener.Comparison.exists_strict_lateral_cap_with_fixed_neighborhood hn p hp hp2 D hD hDc
      hDb hDl x0 hx0 a d t0 had ht0 N hN M
  · intro x0 hx0 N hN M
    exact PParabolic.Dirichlet.Internal.Comparison.exists_bottom_barrier_neighborhood_cap hn p D a d had x0 hx0 N hN M

/-- The lateral box-barrier paragraph uses the prescribed radius and a cap
chosen after the comparison neighborhood. -/
private theorem dirichlet_box_barriers_lateral_public_composition {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDc : IsConnected D)
    (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (a d : ℝ) (had : a < d)
    (x0 : PParabolic.Space n) (hx0 : x0 ∈ frontier D)
    (t0 : ℝ) (ht0 : t0 ∈ Ioo a d)
    (N : Set (PParabolic.Space n × ℝ)) (hN : N ∈ 𝓝 (x0,t0)) (M r : ℝ) (hr : 0 < r) :
    ∃ (g : PParabolic.Space n → ℝ) (b : PParabolic.FunctionSpaces.W1pFunction D p.q)
      (v : PParabolic.Space n → ℝ) (A L : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) g ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
      (∃ s : ℝ, 0 < s ∧ ∀ x, PParabolic.spatialLength (x-x0) < s → g x = 0) ∧
      (∀ x, r ≤ PParabolic.spatialLength (x-x0) → g x = 1) ∧
      PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b ∧ PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl b ∧
      v =ᵐ[volume.restrict D] b.toFun ∧ ContinuousOn v (closure D) ∧
      (∀ x ∈ frontier D, v x = g x) ∧ v x0 = 0 ∧
      (∀ x ∈ closure D, 0 ≤ v x) ∧ (∀ x ∈ D, 0 < v x) ∧
      (∀ x ∈ frontier D, r ≤ PParabolic.spatialLength (x-x0) → 1 ≤ v x) ∧
      (∀ (a' d' c ε A' L' t0' : ℝ), a' < d' → 0 ≤ A' → 0 ≤ L' →
        L' ≤ A'^(p.val-1) →
        let upper := fun z : PParabolic.Space n × ℝ => c+ε+A'*v z.1+L'*|z.2-t0'|
        let lower := fun z : PParabolic.Space n × ℝ => c-ε-A'*v z.1-L'*|z.2-t0'|
        let G := fun z : PParabolic.Space n × ℝ => A' • PParabolic.HilbertVec.ofVec (b.grad z.1)
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a' d' upper G ∧
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a' d' lower (fun z => -G z) ∧
        PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a' d') upper ∧
        PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a' d') lower ∧
        Tendsto upper (𝓝[closure D ×ˢ Icc a' d'] (x0,t0')) (𝓝 (c+ε)) ∧
        Tendsto lower (𝓝[closure D ×ˢ Icc a' d'] (x0,t0')) (𝓝 (c-ε))) ∧
      0 ≤ A ∧ 0 ≤ L ∧ L ≤ A^(p.val-1) ∧
      let B := fun z : PParabolic.Space n × ℝ => A*v z.1+L*|z.2-t0|
      ContinuousOn B (closure D ×ˢ Icc a d) ∧ B (x0,t0) = 0 ∧
      (∀ z ∈ closure D ×ˢ Icc a d, 0 ≤ B z) ∧
      PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a d) B ∧
      PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a d) (fun z => -B z) ∧
      (∀ z ∈ ((closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a d)) \ N, M ≤ B z) := by
  obtain ⟨g,b,v,A,L,hg,hg01,hgnear,hgone,htrace,hpoisson,hvae,hvC,
      hvboundary,hvx0,hvnonneg,hvpos,hcap,hstrict,_htime,_hscale,_hweakScale,
      hA0,hL0,hAL,hBcont,hBzero,hBnonneg,hBsup,hBsub,hBdom⟩ :=
    strict_lateral_cap_public_composition hn p hp hp2 D hD hDc hDb hDl
      x0 hx0 a d t0 had ht0 N hN M r hr
  exact ⟨g,b,v,A,L,hg,hg01,hgnear,hgone,htrace,hpoisson,hvae,hvC,
    hvboundary,hvx0,hvnonneg,hvpos,hcap,hstrict,hA0,hL0,hAL,
    hBcont,hBzero,hBnonneg,hBsup,hBsub,hBdom⟩

private theorem exists_interior_ball_torsion_comparison_for_composition {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q) (heq : PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl b)
    (v : PParabolic.Space n → ℝ) (hv : v =ᵐ[volume.restrict D] b.toFun)
    (hcont : ContinuousOn v (closure D))
    (hboundary : ∀ y ∈ frontier D, 0 ≤ v y) :
    ∀ x ∈ D, ∃ R : ℝ, ∃ H : PParabolic.FunctionSpaces.W1pFunction D p.q,
      0 < R ∧
      H.toFun = (fun y =>
        ((1/(n:ℝ))^(1/(p.val-1))/(p.val/(p.val-1))) *
          (R^(p.val/(p.val-1))-PParabolic.spatialLength (y-x)^(p.val/(p.val-1)))) ∧
      PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl H ∧
      PParabolic.Elliptic.Internal.Comparison.centeredBall x R ⊆ D ∧
      (∀ y ∈ PParabolic.Elliptic.Internal.Comparison.centeredBall x R, H.toFun y ≤ v y) ∧ 0 < H.toFun x := by
  intro x hx
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds hx)
  let R : ℝ := ρ/2
  have hR : 0 < R := by dsimp [R]; linarith
  have hRρ : R ≤ ρ := by dsimp [R]; linarith
  obtain ⟨H,hHval,hHeq⟩ := exists_radial_poisson_majorant_at_center_for_composition
    hn p D hD hDb hDl x 0 R hR
  let q : ℝ := p.val/(p.val-1)
  let K : ℝ := (1/(n:ℝ))^(1/(p.val-1))/q
  have hq : 0 < q := by dsimp [q]; exact div_pos p.pos (sub_pos.mpr p.one_lt)
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hK : 0 < K := by
    dsimp [K,q]
    exact div_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hn0) _) (div_pos p.pos (sub_pos.mpr p.one_lt))
  let Φ : PParabolic.Space n → ℝ := fun y => K*(R^q-PParabolic.spatialLength (y-x)^q)
  have hHval' : H.toFun = Φ := by simpa [Φ,q,K] using hHval
  have hradial : ContDiff ℝ 1 Φ := by
    let J : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x 0 K 0
    let B : PParabolic.Space n → ℝ := fun y => J (y,0)
    have hJ : ContDiff ℝ 1 J := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_contDiff p x 0 K 0
    have hemb : ContDiff ℝ 1 (fun y : PParabolic.Space n => (y,(0:ℝ))) :=
      contDiff_id.prodMk contDiff_const
    have hB : ContDiff ℝ 1 B := by dsimp [B,J]; exact hJ.comp hemb
    have hprofile : Φ = fun y => K*R^q-B y := by
      funext y
      simp [Φ,B,J,PParabolic.Equation.Internal.Comparison.bottomPowerBarrier,q]
      ring
    rw [hprofile]
    exact (contDiff_const.sub hB)
  have hHcont : ContinuousOn H.toFun (closure D) := by
    rw [hHval']
    exact hradial.continuous.continuousOn
  have hHboundary (y : PParabolic.Space n) (hy : y ∈ frontier D) : H.toFun y ≤ v y := by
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
      _ ≤ v y := hboundary y hy
  have hraw : (fun y => H.toFun y-b.toFun y) =ᵐ[volume.restrict D]
      (fun y => H.toFun y-v y) := by
    filter_upwards [hv] with y hy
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
    toFun := fun y => H.toFun y-v y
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
    change ContinuousOn (fun y => H.toFun y-v y) (closure D)
    exact hHcont.sub hcont
  have hdboundary : ∀ y ∈ frontier D, d y ≤ 0 := by
    intro y hy
    exact sub_nonpos.mpr (hHboundary y hy)
  obtain ⟨z,hzval,_⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.exists_w10p_positivePart_of_continuous_boundary_nonpos p hD hDb d hdcont hdboundary
  have hz : z.toW1pFunction.toFun =ᵐ[volume.restrict D]
      (fun y => max (H.toFun y-b.toFun y) 0) := by
    filter_upwards [hv] with y hy
    rw [hzval]
    change max (H.toFun y-v y) 0 = max (H.toFun y-b.toFun y) 0
    rw [hy]
  have hcomp := PParabolic.Elliptic.Internal.Comparison.elliptic_comparison_of_positivePart_zeroTrace hn p hD hDb H b
    (fun T => (hHeq T).trans (heq T).symm) z hz
  have hba : H.toFun ≤ᵐ[volume.restrict D] v := by
    filter_upwards [hcomp,hv] with y hy hb
    rw [hb]
    exact hy
  have hpoint := PParabolic.Dirichlet.Internal.Comparison.continuous_ae_order_on_open_spatial D hD H.toFun v
    (hHcont.mono subset_closure) (hcont.mono subset_closure) hba
  have hballD : PParabolic.Elliptic.Internal.Comparison.centeredBall x R ⊆ D := by
    intro y hy
    have hdistbound : dist y x ≤ PParabolic.spatialLength (y-x) := by
      calc
        dist y x = ‖y-x‖ := by rw [dist_eq_norm]
        _ ≤ PParabolic.spatialLength (y-x) := by
          rw [PParabolic.Analysis.spatialLength_eq_norm]
          apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
          intro i
          exact PiLp.norm_apply_le (PParabolic.HilbertVec.ofVec (y-x)) i
    apply hball
    exact Metric.mem_ball.mpr (hdistbound.trans_lt (hy.trans_le hRρ))
  have hcenter : H.toFun x = K*R^q := by
    rw [hHval']
    change K*(R^q-PParabolic.spatialLength (x-x)^q) = K*R^q
    have hlen0 : PParabolic.spatialLength (x-x) = 0 := by simp [PParabolic.spatialLength]
    rw [hlen0,Real.zero_rpow (ne_of_gt hq)]
    ring
  have hpositive : 0 < H.toFun x := by
    rw [hcenter]
    exact mul_pos hK (Real.rpow_pos_of_pos hR q)
  refine ⟨R,H,hR,?_,hHeq,hballD,?_,hpositive⟩
  · simpa [Φ,q,K] using hHval
  · intro y hy
    have hyD := hballD hy
    exact hpoint y hyD

private theorem exists_continuous_representative_of_original_poisson {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (g : PParabolic.Space n → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q) (htrace : PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b)
    (heq : PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl b) :
    ∃ v : PParabolic.Space n → ℝ,
      v =ᵐ[volume.restrict D] b.toFun ∧ ContinuousOn v (closure D) ∧
      ∀ x ∈ frontier D, v x = g x := by
  have hpreg : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := by
    rcases lt_or_gt_of_ne hp2 with hbelow | habove
    · exact Or.inl ⟨hp,hbelow⟩
    · exact Or.inr habove
  have hreg := PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_homogeneous_regularity hn p hpreg
  obtain ⟨v,hv,hvcont⟩ := PParabolic.Dirichlet.Internal.Comparison.exists_continuous_poisson_representative_interior
    hn p hp hp2 D hD hDb hDl g hg b htrace heq hreg
  exact PParabolic.Dirichlet.Internal.Comparison.exists_continuous_poisson_extension hn p hp hp2 D hD hDb hDl g hg
    b htrace heq v hv hvcont

/-- Exterior density, boundary continuity, and both positive-part decays for
an arbitrary smooth trace and the caller's original Poisson solution. -/
private theorem elliptic_poisson_boundary_composition {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (g : PParabolic.Space n → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q) (htrace : PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b)
    (heq : PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl b) :
    ∃ v : PParabolic.Space n → ℝ,
      v =ᵐ[volume.restrict D] b.toFun ∧ ContinuousOn v (closure D) ∧
      (∀ x0, x0 ∈ frontier D →
        ∃ ν r0 : ℝ, 0 < ν ∧ 0 < r0 ∧
          ∀ s : ℝ, 0 < s → s ≤ r0 →
            ENNReal.ofReal ν * volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0 : PParabolic.Space n) s) ≤
              volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s \ D)) ∧
      (∀ x0, x0 ∈ frontier D → v x0 = g x0) ∧
      (∀ x0, x0 ∈ frontier D →
        ∃ F : PParabolic.Space n → ℝ, (∀ x ∈ D, F x = v x) ∧
          (∀ x ∉ D, F x = g x) ∧ Tendsto F (𝓝 x0) (𝓝 (g x0)) ∧
          ∀ ε : ℝ, 0 < ε → ∃ rOsc : ℝ, 0 < rOsc ∧
            (∀ x ∈ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rOsc, |g x-g x0| < ε) ∧
            (let wp := fun x => max (b.toFun x-g x0-ε) 0
             let wm := fun x => max (g x0-ε-b.toFun x) 0
             let Gp := fun x => if g x0+ε < b.toFun x then PParabolic.HilbertVec.ofVec (b.grad x) else 0
             let Gm := fun x => if b.toFun x < g x0-ε then -PParabolic.HilbertVec.ofVec (b.grad x) else 0
             PParabolic.Elliptic.Internal.Comparison.HasLocalZeroTrace p D x0 rOsc wp ∧ PParabolic.Elliptic.Internal.Comparison.HasLocalZeroTrace p D x0 rOsc wm ∧
             PParabolic.Elliptic.Internal.Comparison.LocalEllipticSubsolution p D x0 rOsc wp Gp 1 ∧
             PParabolic.Elliptic.Internal.Comparison.LocalEllipticSubsolution p D x0 rOsc wm Gm 0 ∧
             PParabolic.Elliptic.Internal.Comparison.LocalEllipticSubsolution p D x0 rOsc wm Gm 1) ∧
            ∃ ν r0 : ℝ, 0 < ν ∧ 0 < r0 ∧
              PParabolic.Elliptic.Internal.Comparison.BoundaryDecayData p ν D x0 r0 1
                (fun x => max (b.toFun x-g x0-ε) 0)
                (fun x => if g x0+ε < b.toFun x then PParabolic.HilbertVec.ofVec (b.grad x) else 0) ∧
              PParabolic.Elliptic.Internal.Comparison.BoundaryDecayData p ν D x0 r0 1
                (fun x => max (g x0-ε-b.toFun x) 0)
                (fun x => if b.toFun x < g x0-ε then -PParabolic.HilbertVec.ofVec (b.grad x) else 0) ∧
              Tendsto (PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 (fun x => max (b.toFun x-g x0-ε) 0))
                (𝓝[>] 0) (𝓝 0) ∧
              Tendsto (PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 (fun x => max (g x0-ε-b.toFun x) 0))
                (𝓝[>] 0) (𝓝 0) ∧
              Tendsto (fun x => max (v x-g x0-ε) 0) (𝓝[D] x0) (𝓝 0) ∧
              Tendsto (fun x => max (g x0-ε-v x) 0) (𝓝[D] x0) (𝓝 0) ∧
              ∀ᶠ x in 𝓝[D] x0, g x0-ε ≤ v x ∧ v x ≤ g x0+ε) ∧
      ((∀ x ∈ frontier D, 0 ≤ g x) →
        ((∀ x ∈ closure D, 0 ≤ v x) ∧
        (∀ x ∈ D, 0 < v x) ∧
        (∀ x ∈ D, ∃ R : ℝ, ∃ H : PParabolic.FunctionSpaces.W1pFunction D p.q,
          0 < R ∧
          H.toFun = (fun y =>
            ((1/(n:ℝ))^(1/(p.val-1))/(p.val/(p.val-1))) *
              (R^(p.val/(p.val-1))-PParabolic.spatialLength (y-x)^(p.val/(p.val-1)))) ∧
          PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl H ∧
          PParabolic.Elliptic.Internal.Comparison.centeredBall x R ⊆ D ∧
          (∀ y ∈ PParabolic.Elliptic.Internal.Comparison.centeredBall x R, H.toFun y ≤ v y) ∧ 0 < H.toFun x))) := by
  obtain ⟨v,hv,hvcont,hboundary⟩ :=
    exists_continuous_representative_of_original_poisson hn p hp hp2 D hD hDb hDl
      g hg b htrace heq
  refine ⟨v,hv,hvcont,?_,?_,?_,?_⟩
  · intro x0 hx0
    exact PParabolic.Dirichlet.Internal.Comparison.lipschitz_boundary_exterior_density hn D hD hDl x0 hx0
  · exact hboundary
  · intro x0 hx0
    obtain ⟨F,hFinside,hFoutside,hFboundary⟩ := PParabolic.Dirichlet.Internal.Comparison.poisson_solution_boundary_limit
      hn p hp hp2 D hD hDb hDl g hg b htrace heq v hv
      (hvcont.mono subset_closure) x0 hx0
    have hFwithin : Tendsto F (𝓝[D] x0) (𝓝 (g x0)) :=
      hFboundary.mono_left nhdsWithin_le_nhds
    refine ⟨F,hFinside,hFoutside,hFboundary,?_⟩
    intro ε hε
    have hclose : ∀ᶠ x in 𝓝[D] x0, dist (F x) (g x0) < ε :=
      hFwithin.eventually (Metric.ball_mem_nhds _ hε)
    have hself : ∀ᶠ x in 𝓝[D] x0, x ∈ D := self_mem_nhdsWithin
    obtain ⟨rOsc,hrOsc,hosc,hparts⟩ := PParabolic.Elliptic.Internal.Comparison.poisson_boundary_positive_parts
      hn p D hD hDb hDl g hg b htrace heq x0 hx0 ε hε
    obtain ⟨ν,r0,hν,hr0,hdataP,hdataM,hlimP,hlimM⟩ :=
      PParabolic.Dirichlet.Internal.Comparison.poisson_boundary_parts_decay_data hn p hp hp2 D hD hDb hDl g hg b htrace heq x0 hx0 ε hε
    have hplusEventually : ∀ᶠ x in 𝓝[D] x0,
        max (v x-g x0-ε) 0 = 0 := by
      filter_upwards [hclose,hself] with x hxclose hxD
      have habs : |F x-g x0| < ε := by
        simpa only [Real.dist_eq] using hxclose
      have hlt : F x-g x0-ε < 0 := by
        have := (abs_lt.mp habs).2
        linarith
      rw [← hFinside x hxD]
      exact max_eq_right (le_of_lt hlt)
    have hminusEventually : ∀ᶠ x in 𝓝[D] x0,
        max (g x0-ε-v x) 0 = 0 := by
      filter_upwards [hclose,hself] with x hxclose hxD
      have habs : |F x-g x0| < ε := by
        simpa only [Real.dist_eq] using hxclose
      have hlt : g x0-ε-F x < 0 := by
        have := (abs_lt.mp habs).1
        linarith
      rw [← hFinside x hxD]
      exact max_eq_right (le_of_lt hlt)
    have hplusLimit : Tendsto (fun x => max (v x-g x0-ε) 0)
        (𝓝[D] x0) (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro δ hδ
      filter_upwards [hplusEventually] with x hx
      rw [hx]
      simpa using hδ
    have hminusLimit : Tendsto (fun x => max (g x0-ε-v x) 0)
        (𝓝[D] x0) (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro δ hδ
      filter_upwards [hminusEventually] with x hx
      rw [hx]
      simpa using hδ
    have hbounds : ∀ᶠ x in 𝓝[D] x0, g x0-ε ≤ v x ∧ v x ≤ g x0+ε := by
      filter_upwards [hclose,hself] with x hxclose hxD
      have habs : |F x-g x0| < ε := by
        simpa only [Real.dist_eq] using hxclose
      have habs' := abs_lt.mp habs
      rw [← hFinside x hxD]
      constructor <;> linarith
    exact ⟨rOsc,hrOsc,hosc,hparts,ν,r0,hν,hr0,hdataP,hdataM,hlimP,hlimM,
      hplusLimit,hminusLimit,hbounds⟩
  · intro hgnonneg
    have hboundary_nonneg : ∀ y ∈ frontier D, 0 ≤ v y := by
      intro y hy
      rw [hboundary y hy]
      exact hgnonneg y hy
    have hnonneg := PParabolic.Dirichlet.Internal.Comparison.poisson_extension_nonnegative_on_closure
      p D hD hDb hDl g b heq v hv hvcont hboundary hgnonneg
    refine ⟨hnonneg, ?_, ?_⟩
    · intro x hx
      obtain ⟨R,H,hR,hH,hHeq,hball,hbelow,hpositive⟩ :=
        exists_interior_ball_torsion_comparison_for_composition
          hn p D hD hDb hDl b heq v hv hvcont hboundary_nonneg x hx
      have hxball : x ∈ PParabolic.Elliptic.Internal.Comparison.centeredBall x R := by
        change PParabolic.spatialLength (x-x) < R
        simpa [PParabolic.spatialLength] using hR
      exact lt_of_lt_of_le hpositive (hbelow x hxball)
    · intro x hx
      exact exists_interior_ball_torsion_comparison_for_composition
        hn p D hD hDb hDl b heq v hv hvcont hboundary_nonneg x hx

end Wiener.Comparison
end
