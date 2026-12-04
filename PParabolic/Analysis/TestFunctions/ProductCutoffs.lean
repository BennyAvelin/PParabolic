/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.TestFunctions.SourceContracts
public import PParabolic.FunctionSpaces.Sobolev.WeakGradient
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Product rules for spatial and temporal cutoff functions. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace PParabolic.Analysis
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
open Set MeasureTheory Filter
open scoped ENNReal Topology
/-- The cutoff factor for the zero-trace remainder is unchanged by a second
cutoff whose support lies where the first cutoff is one. -/
theorem one_sub_mul_eq_of_tsupport_subset {n : ℕ}
    (η η' : PParabolic.Space n → ℝ)
    (hη' : tsupport η' ⊆ {x | η x = 1})
    (f : PParabolic.Space n → ℝ) :
    ∀ x, (1 - η' x) * ((1 - η x) * f x) = (1 - η x) * f x := by
  intro x
  by_cases hx : x ∈ tsupport η'
  · have hηx : η x = 1 := hη' hx
    simp [hηx]
  · have hη'x : η' x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [hη'x]

/-- The time derivative of a spatial cutoff times a test function differentiates
only the test function. -/
theorem spaceCutoff_timeDerivative_product {n : ℕ}
    (η : PParabolic.Space n → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (z : PParabolic.Space n × ℝ) :
    fderiv ℝ (fun y => (1 - η y.1) * φ y) z (0,1) =
      (1 - η z.1) * fderiv ℝ φ z (0,1) := by
  let q : PParabolic.Space n → ℝ := fun x => 1 - η x
  have hq : ContDiff ℝ (⊤ : ℕ∞) q := contDiff_const.sub hη
  have hqAt : DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ => q y.1) z :=
    (hq.differentiable (by simp)).differentiableAt.comp z differentiableAt_fst
  have hqder : fderiv ℝ (fun y : PParabolic.Space n × ℝ => q y.1) z (0,1) = 0 := by
    have hdf : fderiv ℝ (fun y : PParabolic.Space n × ℝ => q y.1) z =
        (fderiv ℝ q z.1).comp (ContinuousLinearMap.fst ℝ (PParabolic.Space n) ℝ) := by
      simpa only [fderiv_fst, Function.comp_def] using
        (fderiv_comp z (hq.differentiable (by simp)).differentiableAt differentiableAt_fst)
    rw [hdf]
    simp
  have hφAt : DifferentiableAt ℝ φ z := (hφ.differentiable (by simp)).differentiableAt
  change fderiv ℝ ((fun y : PParabolic.Space n × ℝ => q y.1) * φ) z (0,1) = _
  rw [fderiv_mul hqAt hφAt]
  simp [hqder, q, smul_eq_mul]

/-- A spatial cutoff can be inserted into the weak time-derivative identity
without changing its form. -/
theorem spaceCutoff_time_identity {n : ℕ}
    {D : Set (PParabolic.Space n)} {b T : ℝ}
    (η : PParabolic.Space n → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    {f h : PParabolic.Space n × ℝ → ℝ}
    (htime : ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ D ×ˢ Ioo b T →
      (∫ z, f z * fderiv ℝ φ z (0,1) ∂volume.restrict (D ×ˢ Ioo b T)) =
        -(∫ z, h z * φ z ∂volume.restrict (D ×ˢ Ioo b T)))
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ D ×ˢ Ioo b T) :
    (∫ z, ((1 - η z.1) * f z) * fderiv ℝ φ z (0,1)
      ∂volume.restrict (D ×ˢ Ioo b T)) =
      -(∫ z, ((1 - η z.1) * h z) * φ z
        ∂volume.restrict (D ×ˢ Ioo b T)) := by
  let ψ : PParabolic.Space n × ℝ → ℝ := fun z => (1 - η z.1) * φ z
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := (contDiff_const.sub (hη.comp contDiff_fst)).mul hφ
  have hcψ : HasCompactSupport ψ := hcφ.mul_left
  have hsψ : tsupport ψ ⊆ D ×ˢ Ioo b T := tsupport_mul_subset_right.trans hsφ
  have he := htime ψ hψ hcψ hsψ
  calc
    _ = ∫ z, f z * fderiv ℝ ψ z (0,1) ∂volume.restrict (D ×ˢ Ioo b T) := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [PParabolic.Analysis.spaceCutoff_timeDerivative_product η hη φ hφ z]
      ring
    _ = -(∫ z, h z * ψ z ∂volume.restrict (D ×ˢ Ioo b T)) := he
    _ = -(∫ z, ((1 - η z.1) * h z) * φ z
        ∂volume.restrict (D ×ˢ Ioo b T)) := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with z
      dsimp [ψ]
      ring

/-- Product rule for the spatial derivative of a spatially cut off test
function. -/
theorem spaceCutoff_spatialDerivative_product {n : ℕ}
    (η : PParabolic.Space n → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (z : PParabolic.Space n × ℝ) (i : Fin n) :
    fderiv ℝ (fun y => (1 - η y.1) * φ y) z
        (PParabolic.FunctionSpaces.Internal.basisVec i, 0) =
      (1 - η z.1) * fderiv ℝ φ z
          (PParabolic.FunctionSpaces.Internal.basisVec i, 0) -
        φ z * fderiv ℝ η z.1 (PParabolic.FunctionSpaces.Internal.basisVec i) := by
  let q : PParabolic.Space n → ℝ := fun x => 1 - η x
  have hq : ContDiff ℝ (⊤ : ℕ∞) q := contDiff_const.sub hη
  have hqAt : DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ => q y.1) z :=
    (hq.differentiable (by simp)).differentiableAt.comp z differentiableAt_fst
  have hqder : fderiv ℝ (fun y : PParabolic.Space n × ℝ => q y.1) z
      (PParabolic.FunctionSpaces.Internal.basisVec i, 0) =
      -fderiv ℝ η z.1 (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    have hdf : fderiv ℝ (fun y : PParabolic.Space n × ℝ => q y.1) z =
        (fderiv ℝ q z.1).comp (ContinuousLinearMap.fst ℝ (PParabolic.Space n) ℝ) := by
      simpa only [fderiv_fst, Function.comp_def] using
        (fderiv_comp z (hq.differentiable (by simp)).differentiableAt differentiableAt_fst)
    rw [hdf]
    change fderiv ℝ q z.1 (PParabolic.FunctionSpaces.Internal.basisVec i) = _
    simp only [q, fderiv_const_sub]
    rfl
  have hφAt : DifferentiableAt ℝ φ z := (hφ.differentiable (by simp)).differentiableAt
  change fderiv ℝ ((fun y : PParabolic.Space n × ℝ => q y.1) * φ) z
      (PParabolic.FunctionSpaces.Internal.basisVec i, 0) = _
  rw [fderiv_mul hqAt hφAt]
  simp only [add_apply, smul_apply,
    smul_eq_mul, hqder, q]
  ring

/-- A time cutoff is constant in spatial directions when differentiating its
product with a test function. -/
theorem timeCutoff_spatialDerivative_product {n : ℕ}
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (z : PParabolic.Space n × ℝ) (i : Fin n) :
    fderiv ℝ (fun y => θ y.2 * φ y) z
        (PParabolic.FunctionSpaces.Internal.basisVec i, 0) =
      θ z.2 * fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i, 0) := by
  have hq : ContDiff ℝ (⊤ : ℕ∞) (fun y : PParabolic.Space n × ℝ => θ y.2) :=
    hθ.comp contDiff_snd
  have hqAt : DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ => θ y.2) z :=
    (hq.differentiable (by simp)).differentiableAt
  have hqder : fderiv ℝ (fun y : PParabolic.Space n × ℝ => θ y.2) z
      (PParabolic.FunctionSpaces.Internal.basisVec i, 0) = 0 := by
    have hdf : fderiv ℝ (fun y : PParabolic.Space n × ℝ => θ y.2) z =
        (fderiv ℝ θ z.2).comp (ContinuousLinearMap.snd ℝ (PParabolic.Space n) ℝ) := by
      simpa only [fderiv_snd, Function.comp_def] using
        (fderiv_comp z (hθ.differentiable (by simp)).differentiableAt differentiableAt_snd)
    rw [hdf]
    simp
  have hφAt : DifferentiableAt ℝ φ z := (hφ.differentiable (by simp)).differentiableAt
  change fderiv ℝ ((fun y : PParabolic.Space n × ℝ => θ y.2) * φ) z
      (PParabolic.FunctionSpaces.Internal.basisVec i, 0) = _
  rw [fderiv_mul hqAt hφAt]
  simp only [add_apply, smul_apply,
    smul_eq_mul, hqder]
  ring

/-- Product rule for the time derivative of a time-cutoff test function. -/
theorem timeCutoff_timeDerivative_product {n : ℕ}
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (z : PParabolic.Space n × ℝ) :
    fderiv ℝ (fun y => θ y.2 * φ y) z (0, 1) =
      θ z.2 * fderiv ℝ φ z (0, 1) + fderiv ℝ θ z.2 1 * φ z := by
  have hq : ContDiff ℝ (⊤ : ℕ∞) (fun y : PParabolic.Space n × ℝ => θ y.2) :=
    hθ.comp contDiff_snd
  have hqAt : DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ => θ y.2) z :=
    (hq.differentiable (by simp)).differentiableAt
  have hqder : fderiv ℝ (fun y : PParabolic.Space n × ℝ => θ y.2) z (0, 1) =
      fderiv ℝ θ z.2 1 := by
    have hdf : fderiv ℝ (fun y : PParabolic.Space n × ℝ => θ y.2) z =
        (fderiv ℝ θ z.2).comp (ContinuousLinearMap.snd ℝ (PParabolic.Space n) ℝ) := by
      simpa only [fderiv_snd, Function.comp_def] using
        (fderiv_comp z (hθ.differentiable (by simp)).differentiableAt differentiableAt_snd)
    rw [hdf]
    simp
  have hφAt : DifferentiableAt ℝ φ z := (hφ.differentiable (by simp)).differentiableAt
  change fderiv ℝ ((fun y : PParabolic.Space n × ℝ => θ y.2) * φ) z (0, 1) = _
  rw [fderiv_mul hqAt hφAt]
  simp only [add_apply, smul_apply,
    smul_eq_mul, hqder]
  ring

/-- A nested spatial cutoff leaves the derivative of the outer complement
unchanged on the support of the inner cutoff. -/
theorem spatialDerivative_one_sub_mul_eq {n : ℕ}
    (η η' : PParabolic.Space n → ℝ)
    (_hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη' : ContDiff ℝ (⊤ : ℕ∞) η')
    (hsupp : tsupport η' ⊆ {x | η x = 1})
    (F G : PParabolic.Space n × ℝ → ℝ) (z : PParabolic.Space n × ℝ)
    (w : PParabolic.Space n) :
    (1 - η' z.1) * ((1 - η z.1) * G z - F z *
        fderiv ℝ η z.1 w) -
      F z * (1 - η z.1) * fderiv ℝ η' z.1 w =
        (1 - η z.1) * G z - F z * fderiv ℝ η z.1 w := by
  by_cases hz : z.1 ∈ tsupport η'
  · have hηz : η z.1 = 1 := hsupp hz
    by_cases hη'z : η' z.1 = 0
    · simp [hηz, hη'z]
    · have hnear : η =ᶠ[𝓝 z.1] (fun _ => (1 : ℝ)) := by
        have hopen : IsOpen {y | η' y ≠ 0} := isOpen_ne.preimage hη'.continuous
        filter_upwards [hopen.mem_nhds hη'z] with y hy
        have hySupport : y ∈ Function.support η' := by
          simpa [Function.mem_support] using hy
        exact hsupp (subset_closure hySupport)
      have hder : fderiv ℝ η z.1 = 0 := by
        rw [hnear.fderiv_eq, fderiv_const_apply]
      simp [hηz, hder]
  · have hη'z : η' z.1 = 0 := image_eq_zero_of_notMem_tsupport hz
    have hder : fderiv ℝ η' z.1 = 0 :=
      fderiv_of_notMem_tsupport (𝕜 := ℝ) hz
    simp [hη'z, hder]

/-- Multiplying any compact smooth continuation test by the complement of the
carrier cutoff preserves test admissibility and makes its support miss the
compact source carrier. This is the support-preserving step needed when the
regularized profiles are approximated by smooth tests. -/
theorem exists_smoothTest_one_sub_mul_disjoint_tsupport
    {n : ℕ} {U K : Set (Space n × ℝ)}
    (χ : Space n × ℝ → ℝ)
    (hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχK : ∀ᶠ z in 𝓝ˢ K, χ z = 1)
    (φ : Analysis.smoothTestSubmodule U) :
    ∃ ψ : Analysis.smoothTestSubmodule U,
      tsupport ψ.val ∩ K = ∅ ∧
      ∀ z, ψ.val z = (1 - χ z) * φ.val z := by
  let f : Space n × ℝ → ℝ := fun z => (1 - χ z) * φ.val z
  have hfcont : ContDiff ℝ (⊤ : ℕ∞) f :=
    (contDiff_const.sub hχsmooth).mul φ.property.1
  have hfc : HasCompactSupport f := φ.property.2.1.mul_left
  have hfsupport : tsupport f ⊆ U :=
    (tsupport_mul_subset_right (f := fun z => 1 - χ z) (g := φ.val)).trans
      φ.property.2.2
  let ψ : Analysis.smoothTestSubmodule U := ⟨f, ⟨hfcont, hfc, hfsupport⟩⟩
  have hlocal : ∀ z ∈ K, ∀ᶠ y in 𝓝 z, χ y = 1 :=
    eventually_nhdsSet_iff_forall.mp hχK
  have hnot (z : Space n × ℝ) (hz : z ∈ K) : z ∉ tsupport f := by
    change z ∉ closure (Function.support f)
    have hχmem : {y | χ y = 1} ∈ 𝓝 z := hlocal z hz
    have hzInterior : z ∈ interior {y | χ y = 1} :=
      mem_interior_iff_mem_nhds.mpr hχmem
    have hsupp : Function.support f ⊆ (interior {y | χ y = 1})ᶜ := by
      intro y hy
      by_contra hnot
      have hnot' : y ∈ interior {t | χ t = 1} := by simpa using hnot
      have hχy' : y ∈ {t | χ t = 1} := interior_subset hnot'
      have hχy : χ y = 1 := hχy'
      have hzero : f y = 0 := by simp [f, hχy]
      exact (Function.mem_support.mp hy) hzero
    have hclosed : IsClosed (interior {y | χ y = 1})ᶜ :=
      isClosed_compl_iff.mpr isOpen_interior
    have htsupp : tsupport f ⊆ (interior {y | χ y = 1})ᶜ :=
      closure_minimal hsupp hclosed
    intro hzSupport
    exact htsupp hzSupport hzInterior
  refine ⟨ψ, ?_, ?_⟩
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro z ⟨hzSupport, hzK⟩
    exact hnot z hzK hzSupport
  · intro z
    rfl
end PParabolic.Analysis

end
