/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Euclidean
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandTimeSmoothing
public import PParabolic.FunctionSpaces.TimeDependent.KernelConvolution

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import PParabolic.FunctionSpaces.TimeDependent.TimeConvolution.KernelBounds
import PParabolic.Analysis.MeasureTheory.TimeShears
import PParabolic.Capacity.Infrastructure.Necessity.SymmetricTimePairingCancellation

/-! Smoothness, support, and integration by parts for time-convolved profiles. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Function
open scoped ENNReal Topology Convolution Pointwise

namespace PParabolic.FunctionSpaces.Evolution

/-- Convolution in time preserves joint smoothness for a time-supported smooth profile. -/
theorem contDiff_timeConvolution {n : ℕ}
    {v : PParabolic.Space n × ℝ → ℝ}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) {a c : ℝ}
    (hsupp : ∀ x t, t ∉ Icc a c → v (x,t) = 0)
    {κ : ℝ → ℝ} (hκ : Continuous κ) (hcκ : HasCompactSupport κ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun z : PParabolic.Space n × ℝ => ∫ s, κ s * v (z.1,z.2-s)) := by
  let g : PParabolic.Space n → ℝ → ℝ := fun x t => v (x,t)
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) ↿g (univ ×ˢ univ) := by
    convert hv.contDiffOn using 1
    ext z
    rfl
  have hκI : Integrable κ (volume : Measure ℝ) :=
    hκ.integrable_of_hasCompactSupport hcκ
  have hconv := contDiffOn_convolution_right_with_param
    (L := ContinuousLinearMap.lsmul ℝ ℝ) (f := κ) (g := g)
    isOpen_univ isCompact_Icc (by
      intro x t _ ht
      exact hsupp x t ht)
    hκI.locallyIntegrable hg
  apply contDiffOn_univ.mp
  convert hconv using 1
  · ext z
    rfl
  · simp

/-- The joint Fréchet derivative of a time convolution is the convolution of the profile derivative. -/
theorem fderiv_timeConvolution_apply {n : ℕ}
    {v : PParabolic.Space n × ℝ → ℝ}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) {a c : ℝ}
    (hsupp : ∀ x t, t ∉ Icc a c → v (x,t) = 0)
    {κ : ℝ → ℝ} (hκ : Continuous κ) (hcκ : HasCompactSupport κ)
    (z w : PParabolic.Space n × ℝ) :
    fderiv ℝ (fun q : PParabolic.Space n × ℝ =>
      ∫ s, κ s * v (q.1,q.2-s)) z w =
      ∫ s, κ s * fderiv ℝ v (z.1,z.2-s) w := by
  let g : PParabolic.Space n → ℝ → ℝ := fun x t => v (x,t)
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) ↿g (univ ×ˢ univ) := by
    convert hv.contDiffOn using 1
    ext q
    rfl
  have hgcont : ContDiff ℝ (⊤ : ℕ∞) ↿g := by
    convert hv using 1
    ext q
    rfl
  have hκI : Integrable κ (volume : Measure ℝ) :=
    hκ.integrable_of_hasCompactSupport hcκ
  have hparam := hasFDerivAt_convolution_right_with_param
    (L := ContinuousLinearMap.lsmul ℝ ℝ) (f := κ) (g := g)
    (s := univ) (k := Icc a c) isOpen_univ isCompact_Icc
    (by intro x t _ ht; exact hsupp x t ht) hκI.locallyIntegrable
    (hg.of_le (by norm_num)) z
    (mem_univ _)
  have hfd := hparam.fderiv
  have hfdw := congrArg (fun A : (PParabolic.Space n × ℝ) →L[ℝ] ℝ => A w) hfd
  let g' : ℝ → (PParabolic.Space n × ℝ) →L[ℝ] ℝ :=
    fun s => fderiv ℝ ↿g (z.1,s)
  have hg'cont : Continuous g' := by
    exact (hgcont.continuous_fderiv (by norm_num)).comp
      (continuous_const.prodMk continuous_id)
  have hg'zero (s : ℝ) (hs : s ∉ Icc a c) : g' s = 0 := by
    have hopen : IsOpen ((univ : Set (PParabolic.Space n)) ×ˢ (Icc a c)ᶜ) :=
      isOpen_univ.prod isClosed_Icc.isOpen_compl
    have hlocal : ↿g =ᶠ[𝓝 (z.1,s)] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds ⟨mem_univ _, hs⟩] with q hq
      exact hsupp q.1 q.2 hq.2
    exact (hasFDerivAt_zero_of_eventually_const 0 hlocal).fderiv
  have hg'cpt : HasCompactSupport g' := by
    apply HasCompactSupport.intro (K := Icc a c) isCompact_Icc
    intro s hs
    exact hg'zero s hs
  have hconvApply := convolution_precompR_apply
    (L := ContinuousLinearMap.lsmul ℝ ℝ) (f := κ) (g := g')
    hκI.locallyIntegrable hg'cpt hg'cont z.2 w
  have hfdEq := hfdw
  rw [hconvApply] at hfdEq
  have hfunc : (fun q : PParabolic.Space n × ℝ =>
      ∫ s, κ s * v (q.1,q.2-s)) = fun q =>
      (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g q.1) q.2 := by
    funext q
    rfl
  rw [← hfunc] at hfdEq
  exact hfdEq

/-- The support of a time convolution lies in the original spatial support and the time interval enlarged by the kernel radius. -/
theorem tsupport_timeConvolution_subset {n : ℕ}
    {D : Set (PParabolic.Space n)} {v : PParabolic.Space n × ℝ → ℝ}
    (hvc : HasCompactSupport v)
    {a b r : ℝ}
    (hvsupp : tsupport v ⊆ D ×ˢ Icc a b)
    {κ : ℝ → ℝ}
    (hκsupp : tsupport κ ⊆ Icc (-r) r) :
    let ψ : PParabolic.Space n × ℝ → ℝ := fun z =>
      ∫ s, κ s * v (z.1,z.2-s)
    HasCompactSupport ψ ∧
      tsupport ψ ⊆ (Prod.fst '' tsupport v) ×ˢ Icc (a-r) (b+r) := by
  dsimp only
  let ψ : PParabolic.Space n × ℝ → ℝ := fun z =>
    ∫ s, κ s * v (z.1,z.2-s)
  change HasCompactSupport ψ ∧
    tsupport ψ ⊆ (Prod.fst '' tsupport v) ×ˢ Icc (a-r) (b+r)
  let K : Set (PParabolic.Space n) := Prod.fst '' tsupport v
  have hKc : IsCompact K := (hvc.isCompact).image continuous_fst
  have hKD : K ⊆ D := by
    rintro x ⟨z,hz,rfl⟩
    exact (hvsupp hz).1
  let B : Set (PParabolic.Space n × ℝ) := K ×ˢ Icc (a-r) (b+r)
  have hBc : IsCompact B := hKc.prod isCompact_Icc
  have hBclosed : IsClosed B := hBc.isClosed
  have hzero (z : PParabolic.Space n × ℝ) (hz : z ∉ B) :
      (∫ s, κ s * v (z.1,z.2-s)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [] with s
    by_cases hκs : κ s = 0
    · simp [hκs]
    · by_cases hvs : v (z.1,z.2-s) = 0
      · simp [hvs]
      · exfalso
        have hsK : (z.1,z.2-s) ∈ tsupport v :=
          subset_closure (by simpa using hvs)
        have hxK : z.1 ∈ K := ⟨(z.1,z.2-s),hsK,rfl⟩
        have hsκ : s ∈ tsupport κ := subset_closure (by simpa using hκs)
        have htV := (hvsupp hsK).2
        have htκ := hκsupp hsκ
        have htime : z.2 ∈ Icc (a-r) (b+r) := by
          constructor <;> linarith [htV.1, htV.2, htκ.1, htκ.2]
        exact hz ⟨hxK,htime⟩
  have hψzero : ∀ z, z ∉ B → (∫ s, κ s * v (z.1,z.2-s)) = 0 :=
    fun z hz => hzero z hz
  have hcψ : HasCompactSupport ψ := by
    apply HasCompactSupport.intro (K := B) hBc
    intro z hz
    exact hψzero z hz
  have hsuppψ : support ψ ⊆ B := by
    intro z hz
    by_contra hnot
    exact hz (hψzero z hnot)
  have htsuppψ : tsupport ψ ⊆ B := closure_minimal hsuppψ hBclosed
  exact ⟨hcψ, by simpa [K, B] using htsuppψ⟩

/-- Integration by parts transfers a derivative from a compactly supported time kernel to the profile. -/
theorem integral_deriv_kernel_mul_eq_integral_kernel_mul_timeDerivative {n : ℕ}
    {D : Set (PParabolic.Space n)} {F L : PParabolic.Space n × ℝ → ℝ}
    (hFcont : ContinuousOn F (D ×ˢ univ))
    (hLcont : ContinuousOn L (D ×ˢ univ))
    (hderiv : ∀ x ∈ D, ∀ t,
      HasDerivAt (fun r => F (x,r)) (L (x,t)) t)
    {a b : ℝ}
    (hsupport : ∀ x ∈ D, ∀ t, t ∉ Icc a b → F (x,t) = 0 ∧ L (x,t) = 0)
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ)
    (hcκ : HasCompactSupport κ) (x : PParabolic.Space n) (hx : x ∈ D) (t : ℝ) :
    (∫ s, deriv κ s * F (x,t-s)) = ∫ s, κ s * L (x,t-s) := by
  let v : ℝ → ℝ := fun s => F (x,t-s)
  let v' : ℝ → ℝ := fun s => -L (x,t-s)
  have hline : Continuous (fun s : ℝ => (x,t-s)) :=
    continuous_const.prodMk (continuous_const.sub continuous_id)
  have hvcont : Continuous v := by
    exact hFcont.comp_continuous hline fun s => ⟨hx, mem_univ _⟩
  have hv'cont : Continuous v' := by
    exact continuous_neg.comp (hLcont.comp_continuous hline fun s => ⟨hx, mem_univ _⟩)
  have hvsupp : HasCompactSupport v := by
    apply HasCompactSupport.intro (K := Icc (t-b) (t-a)) isCompact_Icc
    intro s hs
    exact notMem_support.mp (fun hmem => hs (by
      have hnz : F (x,t-s) ≠ 0 := by simpa [v] using hmem
      have ht : t-s ∈ Icc a b := by
        by_contra hnot
        exact hnz (hsupport x hx (t-s) hnot).1
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩))
  have hv'supp : HasCompactSupport v' := by
    apply HasCompactSupport.intro (K := Icc (t-b) (t-a)) isCompact_Icc
    intro s hs
    exact notMem_support.mp (fun hmem => hs (by
      have hnz : L (x,t-s) ≠ 0 := by simpa [v'] using hmem
      have ht : t-s ∈ Icc a b := by
        by_contra hnot
        exact hnz (hsupport x hx (t-s) hnot).2
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩))
  have hv'deriv (s : ℝ) : HasDerivAt v (v' s) s := by
    simpa [v, v'] using (hderiv x hx (t-s)).comp_const_sub t s
  have hkderiv (s : ℝ) : HasDerivAt κ (deriv κ s) s :=
    (hκ.differentiable (by simp)).differentiableAt.hasDerivAt
  have hκ'cont : Continuous (deriv κ) := hκ.continuous_deriv (by norm_num)
  have hκ'supp : HasCompactSupport (deriv κ) := hcκ.deriv
  have h1 : Integrable (fun s => κ s * v' s) volume :=
    (hκ.continuous.mul hv'cont).integrable_of_hasCompactSupport hcκ.mul_right
  have h2 : Integrable (fun s => deriv κ s * v s) volume :=
    (hκ'cont.mul hvcont).integrable_of_hasCompactSupport hκ'supp.mul_right
  have h3 : Integrable (fun s => κ s * v s) volume :=
    (hκ.continuous.mul hvcont).integrable_of_hasCompactSupport hcκ.mul_right
  have hparts := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := κ) (u' := deriv κ) (v := v) (v' := v')
    (fun s _ => hkderiv s) (fun s _ => hv'deriv s) h1 h2 h3
  have hsign : (∫ s, κ s * L (x,t-s)) = ∫ s, deriv κ s * v s := by
    have hneg := congrArg Neg.neg hparts
    simpa [v', mul_neg, integral_neg] using hneg
  simpa [v] using hsign.symm

/-- The product of the profile with its convolution by the derivative of the even time kernel is integrable on the restricted spatial product, and its integral there is zero. -/
theorem integral_mul_deriv_timeKernelConvolution_eq_zero {n : ℕ}
    (D : Set (Space n)) (a : ℝ) (ha : 0 ≤ a)
    (f : Space n × ℝ → ℝ)
    (hf : Integrable f ((volume.restrict D).prod volume))
    (hbound : ∀ᵐ z ∂((volume.restrict D).prod volume), |f z| ≤ a)
    (e : {r : ℝ // 0 < r}) :
    Integrable
      (fun z : Space n × ℝ => f z *
        PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel e)) f z)
      ((volume.restrict D).prod volume) ∧
    (∫ z : Space n × ℝ, f z *
      PParabolic.FunctionSpaces.Evolution.timeKernelConvolution (deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel e)) f z
      ∂((volume.restrict D).prod volume)) = 0 := by
  let κ := deriv (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel e)
  let μQ : Measure (Space n × ℝ) := (volume.restrict D).prod volume
  let μ3 : Measure ((Space n × ℝ) × ℝ) := μQ.prod volume
  let F : (Space n × ℝ) × ℝ → ℝ := fun q =>
    f (q.1.1, q.1.2 - q.2) * (f q.1 * κ q.2)
  have hκcont : Continuous κ :=
    (PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel e).continuous_deriv
      (by norm_num)
  have hκsupp : HasCompactSupport κ :=
    (PParabolic.FunctionSpaces.Internal.Evolution.hasCompactSupport_timeKernel e).deriv
  have hκint : Integrable κ volume := hκcont.integrable_of_hasCompactSupport hκsupp
  have htriple := PParabolic.Analysis.integrable_mul_shift_mul_kernel D a ha f hf hbound κ hκint
  have hF : Integrable F μ3 := by
    simpa only [F, μ3, μQ, κ] using htriple.1
  have hFconv : Integrable (fun z : Space n × ℝ =>
      ∫ s : ℝ, F (z, s)) μQ := hF.integral_prod_left
  have hFconvEq (z : Space n × ℝ) :
      (∫ s : ℝ, F (z, s)) =
        f z * PParabolic.FunctionSpaces.Evolution.timeKernelConvolution κ f z := by
    dsimp [F, PParabolic.FunctionSpaces.Evolution.timeKernelConvolution]
    calc
      _ = ∫ s : ℝ, f z * (κ s * f (z.1, z.2 - s)) := by
        apply integral_congr_ae
        exact ae_of_all _ fun s => by ring
      _ = _ := integral_const_mul _ _
  have hpairInt : Integrable (fun z : Space n × ℝ =>
      f z * PParabolic.FunctionSpaces.Evolution.timeKernelConvolution κ f z) μQ := by
    exact hFconv.congr (ae_of_all _ hFconvEq)
  have hpairEq :
      (∫ z : Space n × ℝ,
        f z * PParabolic.FunctionSpaces.Evolution.timeKernelConvolution κ f z ∂μQ) =
      ∫ q : (Space n × ℝ) × ℝ, F q ∂μ3 := by
    calc
      _ = ∫ z : Space n × ℝ, ∫ s : ℝ, F (z, s) ∂volume ∂μQ := by
        apply integral_congr_ae
        exact ae_of_all _ fun z => (hFconvEq z).symm
      _ = ∫ q : (Space n × ℝ) × ℝ, F q ∂μ3 := by
        symm
        exact integral_prod F hF
  have heven (t : ℝ) :
      PParabolic.FunctionSpaces.Internal.Evolution.timeKernel e (-t) =
        PParabolic.FunctionSpaces.Internal.Evolution.timeKernel e t :=
    PParabolic.FunctionSpaces.Evolution.even_timeKernel e t
  have hodd (t : ℝ) : κ (-t) = -κ t :=
    PParabolic.Capacity.Internal.Necessity.even_kernel_deriv_neg
      (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel e)
      ((PParabolic.FunctionSpaces.Internal.Evolution.contDiff_timeKernel e).differentiable
        (by simp)) heven t
  let σ : ((Space n × ℝ) × ℝ) ≃ᵐ ((Space n × ℝ) × ℝ) := {
    toFun := fun q => ((q.1.1, q.1.2 - q.2), -q.2)
    invFun := fun q => ((q.1.1, q.1.2 - q.2), -q.2)
    left_inv := by
      rintro ⟨⟨x, t⟩, s⟩
      ext <;> simp
    right_inv := by
      rintro ⟨⟨x, t⟩, s⟩
      ext <;> simp
    measurable_toFun := by
      change Measurable (fun q : (Space n × ℝ) × ℝ =>
        ((q.1.1, q.1.2 - q.2), -q.2))
      fun_prop
    measurable_invFun := by
      change Measurable (fun q : (Space n × ℝ) × ℝ =>
        ((q.1.1, q.1.2 - q.2), -q.2))
      fun_prop
  }
  have hshear :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.measurePreserving_joint_time_sub
      (volume.restrict D) volume
  have hneg :=
    (MeasurePreserving.id μQ).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hσ : MeasurePreserving (fun q => σ q) μ3 μ3 := by
    change MeasurePreserving
      (fun q : (Space n × ℝ) × ℝ => ((q.1.1, q.1.2 - q.2), -q.2)) μ3 μ3
    exact hneg.comp hshear
  have hanti (q : (Space n × ℝ) × ℝ) : F (σ q) = -F q := by
    rcases q with ⟨⟨x, t⟩, s⟩
    dsimp [F, σ]
    have ht : t - s - -s = t := by ring
    rw [ht, hodd s]
    ring
  have hchange := hσ.integral_comp σ.measurableEmbedding F
  have hantiInt :
      (∫ q : (Space n × ℝ) × ℝ, F (σ q) ∂μ3) =
        -(∫ q : (Space n × ℝ) × ℝ, F q ∂μ3) := by
    calc
      _ = ∫ q : (Space n × ℝ) × ℝ, -F q ∂μ3 := by
        apply integral_congr_ae
        exact ae_of_all _ hanti
      _ = _ := by rw [integral_neg]
  have hzero : (∫ q : (Space n × ℝ) × ℝ, F q ∂μ3) = 0 := by
    linarith [hchange, hantiInt]
  refine ⟨?_, ?_⟩
  · simpa only [PParabolic.FunctionSpaces.Evolution.timeKernelConvolution, μQ, κ] using hpairInt
  · rw [hpairEq, hzero]

end PParabolic.FunctionSpaces.Evolution
