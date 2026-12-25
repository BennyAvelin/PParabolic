/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Exponent
public import PParabolic.Analysis.SmoothCompactCutoff
public import PParabolic.FunctionSpaces.Sobolev.WeakGradient
public import Mathlib.Algebra.MvPolynomial.Eval
import PParabolic.FunctionSpaces.ParabolicSobolev.Data.SmoothCutoff
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity


/-! Smooth cutoff products of space-time polynomials have the source bounds. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace Wiener.Resolutivity

private theorem contDiff_spaceTime_mv_eval {n : ℕ} (P : MvPolynomial (Fin n ⊕ Unit) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : PParabolic.Space n × ℝ =>
      MvPolynomial.eval (Sum.elim z.1 (fun _ => z.2)) P) := by
  have hcoord : ∀ i : Fin n ⊕ Unit, ContDiff ℝ (⊤ : ℕ∞)
      (fun z : PParabolic.Space n × ℝ => Sum.elim z.1 (fun _ => z.2) i) := by
    intro i
    rcases i with j | ⟨⟩
    · exact (contDiff_apply ℝ (fun _ : Fin n => ℝ) j).comp contDiff_fst
    · exact contDiff_snd
  induction P using MvPolynomial.induction_on with
  | C a =>
      simpa only [MvPolynomial.eval_C] using
        (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : PParabolic.Space n × ℝ => a))
  | add P Q hP hQ =>
      simpa only [MvPolynomial.eval_add] using hP.add hQ
  | mul_X P i hP =>
      simpa only [MvPolynomial.eval_mul, MvPolynomial.eval_X] using hP.mul (hcoord i)

private theorem exists_spatial_cutoff_product_data
    {n : ℕ} (x : PParabolic.Space n) (r : ℝ)
    (P : MvPolynomial (Fin n ⊕ Unit) ℝ) :
    ∃ χ : PParabolic.Space n → ℝ, ∃ G : PParabolic.Space n × ℝ → ℝ, ∃ K : Set (PParabolic.Space n),
      ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      ContDiff ℝ (⊤ : ℕ∞) G ∧
      (∀ z, G z = χ z.1 * MvPolynomial.eval (Sum.elim z.1 (fun _ => z.2)) P) ∧
      IsCompact K ∧ K = tsupport χ ∧
      (∀ t y, y ∉ K → G (y,t) = 0) ∧
      (∀ᶠ y in 𝓝ˢ (closure ({y : PParabolic.Space n | PParabolic.spatialLength (y - x) < r})), χ y = 1) := by
  obtain ⟨χ,hχ,hχc,hχone⟩ :=
    PParabolic.FunctionSpaces.Internal.exists_smooth_cutoff_near_ball_closure x r
  let Pfun : PParabolic.Space n × ℝ → ℝ := fun z =>
    MvPolynomial.eval (Sum.elim z.1 (fun _ => z.2)) P
  let G : PParabolic.Space n × ℝ → ℝ := fun z => χ z.1 * Pfun z
  have hP : ContDiff ℝ (⊤ : ℕ∞) Pfun := by
    dsimp [Pfun]
    exact contDiff_spaceTime_mv_eval P
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := by
    dsimp [G]
    exact (hχ.comp contDiff_fst).mul hP
  have hK : IsCompact (tsupport χ) := hχc.isCompact
  have hGzero (t : ℝ) (y : PParabolic.Space n) (hy : y ∉ tsupport χ) : G (y,t) = 0 := by
    have hχzero : χ y = 0 := image_eq_zero_of_notMem_tsupport (f := χ) hy
    simp [G, hχzero]
  refine ⟨χ,G,tsupport χ,hχ,hχc,hG,?_,hK,rfl,hGzero,?_⟩
  · intro z
    rfl
  · exact hχone

private theorem cutoff_product_uniform_derivative_bounds
    {n : ℕ} {G : PParabolic.Space n × ℝ → ℝ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G) :
    ∃ C₀ C₁ C₂ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ z, ‖G z‖ ≤ C₀) ∧
      (∀ z, ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ G z (PParabolic.FunctionSpaces.Internal.basisVec i, 0))‖ ≤ C₁) ∧
      (∀ z, ‖fderiv ℝ G z (0, 1)‖ ≤ C₂) := by
  let dspace : (Fin n) → PParabolic.Space n × ℝ → ℝ := fun i z => fderiv ℝ G z (PParabolic.FunctionSpaces.Internal.basisVec i, 0)
  let dtime : PParabolic.Space n × ℝ → ℝ := fun z => fderiv ℝ G z (0, 1)
  have hdspace_cont (i : Fin n) : Continuous (dspace i) := by
    dsimp [dspace]
    exact (hG.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdtime_cont : Continuous dtime := by
    dsimp [dtime]
    exact (hG.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hgrad_cont : Continuous (fun z => PParabolic.HilbertVec.ofVec (fun i => dspace i z)) := by
    apply (PParabolic.HilbertVec.ofVecL n).continuous.comp
    apply continuous_pi
    intro i
    exact hdspace_cont i
  have hgrad_comp : HasCompactSupport (fun z => PParabolic.HilbertVec.ofVec (fun i => dspace i z)) := by
    let Kgrad : Set (PParabolic.Space n × ℝ) := ⋃ i : Fin n, tsupport (dspace i)
    have hcompact (i : Fin n) : IsCompact (tsupport (dspace i)) :=
      (HasCompactSupport.fderiv_apply ℝ hGc (PParabolic.FunctionSpaces.Internal.basisVec i, 0)).isCompact
    have hKgrad : IsCompact Kgrad := isCompact_iUnion hcompact
    apply HasCompactSupport.intro hKgrad
    intro z hz
    apply PiLp.ext
    intro i
    change dspace i z = 0
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    exact hz (Set.mem_iUnion.mpr ⟨i,hmem⟩)
  obtain ⟨B₀,hB₀⟩ := hG.continuous.norm.bddAbove_range_of_hasCompactSupport hGc.norm
  let C₀ := max B₀ 0
  have hC₀ : 0 ≤ C₀ ∧ ∀ z, ‖G z‖ ≤ C₀ :=
    ⟨le_max_right _ _, fun z => (hB₀ (Set.mem_range_self z)).trans (le_max_left _ _)⟩
  obtain ⟨B₁,hB₁⟩ :=
    hgrad_cont.norm.bddAbove_range_of_hasCompactSupport hgrad_comp.norm
  let C₁ := max B₁ 0
  have hC₁ : 0 ≤ C₁ ∧ ∀ z, ‖PParabolic.HilbertVec.ofVec (fun i => dspace i z)‖ ≤ C₁ :=
    ⟨le_max_right _ _, fun z => (hB₁ (Set.mem_range_self z)).trans (le_max_left _ _)⟩
  have hdtcompact : HasCompactSupport dtime := hGc.fderiv_apply ℝ (0,1)
  obtain ⟨B₂,hB₂⟩ := hdtime_cont.norm.bddAbove_range_of_hasCompactSupport hdtcompact.norm
  let C₂ := max B₂ 0
  have hC₂ : 0 ≤ C₂ ∧ ∀ z, ‖dtime z‖ ≤ C₂ :=
    ⟨le_max_right _ _, fun z => (hB₂ (Set.mem_range_self z)).trans (le_max_left _ _)⟩
  refine ⟨C₀,C₁,C₂,hC₀.1,hC₁.1,hC₂.1,hC₀.2,?_,?_⟩
  · intro z
    simpa only [dspace] using hC₁.2 z
  · intro z
    simpa only [dtime] using hC₂.2 z

private theorem spatial_gradient_continuous
    {n : ℕ} {G : PParabolic.Space n × ℝ → ℝ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
    Continuous (fun z => PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ G z (PParabolic.FunctionSpaces.Internal.basisVec i, 0))) := by
  apply (PParabolic.HilbertVec.ofVecL n).continuous.comp
  apply continuous_pi
  intro i
  exact (hG.continuous_fderiv (by norm_num)).clm_apply continuous_const

private theorem spatial_gradient_compact_support
    {n : ℕ} {G : PParabolic.Space n × ℝ → ℝ}
    (hGc : HasCompactSupport G) :
    HasCompactSupport (fun z => PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ G z (PParabolic.FunctionSpaces.Internal.basisVec i, 0))) := by
  let dspace : (Fin n) → PParabolic.Space n × ℝ → ℝ := fun i z => fderiv ℝ G z (PParabolic.FunctionSpaces.Internal.basisVec i, 0)
  let Kgrad : Set (PParabolic.Space n × ℝ) := ⋃ i : Fin n, tsupport (dspace i)
  have hcompact (i : Fin n) : IsCompact (tsupport (dspace i)) :=
    (HasCompactSupport.fderiv_apply ℝ hGc (PParabolic.FunctionSpaces.Internal.basisVec i, 0)).isCompact
  have hKgrad : IsCompact Kgrad := isCompact_iUnion hcompact
  apply HasCompactSupport.intro hKgrad
  intro z hz
  apply PiLp.ext
  intro i
  change dspace i z = 0
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  exact hz (Set.mem_iUnion.mpr ⟨i,hmem⟩)

private theorem spatial_gradient_section_continuous
    {n : ℕ} {G : PParabolic.Space n × ℝ → ℝ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (t : ℝ) :
    Continuous (fun y : PParabolic.Space n =>
      PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ G (y,t) (PParabolic.FunctionSpaces.Internal.basisVec i, 0))) := by
  apply (PParabolic.HilbertVec.ofVecL n).continuous.comp
  apply continuous_pi
  intro i
  exact ((hG.continuous_fderiv (by norm_num)).clm_apply continuous_const).comp
    (continuous_id.prodMk continuous_const)

private theorem spatial_gradient_section_compact
    {n : ℕ} {G : PParabolic.Space n × ℝ → ℝ}
    (hGc : HasCompactSupport G) (t : ℝ) :
    HasCompactSupport (fun y : PParabolic.Space n =>
      PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ G (y,t) (PParabolic.FunctionSpaces.Internal.basisVec i, 0))) := by
  let grad : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ G z (PParabolic.FunctionSpaces.Internal.basisVec i, 0))
  have hgradc : HasCompactSupport grad := spatial_gradient_compact_support hGc
  let Kx : Set (PParabolic.Space n) := Prod.fst '' tsupport grad
  have hKx : IsCompact Kx := hgradc.isCompact.image continuous_fst
  apply HasCompactSupport.intro hKx
  intro y hy
  have hnot : (y,t) ∉ tsupport grad := by
    intro hmem
    exact hy ⟨(y,t),hmem,rfl⟩
  exact image_eq_zero_of_notMem_tsupport (f := grad) hnot

private theorem spatial_gradient_zero_of_vanishes_off
    {n : ℕ} {G : PParabolic.Space n × ℝ → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    {K : Set (PParabolic.Space n)} (hK : IsCompact K)
    (hzero : ∀ t y, y ∉ K → G (y,t) = 0)
    (t : ℝ) {y : PParabolic.Space n} (hy : y ∉ K) :
    PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ G (y,t) (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) = 0 := by
  have hopen : IsOpen (Kᶜ) := hK.isClosed.isOpen_compl
  have hlocal : ∀ᶠ z in 𝓝 (y,t), G z = 0 := by
    have hpre : IsOpen ((Prod.fst : PParabolic.Space n × ℝ → PParabolic.Space n) ⁻¹' Kᶜ) :=
      hopen.preimage continuous_fst
    have hmem : (y,t) ∈ (Prod.fst : PParabolic.Space n × ℝ → PParabolic.Space n) ⁻¹' Kᶜ := hy
    filter_upwards [hpre.eventually_mem hmem] with z hz
    exact hzero z.2 z.1 hz
  have hconst : HasFDerivAt (fun _ : PParabolic.Space n × ℝ => (0 : ℝ))
      (0 : (PParabolic.Space n × ℝ) →L[ℝ] ℝ) (y,t) := hasFDerivAt_const 0 (y,t)
  have hconstG : HasFDerivAt G (0 : (PParabolic.Space n × ℝ) →L[ℝ] ℝ) (y,t) :=
    hconst.congr_of_eventuallyEq hlocal
  have hGderiv : HasFDerivAt G (fderiv ℝ G (y,t)) (y,t) :=
    (hG.differentiable (by norm_num)).differentiableAt.hasFDerivAt
  have hD : fderiv ℝ G (y,t) = 0 := hGderiv.unique hconstG
  apply PiLp.ext
  intro i
  simpa using congrArg (fun D : (PParabolic.Space n × ℝ) →L[ℝ] ℝ => D (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) hD

private theorem spatial_gradient_power_integrable
    {n : ℕ} (p : PParabolic.Exponent) {G : PParabolic.Space n × ℝ → ℝ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G) (t : ℝ) :
    Integrable (fun y : PParabolic.Space n =>
      ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ G (y,t) (PParabolic.FunctionSpaces.Internal.basisVec i, 0))‖ ^ p.val) volume := by
  have hcont := (spatial_gradient_section_continuous hG t).norm.rpow_const
    (fun _ => Or.inr p.pos.le)
  have hzero : (fun v : PParabolic.HilbertVec n => ‖v‖ ^ p.val) 0 = 0 := by
    simp [p.pos.ne']
  have hcompact := (spatial_gradient_section_compact hGc t).comp_left
    (g := fun v : PParabolic.HilbertVec n => ‖v‖ ^ p.val) hzero
  exact hcont.integrable_of_hasCompactSupport hcompact

private theorem spatial_gradient_integral_bound
    {n : ℕ} (p : PParabolic.Exponent) {G : PParabolic.Space n × ℝ → ℝ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
    {K : Set (PParabolic.Space n)} (hK : IsCompact K)
    (hzero : ∀ t y, y ∉ K →
      PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ G (y,t) (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) = 0)
    {C₁ : ℝ}
    (hgrad : ∀ z, ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ G z (PParabolic.FunctionSpaces.Internal.basisVec i, 0))‖ ≤ C₁)
    (t : ℝ) :
    ∫ y, ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ G (y,t) (PParabolic.FunctionSpaces.Internal.basisVec i, 0))‖ ^ p.val
      ∂volume ≤
      (volume.restrict K).real Set.univ * C₁ ^ p.val := by
  let grad : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ G z (PParabolic.FunctionSpaces.Internal.basisVec i, 0))
  let f : PParabolic.Space n → ℝ := fun y => ‖grad (y,t)‖ ^ p.val
  have hfzero : ∀ y ∉ K, f y = 0 := by
    intro y hy
    simp [f,grad,hzero t y hy,p.pos.ne']
  have hfrestrict : Integrable f (volume.restrict K) :=
    (spatial_gradient_power_integrable p hG hGc t).restrict
  have hfinite : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hK.measure_lt_top⟩
  have hconst : Integrable (fun _ : PParabolic.Space n => C₁ ^ p.val) (volume.restrict K) :=
    (integrable_const_iff).2 (Or.inr hfinite)
  have hpoint : f ≤ᵐ[volume.restrict K] (fun _ => C₁ ^ p.val) := by
    filter_upwards with y
    dsimp [f,grad]
    exact Real.rpow_le_rpow (norm_nonneg _) (hgrad (y,t)) p.pos.le
  have hmono := integral_mono_ae hfrestrict hconst hpoint
  calc
    ∫ y, f y ∂volume = ∫ y in K, f y ∂volume :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hfzero).symm
    _ ≤ ∫ y in K, C₁ ^ p.val ∂volume := by
      exact hmono
    _ = C₁ ^ p.val * (volume.restrict K).real Set.univ := by
      rw [MeasureTheory.integral_const]
      simp only [smul_eq_mul, mul_comm]
    _ = _ := by ring

private theorem cutoff_product_gradient_energy_bound
    {n : ℕ} (p : PParabolic.Exponent) {G : PParabolic.Space n × ℝ → ℝ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
    {K : Set (PParabolic.Space n)} (hK : IsCompact K)
    (hvanish : ∀ t y, y ∉ K → G (y,t) = 0)
    {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hgrad : ∀ z, ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ G z (PParabolic.FunctionSpaces.Internal.basisVec i, 0))‖ ≤ C₁) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ C₃ = (volume.restrict K).real Set.univ * C₁ ^ p.val ∧
      ∀ t, ∫ y, ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ G (y,t) (PParabolic.FunctionSpaces.Internal.basisVec i, 0))‖ ^ p.val
        ∂volume ≤ C₃ := by
  let C₃ := (volume.restrict K).real Set.univ * C₁ ^ p.val
  have hC₃ : 0 ≤ C₃ := by
    apply mul_nonneg
    · exact measureReal_nonneg
    · exact Real.rpow_nonneg hC₁ _
  have hgradzero : ∀ t y, y ∉ K →
      PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ G (y,t) (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) = 0 := by
    intro t y hy
    exact spatial_gradient_zero_of_vanishes_off hG hK hvanish t hy
  refine ⟨C₃,hC₃,rfl,?_⟩
  intro t
  simpa only [C₃] using spatial_gradient_integral_bound p hG hGc hK hgradzero hgrad t

/-- A spatial cutoff times the actual space-time polynomial, with the bounds
needed in the source cutoff step on the fixed source time interval. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Resolutivity.exists_spaceTime_polynomial_cutoff_bounds
    {n : ℕ} (p : PParabolic.Exponent) (_hn : 1 ≤ n) (x : PParabolic.Space n) (r T : ℝ)
    (_hT : 0 < T) (P : MvPolynomial (Fin n ⊕ Unit) ℝ) :
    ∃ χ : PParabolic.Space n → ℝ, ∃ G : PParabolic.Space n × ℝ → ℝ, ∃ K : Set (PParabolic.Space n),
      ∃ C₀ C₁ C₂ C₃ : ℝ,
        ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
        (∀ᶠ y in 𝓝ˢ (closure ({y : PParabolic.Space n | PParabolic.spatialLength (y - x) < r})), χ y = 1) ∧
        ContDiff ℝ (⊤ : ℕ∞) G ∧
        (∀ z, G z = χ z.1 * MvPolynomial.eval (Sum.elim z.1 (fun _ => z.2)) P) ∧
        (∀ᶠ z in 𝓝ˢ (closure ({y : PParabolic.Space n | PParabolic.spatialLength (y - x) < r}) ×ˢ Icc 0 T),
          G z = MvPolynomial.eval (Sum.elim z.1 (fun _ => z.2)) P) ∧
        IsCompact K ∧ K = tsupport χ ∧
        (∀ t y, y ∉ K → G (y,t) = 0) ∧
        (∀ z, z.2 ∈ Icc 0 T → ‖G z‖ ≤ C₀) ∧
        (∀ z, z.2 ∈ Icc 0 T →
          ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ G z (PParabolic.FunctionSpaces.Internal.basisVec i, 0))‖ ≤ C₁) ∧
        (∀ z, z.2 ∈ Icc 0 T → ‖fderiv ℝ G z (0, 1)‖ ≤ C₂) ∧
        (0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃) ∧
        (∀ t, t ∈ Icc 0 T →
          ∫ y, ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ G (y,t) (PParabolic.FunctionSpaces.Internal.basisVec i, 0))‖ ^ p.val
            ∂volume ≤ C₃) ∧
        (∀ t, t ∈ Icc 0 T →
          ∫ y, ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ G (y,t) (PParabolic.FunctionSpaces.Internal.basisVec i, 0))‖ ^ p.val
            ∂volume ≤ (volume.restrict K).real Set.univ * C₁ ^ p.val) := by
  obtain ⟨χ,G,K,hχ,hχc,hG,hprod,hK,hKts,hKzero,hχone⟩ :=
    Wiener.Resolutivity.exists_spatial_cutoff_product_data x r P
  obtain ⟨τ,hτ,hτc,_hτsupport,_hτ01,hτone⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff isCompact_Icc isOpen_univ (subset_univ (Icc (0 : ℝ) T))
  have hτpoint : ∀ t, t ∈ Icc (0 : ℝ) T → τ t = 1 := by
    intro t ht
    exact subset_of_mem_nhdsSet hτone ht
  let F : PParabolic.Space n × ℝ → ℝ := fun z => τ z.2 * G z
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := by
    dsimp [F]
    exact (hτ.comp contDiff_snd).mul hG
  have hFcompact : HasCompactSupport F := by
    let Kprod : Set (PParabolic.Space n × ℝ) := tsupport χ ×ˢ tsupport τ
    have hKprod : IsCompact Kprod := hχc.isCompact.prod hτc.isCompact
    apply HasCompactSupport.intro hKprod
    intro z hz
    by_cases hx : z.1 ∈ tsupport χ
    · by_cases ht : z.2 ∈ tsupport τ
      · exact False.elim (hz ⟨hx,ht⟩)
      · have hτzero : τ z.2 = 0 := image_eq_zero_of_notMem_tsupport (f := τ) ht
        simp [F,hτzero]
    · have hGzero : G z = 0 := by
        apply hKzero z.2 z.1
        simpa [hKts] using hx
      simp [F,hGzero]
  obtain ⟨C₀,C₁,C₂,hC₀,hC₁,hC₂,hFbound,hFgrad,hFtime⟩ :=
    Wiener.Resolutivity.cutoff_product_uniform_derivative_bounds hF hFcompact
  have hFvanish : ∀ t y, y ∉ K → F (y,t) = 0 := by
    intro t y hy
    simp [F,hKzero t y hy]
  obtain ⟨C₃,hC₃,hC₃eq,hFenergy⟩ :=
    Wiener.Resolutivity.cutoff_product_gradient_energy_bound p hF hFcompact hK hFvanish hC₁ hFgrad
  have hFnear (z : PParabolic.Space n × ℝ) (hz : z.2 ∈ Icc (0 : ℝ) T) :
      F =ᶠ[𝓝 z] G := by
    have hτlocal : ∀ᶠ s in 𝓝 z.2, τ s = 1 :=
      (eventually_nhdsSet_iff_forall.mp hτone) z.2 hz
    have hτlift : ∀ᶠ w in 𝓝 z, τ w.2 = 1 :=
      (continuous_snd.continuousAt.tendsto).eventually hτlocal
    filter_upwards [hτlift] with w hw
    simp [F,hw]
  have hFval (z : PParabolic.Space n × ℝ) (hz : z.2 ∈ Icc (0 : ℝ) T) : F z = G z := by
    simp [F,hτpoint z.2 hz]
  have hderiv (z : PParabolic.Space n × ℝ) (hz : z.2 ∈ Icc (0 : ℝ) T) :
      fderiv ℝ F z = fderiv ℝ G z := (hFnear z hz).fderiv_eq
  have hproductLocal (z : PParabolic.Space n × ℝ)
      (hz : z ∈ closure ({y : PParabolic.Space n | PParabolic.spatialLength (y - x) < r}) ×ˢ Icc (0 : ℝ) T) :
      G =ᶠ[𝓝 z] (fun w => MvPolynomial.eval (Sum.elim w.1 (fun _ => w.2)) P) := by
    have hχlocal : ∀ᶠ y in 𝓝 z.1, χ y = 1 :=
      (eventually_nhdsSet_iff_forall.mp hχone) z.1 hz.1
    have hχlift : ∀ᶠ w in 𝓝 z, χ w.1 = 1 :=
      (continuous_fst.continuousAt.tendsto).eventually hχlocal
    filter_upwards [hχlift] with w hw
    simp [hprod, hw]
  have hproductNear :
      ∀ᶠ z in 𝓝ˢ (closure ({y : PParabolic.Space n | PParabolic.spatialLength (y - x) < r}) ×ˢ Icc (0 : ℝ) T),
        G z = MvPolynomial.eval (Sum.elim z.1 (fun _ => z.2)) P :=
    (eventually_nhdsSet_iff_forall.mpr fun z hz => hproductLocal z hz)
  refine ⟨χ,G,K,C₀,C₁,C₂,C₃,hχ,hχc,hχone,hG,hprod,hproductNear,hK,hKts,hKzero,?_,?_,?_,
    ⟨hC₀,hC₁,hC₂,hC₃⟩,?_,?_⟩
  · intro z hz
    calc
      ‖G z‖ = ‖F z‖ := by rw [← hFval z hz]
      _ ≤ C₀ := hFbound z
  · intro z hz
    calc
      ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ G z (PParabolic.FunctionSpaces.Internal.basisVec i, 0))‖ =
          ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ F z (PParabolic.FunctionSpaces.Internal.basisVec i, 0))‖ := by
        congr 1
        exact congrArg (fun D => PParabolic.HilbertVec.ofVec (fun i => D (PParabolic.FunctionSpaces.Internal.basisVec i,0)))
          (hderiv z hz).symm
      _ ≤ C₁ := hFgrad z
  · intro z hz
    calc
      ‖fderiv ℝ G z (0,1)‖ = ‖fderiv ℝ F z (0,1)‖ := by
        congr 1
        exact congrArg (fun D => D (0,1)) (hderiv z hz).symm
      _ ≤ C₂ := hFtime z
  · intro t ht
    calc
      (∫ y, ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ G (y,t) (PParabolic.FunctionSpaces.Internal.basisVec i, 0))‖ ^ p.val ∂volume) =
          ∫ y, ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ F (y,t) (PParabolic.FunctionSpaces.Internal.basisVec i, 0))‖ ^ p.val ∂volume := by
        apply integral_congr_ae
        filter_upwards with y
        rw [← hderiv (y,t) ht]
      _ ≤ C₃ := hFenergy t
  · intro t ht
    calc
      (∫ y, ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ G (y,t) (PParabolic.FunctionSpaces.Internal.basisVec i, 0))‖ ^ p.val ∂volume) =
          ∫ y, ‖PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ F (y,t) (PParabolic.FunctionSpaces.Internal.basisVec i, 0))‖ ^ p.val ∂volume := by
        apply integral_congr_ae
        filter_upwards with y
        rw [← hderiv (y,t) ht]
      _ ≤ C₃ := hFenergy t
      _ = (volume.restrict K).real Set.univ * C₁ ^ p.val := hC₃eq

end Wiener.Resolutivity
