/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SurfaceMeasure
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
namespace Wiener
end Wiener
namespace Wiener.BoundaryTrace
end Wiener.BoundaryTrace

/-! Cutoff norm control and explicitly conditional finite trace assembly. -/
public section
open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators
namespace Wiener.BoundaryTrace

theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_supportedSmoothPair_mul_norm_bound {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (chi : PParabolic.Space n → ℝ)
    (hchi : ContDiff ℝ (⊤ : ℕ∞) chi) (hcchi : HasCompactSupport chi) :
    ∃ C : ℝ, 0 < C ∧ ∀ (phi : PParabolic.Space n → ℝ)
      (hphi : ContDiff ℝ (⊤ : ℕ∞) phi) (hcphi : HasCompactSupport phi),
      ‖PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D (chi * phi) (hchi.mul hphi) hcchi.mul_right‖ ≤
        C * ‖PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D phi hphi hcphi‖ := by
  have hgcont : Continuous (PParabolic.FunctionSpaces.smoothSpatialGradient chi) :=
    (PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_pi fun i =>
      (hchi.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hgc : HasCompactSupport (PParabolic.FunctionSpaces.smoothSpatialGradient chi) := by
    change HasCompactSupport ((fun L : PParabolic.Space n →L[ℝ] ℝ =>
      PParabolic.HilbertVec.ofVec (fun i => L (PParabolic.FunctionSpaces.Internal.basisVec i))) ∘ fderiv ℝ chi)
    apply (hcchi.fderiv (𝕜 := ℝ)).comp_left
    apply PiLp.ext
    intro i
    rfl
  obtain ⟨A, hA⟩ := hcchi.exists_bound_of_continuous hchi.continuous
  obtain ⟨B, hB⟩ := hgc.exists_bound_of_continuous hgcont
  let M : ℝ := max A 0 + max B 0 + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hAM : A ≤ M := by dsimp [M]; linarith only [le_max_left A 0, le_max_right B 0]
  have hBM : B ≤ M := by dsimp [M]; linarith only [le_max_left B 0, le_max_right A 0]
  refine ⟨3 * M, mul_pos (by norm_num) hM, ?_⟩
  intro phi hphi hcphi
  let u := PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D phi hphi hcphi
  let w := PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D (chi * phi) (hchi.mul hphi) hcchi.mul_right
  have hu : MemLp phi p.q (volume.restrict D) :=
    (hphi.continuous.memLp_of_hasCompactSupport hcphi).restrict D
  have hug := PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (D := D) hphi hcphi
  have hw : MemLp (chi * phi) p.q (volume.restrict D) :=
    ((hchi.mul hphi).continuous.memLp_of_hasCompactSupport hcchi.mul_right).restrict D
  have hwg := PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (D := D) (φ := chi * phi) (hchi.mul hphi) hcchi.mul_right
  have hv : ‖w.fst‖ ≤ M * ‖u.fst‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hw.coeFn_toLp, hu.coeFn_toLp] with x hx hy
    change ‖hw.toLp (chi * phi) x‖ ≤ M * ‖hu.toLp phi x‖
    rw [hx, hy, Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hA x).trans hAM) (norm_nonneg _)
  let v : Lp ℝ p.q (volume.restrict D) :=
    hug.norm.toLp (fun x => ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi x‖) + hu.norm.toLp (fun x => ‖phi x‖)
  have hgpoint (x : PParabolic.Space n) :
      ‖PParabolic.FunctionSpaces.smoothSpatialGradient (chi * phi) x‖ ≤
        M * (‖PParabolic.FunctionSpaces.smoothSpatialGradient phi x‖ + ‖phi x‖) := by
    have he : PParabolic.FunctionSpaces.smoothSpatialGradient (chi * phi) x =
        chi x • PParabolic.FunctionSpaces.smoothSpatialGradient phi x + phi x • PParabolic.FunctionSpaces.smoothSpatialGradient chi x := by
      apply PiLp.ext
      intro i
      simp only [PParabolic.FunctionSpaces.smoothSpatialGradient, PParabolic.HilbertVec.ofVec, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      rw [fderiv_mul (hchi.differentiable (by simp)).differentiableAt
        (hphi.differentiable (by simp)).differentiableAt]
      rfl
    rw [he]
    calc
      _ ≤ ‖chi x • PParabolic.FunctionSpaces.smoothSpatialGradient phi x‖ + ‖phi x • PParabolic.FunctionSpaces.smoothSpatialGradient chi x‖ :=
        norm_add_le _ _
      _ = ‖chi x‖ * ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi x‖ + ‖phi x‖ * ‖PParabolic.FunctionSpaces.smoothSpatialGradient chi x‖ := by
        rw [norm_smul, norm_smul]
      _ ≤ M * ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi x‖ + ‖phi x‖ * M :=
        add_le_add (mul_le_mul_of_nonneg_right ((hA x).trans hAM) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left ((hB x).trans hBM) (norm_nonneg _))
      _ = _ := by ring
  have hgrad : ‖w.snd‖ ≤ M * ‖v‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hwg.coeFn_toLp, Lp.coeFn_add
      (hug.norm.toLp (fun x => ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi x‖))
      (hu.norm.toLp (fun x => ‖phi x‖)), hug.norm.coeFn_toLp, hu.norm.coeFn_toLp] with x hx ha hb hd
    change ‖hwg.toLp (PParabolic.FunctionSpaces.smoothSpatialGradient (chi * phi)) x‖ ≤ M * ‖v x‖
    rw [hx]
    change ‖PParabolic.FunctionSpaces.smoothSpatialGradient (chi * phi) x‖ ≤
      M * ‖(hug.norm.toLp (fun x => ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi x‖) +
        hu.norm.toLp (fun x => ‖phi x‖)) x‖
    rw [ha, Pi.add_apply, hb, hd, Real.norm_of_nonneg (by positivity)]
    exact hgpoint x
  have hvnorm : ‖v‖ ≤ ‖u.snd‖ + ‖u.fst‖ := by
    calc
      _ ≤ ‖hug.norm.toLp (fun x => ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi x‖)‖ +
          ‖hu.norm.toLp (fun x => ‖phi x‖)‖ := norm_add_le _ _
      _ = _ := by
        change _ = ‖hug.toLp (PParabolic.FunctionSpaces.smoothSpatialGradient phi)‖ + ‖hu.toLp phi‖
        simp only [Lp.norm_toLp, eLpNorm_norm _ hug.aestronglyMeasurable, eLpNorm_norm _ hu.aestronglyMeasurable]
  have hwle : ‖w‖ ≤ ‖w.fst‖ + ‖w.snd‖ := by
    have he : w = WithLp.toLp p.q (w.fst, 0) + WithLp.toLp p.q (0, w.snd) := by
      rw [← WithLp.toLp_add]
      simp only [Prod.mk_add_mk, add_zero, zero_add]
      rfl
    calc
      ‖w‖ = ‖WithLp.toLp p.q (w.fst, 0) + WithLp.toLp p.q (0, w.snd)‖ := congrArg norm he
      _ ≤ ‖WithLp.toLp p.q (w.fst, 0)‖ + ‖WithLp.toLp p.q (0, w.snd)‖ := norm_add_le _ _
      _ = _ := by rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]
  have hf := WithLp.norm_fst_le _ u
  have hg := WithLp.norm_snd_le _ u
  calc
    ‖w‖ ≤ ‖w.fst‖ + ‖w.snd‖ := hwle
    _ ≤ M * ‖u.fst‖ + M * ‖v‖ := add_le_add hv hgrad
    _ ≤ M * ‖u.fst‖ + M * (‖u.snd‖ + ‖u.fst‖) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hvnorm hM.le)
    _ ≤ M * ‖u‖ + M * (‖u‖ + ‖u‖) :=
      add_le_add (mul_le_mul_of_nonneg_left hf hM.le)
        (mul_le_mul_of_nonneg_left (add_le_add hg hf) hM.le)
    _ = 3 * M * ‖u‖ := by ring

/-- INTERNAL conditional finite assembly; local estimates are proof obligations of the main theorem. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_boundary_trace_estimate_of_localized_estimates {n : ℕ}
    {ι : Type*} [Fintype ι] (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (chi : ι → PParabolic.Space n → ℝ)
    (hpart : ∀ x ∈ frontier D, ∑ i, chi i x = 1)
    (hlocal : ∀ i, ∃ C : ℝ, 0 < C ∧
      ∀ (phi : PParabolic.Space n → ℝ) (hphi : ContDiff ℝ (⊤ : ℕ∞) phi)
        (hcphi : HasCompactSupport phi),
        MemLp (fun ξ : PParabolic.HilbertVec n => chi i (PParabolic.HilbertVec.toVec ξ) *
          phi (PParabolic.HilbertVec.toVec ξ)) p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D) ∧
        (eLpNorm (fun ξ : PParabolic.HilbertVec n => chi i (PParabolic.HilbertVec.toVec ξ) *
          phi (PParabolic.HilbertVec.toVec ξ)) p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D)).toReal ≤
            C * ‖PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D phi hphi hcphi‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ (phi : PParabolic.Space n → ℝ)
      (hphi : ContDiff ℝ (⊤ : ℕ∞) phi) (hcphi : HasCompactSupport phi),
      MemLp (fun ξ : PParabolic.HilbertVec n => phi (PParabolic.HilbertVec.toVec ξ)) p.q
        (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D) ∧
      (eLpNorm (fun ξ : PParabolic.HilbertVec n => phi (PParabolic.HilbertVec.toVec ξ)) p.q
        (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D)).toReal ≤ C * ‖PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D phi hphi hcphi‖ := by
  classical
  choose C hCpos hC using hlocal
  refine ⟨1 + ∑ i, C i, ?_, ?_⟩
  · have hs : 0 ≤ ∑ i, C i := Finset.sum_nonneg (fun i _ => (hCpos i).le)
    linarith only [hs]
  · intro phi hphi hcphi
    let f : ι → PParabolic.HilbertVec n → ℝ := fun i ξ =>
      chi i (PParabolic.HilbertVec.toVec ξ) * phi (PParabolic.HilbertVec.toVec ξ)
    have hf (i : ι) : MemLp (f i) p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D) := (hC i phi hphi hcphi).1
    have hsum : MemLp (∑ i, f i) p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D) := by
      exact memLp_finsetSum' Finset.univ (fun i _ => hf i)
    have he : (∑ i, f i) =ᵐ[PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D]
        (fun ξ : PParabolic.HilbertVec n => phi (PParabolic.HilbertVec.toVec ξ)) := by
      filter_upwards [PParabolic.FunctionSpaces.Internal.BoundaryTrace.ae_mem_boundary D] with ξ hξ
      obtain ⟨x, hx, rfl⟩ := hξ
      simp only [Finset.sum_apply, f, PParabolic.HilbertVec.toVec_ofVec]
      rw [← Finset.sum_mul, hpart x hx, one_mul]
    have htrace : MemLp (fun ξ : PParabolic.HilbertVec n => phi (PParabolic.HilbertVec.toVec ξ)) p.q
        (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D) := hsum.ae_eq he
    refine ⟨htrace, ?_⟩
    have htri : (eLpNorm (∑ i, f i) p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D)).toReal ≤
        ∑ i, (eLpNorm (f i) p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D)).toReal := by
      have hfinite : (∑ i, eLpNorm (f i) p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D)) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr (fun i _ => (hf i).eLpNorm_ne_top)
      have h := ENNReal.toReal_mono hfinite
        (eLpNorm_sum_le (s := Finset.univ) (f := f) (show 1 ≤ p.q from Fact.out))
      rw [ENNReal.toReal_sum (fun i _ => (hf i).eLpNorm_ne_top)] at h
      exact h
    calc
      (eLpNorm (fun ξ : PParabolic.HilbertVec n => phi (PParabolic.HilbertVec.toVec ξ)) p.q
          (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D)).toReal =
          (eLpNorm (∑ i, f i) p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D)).toReal :=
        congrArg ENNReal.toReal (eLpNorm_congr_ae he.symm)
      _ ≤ ∑ i, (eLpNorm (f i) p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D)).toReal := htri
      _ ≤ ∑ i, C i * ‖PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D phi hphi hcphi‖ :=
        Finset.sum_le_sum (fun i _ => (hC i phi hphi hcphi).2)
      _ = (∑ i, C i) * ‖PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D phi hphi hcphi‖ := (Finset.sum_mul ..).symm
      _ ≤ (1 + ∑ i, C i) * ‖PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D phi hphi hcphi‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)


end Wiener.BoundaryTrace
