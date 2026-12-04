/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Source
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.NonnegativeDensity
public import PParabolic.Analysis.SmoothCompactApproximation
public import PParabolic.FunctionSpaces.Sobolev.SobolevTruncation
import PParabolic.Analysis.SmoothApproximation.ConvexEntropyExtension
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.MetricSpace.Pseudo.Basic
namespace Wiener
end Wiener

public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Wiener

private noncomputable def bg2Cap (M δ t : ℝ) : ℝ :=
  PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 δ t - PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox M δ t

private theorem bg2_positiveApprox_translate (c δ t : ℝ) :
    PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox c δ t =
      PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 δ (t-c) := by
  unfold PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox
  calc
    (∫ s in c..t, PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ s) =
        ∫ x in 0..t-c, PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ (x+c) := by
      have h := intervalIntegral.integral_comp_add_right
        (f := PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ) (a := 0) (b := t-c) c
      have h₁ : (0 : ℝ) + c = c := by ring
      have h₂ : t-c+c = t := by ring
      rw [h₁,h₂] at h
      exact h.symm
    _ = ∫ x in 0..t-c, PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 δ x := by
      congr 1
      funext x
      simp only [PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep]
      congr 1
      ring

private theorem bg2_positiveApprox_zero_of_nonneg {c δ : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c) :
    PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox c δ 0 = 0 := by
  unfold PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox
  rw [intervalIntegral.integral_symm]
  calc
    -(∫ x in 0..c, PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep c δ x) = -(∫ x in 0..c, 0) := by
      congr 1
      apply intervalIntegral.integral_congr
      intro x hx
      have hx' : x ∈ Set.Icc (0 : ℝ) c := by simpa only [uIcc_of_le hc] using hx
      rw [PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_eq_zero hδ]
      linarith [hx'.2]
    _ = 0 := by simp

private theorem bg2_positiveApprox_zero_of_nonpos {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ 0) :
    PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 δ t = 0 := by
  unfold PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox
  rw [intervalIntegral.integral_symm]
  calc
    -(∫ x in t..0, PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep 0 δ x) = -(∫ x in t..0, 0) := by
      congr 1
      apply intervalIntegral.integral_congr
      intro x hx
      have hx' : x ∈ Set.Icc t 0 := by simpa only [uIcc_of_le ht] using hx
      rw [PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_eq_zero hδ]
      linarith [hx'.2]
    _ = 0 := by simp

private theorem bg2_positiveApprox_translate_zero {M δ t : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) :
    PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox M δ t =
      PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 δ (t-M) := by
  rw [PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox,
    bg2_positiveApprox_zero_of_nonneg hδ hM, sub_zero,
    bg2_positiveApprox_translate]

private theorem bg2_cap_zero (M δ : ℝ) : bg2Cap M δ 0 = 0 := by
  simp [bg2Cap, PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_zero]

private theorem bg2_cap_smooth (M δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (bg2Cap M δ) := by
  exact (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff_infty 0 δ).sub
    (PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff_infty M δ)

private theorem bg2_cap_range_and_error {M δ t : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ)
    (ht : 0 ≤ t) : bg2Cap M δ t ∈ Icc 0 M ∧
      |bg2Cap M δ t - min t M| ≤ 4*δ := by
  have htrans : bg2Cap M δ t =
      PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 δ t -
        PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 δ (t-M) := by
    change (PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 δ t -
      PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 δ 0) -
      (PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox M δ t -
        PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox M δ 0) = _
    rw [bg2_positiveApprox_zero_of_nonneg hδ (show 0 ≤ (0:ℝ) by norm_num),
      bg2_positiveApprox_zero_of_nonneg hδ hM, sub_zero, sub_zero,
      bg2_positiveApprox_translate M δ t]
  have hPmono : Monotone (PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 δ) := by
    apply monotone_of_deriv_nonneg
    · exact (PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox_contDiff_one 0 δ).differentiable (by norm_num)
    · intro x
      rw [PParabolic.FunctionSpaces.Internal.SobolevTruncation.deriv_positiveApprox]
      exact PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_nonneg 0 δ x
  have hPnonneg (x : ℝ) (hx : 0 ≤ x) :
      0 ≤ PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 δ x := by
    unfold PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox
    exact intervalIntegral.integral_nonneg hx (fun y _ => PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_nonneg 0 δ y)
  have hPbound (x : ℝ) :
      |PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 δ x| ≤ |x| :=
    by simpa using PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_positiveApprox_le 0 δ x
  have hLip : LipschitzWith 1 (PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 δ) := by
    have h := PParabolic.FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound
      (PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox_contDiff_one 0 δ)
      (fun x => by
        rw [PParabolic.FunctionSpaces.Internal.SobolevTruncation.deriv_positiveApprox,
          abs_of_nonneg (PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_nonneg 0 δ x)]
        exact PParabolic.FunctionSpaces.Internal.SobolevTruncation.gStep_le_one 0 δ x)
    simpa using h
  have hlower : 0 ≤ bg2Cap M δ t := by
    rw [htrans]
    apply sub_nonneg.mpr
    exact hPmono (show t-M ≤ t by linarith)
  have hupper : bg2Cap M δ t ≤ M := by
    rw [htrans]
    by_cases htm : t ≤ M
    · rw [bg2_positiveApprox_zero_of_nonpos hδ (by linarith : t-M ≤ 0), sub_zero]
      have hp := hPbound t
      rw [abs_of_nonneg (hPnonneg t ht), abs_of_nonneg ht] at hp
      exact hp.trans htm
    · have hdist := hLip.dist_le_mul t (t-M)
      have hdist' : |PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 δ t -
          PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 δ (t-M)| ≤ M := by
        simpa [Real.dist_eq, abs_of_nonneg hM] using hdist
      have hn : 0 ≤ PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 δ t -
          PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 δ (t-M) := by
        exact sub_nonneg.mpr (hPmono (show t-M ≤ t by linarith))
      rw [abs_of_nonneg hn] at hdist'
      exact hdist'
  have herr : |bg2Cap M δ t - min t M| ≤ 4*δ := by
    rw [htrans]
    by_cases htm : t ≤ M
    · rw [bg2_positiveApprox_zero_of_nonpos hδ (by linarith : t-M ≤ 0), sub_zero,
        min_eq_left htm]
      have he := PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_positiveApprox_sub_le (c := 0) hδ t
      have he' : |PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 δ t-t| ≤ 2*δ := by
        simpa only [sub_zero, max_eq_left ht] using he
      exact he'.trans (by nlinarith [hδ])
    · have htM : 0 ≤ t-M := by linarith
      have hMt : M ≤ t := le_of_not_ge htm
      rw [min_eq_right hMt]
      have he₁ := PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_positiveApprox_sub_le (c := 0) hδ t
      have he₂ := PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_positiveApprox_sub_le (c := 0) hδ (t-M)
      have he₁' : |PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 δ t-t| ≤ 2*δ := by
        simpa only [sub_zero, max_eq_left ht] using he₁
      have he₂' : |PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 δ (t-M)-(t-M)| ≤ 2*δ := by
        simpa only [sub_zero, max_eq_left htM] using he₂
      calc
        |(PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 δ t -
            PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 δ (t-M)) - M|
            = |(PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 δ t-t) -
              (PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 δ (t-M)-(t-M))| := by congr 1; ring
        _ ≤ |PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 δ t-t| +
            |PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 δ (t-M)-(t-M)| := abs_sub _ _
        _ ≤ 2*δ+2*δ := add_le_add he₁' he₂'
        _ = 4*δ := by ring
  exact ⟨⟨hlower,hupper⟩,herr⟩

theorem _root_.PParabolic.FunctionSpaces.Internal.exists_range_preserving_smooth_compact_approximation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) (f : E → ℝ) (hf : Continuous f)
    (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ U)
    (M : ℝ) (hM : 0 ≤ M) (hfrange : ∀ x, f x ∈ Icc 0 M) :
    ∃ (K : Set E) (a : ℕ → E → ℝ), IsCompact K ∧ K ⊆ U ∧
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (a k) ∧ HasCompactSupport (a k) ∧
        tsupport (a k) ⊆ K ∧ ∀ x, a k x ∈ Icc 0 M) ∧
      TendstoUniformly a f atTop ∧
      (∀ V : Set E, IsOpen V → tsupport f ⊆ V →
        ∀ᶠ k in atTop, tsupport (a k) ⊆ V) := by
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hεpos (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε] using tendsto_one_div_add_atTop_nhds_zero_nat
  let S := tsupport f
  have hS : IsCompact S := hfc
  obtain ⟨L,hL,hSL,hLU⟩ := exists_compact_between hS hU hfs
  have happrox (k : ℕ) : ∃ g : E → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧ tsupport g ⊆ L ∧
      (∀ x, 0 ≤ g x) ∧ ∀ x, |g x-f x| ≤ ε k := by
    exact PParabolic.Analysis.Internal.exists_nonneg_smooth_approximation_in_compact hf hfc
      (fun x => (hfrange x).1) hL hSL (ε := ε k) (hεpos k)
  choose g hgC hgcomp hgsupp hgpos hgerr using happrox
  let V : ℕ → Set E := fun k => interior L ∩ Metric.thickening (ε k) S
  have hVopen (k : ℕ) : IsOpen (V k) := isOpen_interior.inter Metric.isOpen_thickening
  have hSV (k : ℕ) : S ⊆ V k := by
    intro x hx
    exact ⟨hSL hx, Metric.self_subset_thickening (hεpos k) S hx⟩
  have hcut (k : ℕ) : ∃ χ : E → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ V k ∧
      (∀ x, χ x ∈ Icc 0 1) ∧ ∀ x ∈ S, χ x = 1 := by
    obtain ⟨χ,hχC,hχcomp,hχV,hχ01,hχone⟩ :=
      PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hS (hVopen k) (hSV k)
    refine ⟨χ,hχC,hχcomp,hχV,hχ01,?_⟩
    intro x hx
    exact hχone.self_of_nhdsSet x hx
  choose χ hχC hχcomp hχV hχ01 hχone using hcut
  have hprodcomp (k : ℕ) : HasCompactSupport (fun x : E => χ k x * g k x) :=
    (hχcomp k).mul_right
  let a : ℕ → E → ℝ := fun k x => Wiener.bg2Cap M (ε k) (χ k x * g k x)
  have hbnonneg (k : ℕ) (x : E) : 0 ≤ χ k x * g k x :=
    mul_nonneg (hχ01 k x).1 (hgpos k x)
  have hberr (k : ℕ) (x : E) : |χ k x*g k x-f x| ≤ ε k := by
    apply PParabolic.Analysis.Internal.cutoff_mul_sub_le (hχ01 k) (hχone k) (hgerr k) x
  refine ⟨L,a,hL,hLU,?_,?_,?_⟩
  · intro k
    refine ⟨(Wiener.bg2_cap_smooth M (ε k)).comp ((hχC k).mul (hgC k)),
      (hprodcomp k).comp_left (Wiener.bg2_cap_zero M (ε k)), ?_, ?_⟩
    · exact (tsupport_comp_subset (Wiener.bg2_cap_zero M (ε k)) _).trans
        ((tsupport_mul_subset_left).trans ((hχV k).trans
          (Set.inter_subset_left.trans interior_subset)))
    · intro x
      exact (Wiener.bg2_cap_range_and_error hM (hεpos k) (hbnonneg k x)).1
  · rw [Metric.tendstoUniformly_iff]
    intro η hη
    have hev := hεlim.eventually (Iio_mem_nhds (show 0 < η/5 by positivity))
    filter_upwards [hev] with k hk x
    rw [Real.dist_eq]
    have hcap := (Wiener.bg2_cap_range_and_error hM (hεpos k) (hbnonneg k x)).2
    have hclamp : |min (χ k x*g k x) M-f x| ≤ |χ k x*g k x-f x| := by
      by_cases hbM : χ k x*g k x ≤ M
      · rw [min_eq_left hbM]
      · have hMb : M ≤ χ k x*g k x := le_of_not_ge hbM
        rw [min_eq_right hMb]
        have hfm : f x ≤ M := (hfrange x).2
        rw [abs_of_nonneg (sub_nonneg.mpr hfm)]
        rw [abs_of_nonneg (sub_nonneg.mpr (by linarith [hMb]))]
        linarith
    calc
      |f x - a k x| = |Wiener.bg2Cap M (ε k) (χ k x*g k x)-f x| := by
        change |f x - Wiener.bg2Cap M (ε k) (χ k x*g k x)| = _
        exact abs_sub_comm _ _
      _
          ≤ |Wiener.bg2Cap M (ε k) (χ k x*g k x)-min (χ k x*g k x) M| +
            |min (χ k x*g k x) M-f x| := abs_sub_le _ _ _
      _ ≤ 4*ε k+ε k := add_le_add hcap (hclamp.trans (hberr k x))
      _ < η := by nlinarith
  · intro W hW hSW
    obtain ⟨δ,hδ,hδW⟩ := hS.exists_thickening_subset_open hW hSW
    filter_upwards [hεlim.eventually (Iio_mem_nhds hδ)] with k hk
    intro x hx
    have hxB : x ∈ tsupport (fun y => χ k y * g k y) :=
      tsupport_comp_subset (Wiener.bg2_cap_zero M (ε k)) _ hx
    have hxχ : x ∈ tsupport (χ k) := tsupport_mul_subset_left hxB
    have hxV : x ∈ V k := hχV k hxχ
    have hxThick : x ∈ Metric.thickening (ε k) S := hxV.2
    have hxClosed := (Metric.thickening_subset_cthickening (ε k) S) hxThick
    exact hδW (Metric.thickening_mono (by linarith : ε k ≤ δ) S hxThick)

end Wiener
end
