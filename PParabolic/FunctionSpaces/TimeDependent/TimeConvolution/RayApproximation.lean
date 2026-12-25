/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.GelfandTriple.GelfandTimeSmoothing

/-! Transfer of time-convolution approximation from a finite interval to a ray. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology Convolution RealInnerProductSpace

noncomputable section

namespace PParabolic.FunctionSpaces.Evolution

/--
If the input vanishes almost everywhere above a time strictly before the right endpoint, convergence in `eLpNorm` on the finite interval extends to the ray with the same left endpoint. The shrinking kernel widths ensure that the convolutions eventually vanish beyond the right endpoint. -/
theorem tendsto_eLpNorm_timeConvolution_sub_on_ray
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {q : ℝ≥0∞} {b T a : ℝ} (ha : a < T)
    (g : ℝ → E) (_hg : MemLp g q volume)
    (hzero : ∀ᵐ t ∂volume, a < t → g t = 0)
    (ε : ℕ → {r : ℝ // 0 < r})
    (hε : Tendsto (fun j => (ε j).val) atTop (𝓝 0))
    (f : ℕ → ℝ → E)
    (hconv : ∀ j t, f j t =
      ∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε j) (t-s) • g s
        ∂volume)
    (hfinite : Tendsto
      (fun j => eLpNorm
        (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f j t.val - g t.val)
        q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0)) :
    Tendsto
      (fun j => eLpNorm
        (fun t : ℝ => f j t - g t) q (volume.restrict (Set.Ioi b)))
      atTop (𝓝 0) := by
  let μray := volume.restrict (Set.Ioi b)
  have hgap : 0 < T - a := sub_pos.mpr ha
  have hεsmall : ∀ᶠ j in atTop, (ε j).val < T - a :=
    hε.eventually (Iio_mem_nhds hgap)
  have hzero_ray : ∀ᵐ t ∂μray, a < t → g t = 0 :=
    hzero.filter_mono (ae_mono Measure.restrict_le_self)
  have hconv_zero (j : ℕ) (hj : (ε j).val < T - a) (t : ℝ) (ht : T ≤ t) :
      f j t = 0 := by
    rw [hconv j t]
    apply integral_eq_zero_of_ae
    filter_upwards [hzero] with s hs
    by_cases hk : PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
        (ε j) (t - s) = 0
    · simp [hk]
    · have hsupport : t - s ∈ Set.Ioo (-((ε j).val)) (ε j).val := by
        have hmem : t - s ∈ Function.support
            (PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε j)) := by
          exact Function.mem_support.mpr hk
        rw [PParabolic.FunctionSpaces.Internal.Evolution.support_timeKernel] at hmem
        exact hmem
      have hts : a < s := by
        have hs0 : T - (ε j).val < s := by linarith [ht, hsupport.2]
        have ha0 : a < T - (ε j).val := by linarith [hj]
        exact ha0.trans hs0
      simp [hs hts]
  have htail (j : ℕ) (hj : (ε j).val < T - a) :
      ∀ᵐ t ∂μray, T ≤ t → f j t - g t = 0 := by
    filter_upwards [hzero_ray] with t ht hT
    have hgt : a < t := lt_of_lt_of_le ha hT
    simp [hconv_zero j hj t hT, ht hgt]
  have hsubset : Set.Ioo b T ⊆ Set.Ioi b := fun _ ht => ht.1
  have htimeNorm (F : ℝ → E) :
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => F t.val) q
          (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        eLpNorm F q (volume.restrict (Set.Ioo b T)) := by
    rw [← map_comap_subtype_coe measurableSet_Ioo,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioo).eLpNorm_map_measure]
    rfl
  have hnorm_eq (j : ℕ) (hj : (ε j).val < T - a) :
      eLpNorm (fun t : ℝ => f j t - g t) q μray =
        eLpNorm
          (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f j t.val - g t.val)
          q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    let z : ℝ → E := fun t => f j t - g t
    have hz : z =ᵐ[μray] (Set.Ioo b T).indicator z := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, htail j hj] with t ht htailt
      by_cases hT : t < T
      · have htI : t ∈ Set.Ioo b T := ⟨ht, hT⟩
        simp [z, htI]
      · have hT' : T ≤ t := le_of_not_gt hT
        simp [z, Set.indicator_of_notMem, not_lt.mpr hT', htailt hT']
    calc
      eLpNorm z q μray =
          eLpNorm ((Set.Ioo b T).indicator z) q μray := eLpNorm_congr_ae hz
      _ = eLpNorm z q (μray.restrict (Set.Ioo b T)) :=
        eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet
      _ = eLpNorm z q (volume.restrict (Set.Ioo b T)) := by
        rw [Measure.restrict_restrict_of_subset hsubset]
      _ = eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => z t.val) q
          (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := (htimeNorm z).symm
      _ = eLpNorm
          (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f j t.val - g t.val)
          q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
            rfl
  have heq :
      (fun j => eLpNorm (fun t : ℝ => f j t - g t) q μray) =ᶠ[atTop]
        (fun j => eLpNorm
          (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f j t.val - g t.val)
          q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) := by
    filter_upwards [hεsmall] with j hj
    exact hnorm_eq j hj
  exact hfinite.congr' heq.symm
end PParabolic.FunctionSpaces.Evolution

end
