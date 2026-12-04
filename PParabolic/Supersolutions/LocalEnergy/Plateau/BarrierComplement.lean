/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
import PParabolic.Equation.Weak.CarrierAdapters
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Balls
import PParabolic.Regularity.Continuity.LocalSourceBounds
import PParabolic.Supersolutions.Comparison.ContinuousLocalComparison
public import PParabolic.Analysis.Geometry.EuclideanBall
import PParabolic.Analysis.SmoothCompactCutoff
public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.Equation.Weak.TruncatedEnergy
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses

/-! Barrier complements and inactive annular cutoffs for local energy arguments.-/

public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ContDiff

namespace PParabolic.Supersolutions.Internal.LocalEnergy

/-- Translate the raw weak barrier data by `(-x0, 0)`, then form its constant
complement. The same translation carries continuity, nonnegativity, annular lower
bounds, and a vanishing core to the physical ball.
-/
theorem isWeakSubsolution_translated_compl_and_bounds {n : ℕ} (p : PParabolic.Exponent)
    (x0 : PParabolic.Space n) (R s T b r0 : ℝ)
    (_hR : 0 < R) (_hsT : s < T)
    (B : PParabolic.Space n × ℝ → ℝ)
    (hB : PParabolic.IsWeakSupersolution p
      (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) s T) B)
    (hBcont : ContinuousOn B (PParabolic.euclideanBall R ×ˢ Icc s T))
    (hBnonneg : ∀ z ∈ PParabolic.euclideanBall R ×ˢ Icc s T, 0 ≤ B z)
    (hBann : ∀ x : PParabolic.Space n, r0 < PParabolic.spatialLength x →
      PParabolic.spatialLength x < R → ∀ t ∈ Icc s T, b ≤ B (x,t))
    (ell : ℝ → ℝ)
    (hBcore : ∀ t ∈ Icc s T, ∀ x : PParabolic.Space n,
      PParabolic.spatialLength x ≤ R - ell t → B (x,t) = 0) :
    PParabolic.IsWeakSubsolution p
      (PParabolic.spaceTimeCylinder
        (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) s T)
      (fun z => b - B (z.1 - x0, z.2)) ∧
    ContinuousOn (fun z => b - B (z.1 - x0, z.2))
      (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R ×ˢ Icc s T) ∧
    (∀ z ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R ×ˢ Icc s T,
      0 ≤ B (z.1 - x0, z.2)) ∧
    (∀ z ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R ×ˢ Icc s T,
      b - B (z.1 - x0, z.2) ≤ b) ∧
    (∀ x : PParabolic.Space n, r0 < PParabolic.spatialLength (x - x0) →
      PParabolic.spatialLength (x - x0) < R → ∀ t ∈ Icc s T,
        b ≤ B (x - x0,t)) ∧
    (∀ t ∈ Icc s T, ∀ x : PParabolic.Space n,
      PParabolic.spatialLength (x - x0) ≤ R - ell t → B (x - x0,t) = 0) := by
  classical
  let U₀ := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) s T
  let D₀ := PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R
  let Q₀ := PParabolic.spaceTimeCylinder D₀ s T
  let τ : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
    fun z => (-x0, (0 : ℝ)) + z
  let τphys : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
    fun z => (z.1 - x0, z.2)
  have hτ : τ = τphys := by
    funext z
    cases z
    simp [τ, τphys, sub_eq_add_neg, add_comm]
  have hpre : τ ⁻¹' U₀ = Q₀ := by
    rw [hτ]
    ext z
    rcases z with ⟨x,t⟩
    simp [τphys, U₀, Q₀, D₀, PParabolic.spaceTimeCylinder,
      PParabolic.euclideanBall, PParabolic.FunctionSpaces.quantitativePhysicalBall]
  have hpre_phys : τphys ⁻¹' U₀ = Q₀ := by
    simpa only [← hτ] using hpre
  have hU₀ : IsOpen U₀ :=
    (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  obtain ⟨G, hGraw⟩ :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
      p U₀ hU₀ B).mp hB
  have hGtrans :=
    (PParabolic.IsWeakSupersolutionWith.Internal.translate (hu := hGraw)
      (-x0, (0 : ℝ)))
  have hphysSup : PParabolic.IsWeakSupersolution p Q₀
      (fun z => B (z.1 - x0, z.2)) := by
    have htranslated :=
      PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution
        (hu := hGtrans)
    change PParabolic.IsWeakSupersolution p (τ ⁻¹' U₀)
      (fun z => B (τ z)) at htranslated
    simpa only [hτ, hpre_phys] using htranslated
  have hneg : PParabolic.IsWeakSubsolution p Q₀
      (fun z => -B (z.1 - x0, z.2)) :=
    (PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub
      p Q₀ (fun z => B (z.1 - x0, z.2))).mp hphysSup
  have hsub : PParabolic.IsWeakSubsolution p Q₀
      (fun z => b - B (z.1 - x0, z.2)) := by
    simpa only [sub_eq_add_neg, add_comm] using
      (PParabolic.Supersolutions.Comparison.subsolution_add_const_on_cylinder
        (D := D₀) (a := s) (b := T) hneg b)
  have hτphys_maps : MapsTo τphys
      (D₀ ×ˢ Icc s T) (PParabolic.euclideanBall R ×ˢ Icc s T) := by
    rintro z ⟨hzx, hzt⟩
    exact ⟨hzx, hzt⟩
  have hτphys_cont : ContinuousOn τphys (D₀ ×ˢ Icc s T) := by
    fun_prop
  have hBphys_cont : ContinuousOn (fun z => B (τphys z)) (D₀ ×ˢ Icc s T) :=
    hBcont.comp hτphys_cont hτphys_maps
  have hhcont : ContinuousOn (fun z => b - B (τphys z)) (D₀ ×ˢ Icc s T) :=
    continuousOn_const.sub hBphys_cont
  refine ⟨?_, hhcont, ?_, ?_, ?_, ?_⟩
  · simpa only [Q₀, D₀] using hsub
  · intro z hz
    exact hBnonneg (τphys z) (hτphys_maps hz)
  · intro z _
    exact sub_le_self b (hBnonneg (τphys z) (hτphys_maps ‹z ∈ D₀ ×ˢ Icc s T›))
  · intro x hx0 hxR t ht
    exact hBann (x - x0) hx0 hxR t ht
  · intro t ht x hx
    exact hBcore t ht (x - x0) hx


/-- For a collar on which the comparison field is nonpositive, construct one cutoff
whose gradient contribution to the capped positive part vanishes.
-/
theorem exists_annular_cutoff_inactive_for_capped_diff {n : ℕ} (x0 : PParabolic.Space n)
    {r0 r rho s c : ℝ} (_hr0 : 0 < r0) (hr0r : r0 < r)
    (hrrho : r < rho) (_hsc : s < c)
    (h v : PParabolic.Space n × ℝ → ℝ)
    (hv : ∀ᵐ y ∂volume.restrict
      ({x : PParabolic.Space n |
        PParabolic.spatialLength (x - x0) < rho} ×ˢ Ioo s c),
      0 ≤ v y)
    (hh : ∀ x t, r0 < PParabolic.spatialLength (x - x0) →
      PParabolic.spatialLength (x - x0) < rho → s < t → t < c →
      h (x, t) ≤ 0) :
    ∃ χ : PParabolic.Space n → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ {x : PParabolic.Space n |
        PParabolic.spatialLength (x - x0) < r} ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ᶠ x in 𝓝ˢ {x : PParabolic.Space n |
        PParabolic.spatialLength (x - x0) ≤ r0}, χ x = 1) ∧
      (∀ x : PParabolic.Space n, PParabolic.spatialLength (x - x0) ≤ r0 →
        χ x = 1) ∧
      (∀ x : PParabolic.Space n, PParabolic.spatialLength (x - x0) ≤ r0 →
        PParabolic.FunctionSpaces.smoothSpatialGradient χ x = 0) ∧
      ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        {x : PParabolic.Space n | PParabolic.spatialLength (x - x0) < r} s c,
        PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart 1
          (h y - v y) • PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1 = 0 := by
  let K : Set (PParabolic.Space n) :=
    {x | PParabolic.spatialLength (x - x0) ≤ r0}
  let T : PParabolic.HilbertVec n → PParabolic.Space n :=
    fun y => y.toVec + x0
  have hT : Continuous T :=
    (PParabolic.HilbertVec.continuousLinearEquivVec n).continuous.add continuous_const
  have hK : IsCompact K := by
    have heq : K = T '' Metric.closedBall (0 : PParabolic.HilbertVec n) r0 := by
      ext x
      constructor
      · intro hx
        refine ⟨PParabolic.HilbertVec.ofVec (x - x0), ?_, ?_⟩
        · have hnorm : ‖PParabolic.HilbertVec.ofVec (x - x0)‖ ≤ r0 := by
            rw [← PParabolic.Analysis.spatialLength_eq_norm]
            exact hx
          simpa only [Metric.mem_closedBall, dist_zero_right] using hnorm
        · change (x - x0) + x0 = x
          exact sub_add_cancel x x0
      · rintro ⟨y, hy, rfl⟩
        have hnorm : ‖y‖ ≤ r0 := by
          simpa only [Metric.mem_closedBall, dist_zero_right] using hy
        change PParabolic.spatialLength (y.toVec + x0 - x0) ≤ r0
        rw [add_sub_cancel_right, PParabolic.Analysis.spatialLength_eq_norm,
          PParabolic.HilbertVec.ofVec_toVec]
        exact hnorm
    rw [heq]
    exact (isCompact_closedBall (0 : PParabolic.HilbertVec n) r0).image hT
  have hKU : K ⊆ {x : PParabolic.Space n |
      PParabolic.spatialLength (x - x0) < r} := by
    intro x hx
    exact hx.trans_lt hr0r
  obtain ⟨χ, hχ, hcχ, hsχ, hχ01, hχone⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK
      (by
        have hcont : Continuous (fun x : PParabolic.Space n =>
            PParabolic.spatialLength (x - x0)) := by
          have hmap : Continuous (fun x : PParabolic.Space n =>
              PParabolic.HilbertVec.ofVecL n (x - x0)) :=
            (PParabolic.HilbertVec.ofVecL n).continuous.comp
              (continuous_id.sub continuous_const)
          have heq : (fun x : PParabolic.Space n =>
              PParabolic.spatialLength (x - x0)) =
              fun x => ‖PParabolic.HilbertVec.ofVecL n (x - x0)‖ := by
            funext x
            rw [PParabolic.Analysis.spatialLength_eq_norm,
              PParabolic.HilbertVec.ofVecL_apply]
          rw [heq]
          exact hmap.norm
        exact isOpen_Iio.preimage hcont)
      hKU
  have hχone' : ∀ x : PParabolic.Space n,
      PParabolic.spatialLength (x - x0) ≤ r0 → χ x = 1 := by
    intro x hx
    have hxK : x ∈ K := hx
    exact hχone.self_of_nhdsSet x hxK
  have hχgrad : ∀ x : PParabolic.Space n,
      PParabolic.spatialLength (x - x0) ≤ r0 →
      PParabolic.FunctionSpaces.smoothSpatialGradient χ x = 0 := by
    intro x hx
    have hxK : x ∈ K := hx
    have hnear : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
      eventually_nhdsSet_iff_forall.mp hχone x hxK
    apply PiLp.ext
    intro i
    change fderiv ℝ χ x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0
    rw [hnear.fderiv_eq, fderiv_const_apply]
    rfl
  let D : Set (PParabolic.Space n) :=
    {x | PParabolic.spatialLength (x - x0) < r}
  let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo s c
  have hQ : Q ⊆
      {x : PParabolic.Space n |
        PParabolic.spatialLength (x - x0) < rho} ×ˢ Ioo s c := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact ⟨hx.trans hrrho, ht⟩
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s c ≤
      volume.restrict
        ({x : PParabolic.Space n |
          PParabolic.spatialLength (x - x0) < rho} ×ˢ Ioo s c) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact Measure.restrict_mono_set volume hQ
  have hv' : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s c,
      0 ≤ v y := ae_mono hμ hv
  have hmem : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s c,
      y ∈ Q := by
    rw [show PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s c =
      volume.restrict Q by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
          Measure.prod_restrict, ← Measure.volume_eq_prod]]
    have hDopen : IsOpen D := by
      change IsOpen
        ((fun x : PParabolic.Space n => PParabolic.spatialLength (x - x0)) ⁻¹' Iio r)
      have hcont : Continuous (fun x : PParabolic.Space n =>
          PParabolic.spatialLength (x - x0)) := by
        have hmap : Continuous (fun x : PParabolic.Space n =>
            PParabolic.HilbertVec.ofVecL n (x - x0)) :=
          (PParabolic.HilbertVec.ofVecL n).continuous.comp
            (continuous_id.sub continuous_const)
        have heq : (fun x : PParabolic.Space n =>
            PParabolic.spatialLength (x - x0)) =
            fun x => ‖PParabolic.HilbertVec.ofVecL n (x - x0)‖ := by
          funext x
          rw [PParabolic.Analysis.spatialLength_eq_norm,
            PParabolic.HilbertVec.ofVecL_apply]
        rw [heq]
        exact hmap.norm
      exact isOpen_Iio.preimage hcont
    exact ae_restrict_mem (hDopen.measurableSet.prod measurableSet_Ioo)
  have hcut : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s c,
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart 1
        (h y - v y) • PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1 = 0 := by
    filter_upwards [hv', hmem] with y hyv hyQ
    rcases hyQ with ⟨hyD, hyt⟩
    by_cases hinner : PParabolic.spatialLength (y.1 - x0) ≤ r0
    · rw [hχgrad y.1 hinner, smul_zero]
    · have houter : r0 < PParabolic.spatialLength (y.1 - x0) := lt_of_not_ge hinner
      have houterR : PParabolic.spatialLength (y.1 - x0) < rho :=
        hyD.trans hrrho
      have hnonpos : h y - v y ≤ 0 := by
        have hh' := hh y.1 y.2 houter houterR hyt.1 hyt.2
        linarith
      simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,
        max_eq_right hnonpos, min_eq_right (by norm_num : (0 : ℝ) ≤ 1), zero_smul]
  refine ⟨χ, hχ, hcχ, ?_, hχ01, ?_, hχone', hχgrad, hcut⟩
  · exact hsχ
  · simpa only [K] using hχone


end PParabolic.Supersolutions.Internal.LocalEnergy
