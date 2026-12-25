/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Equation.MixedSlab
import PParabolic.Coefficient.Penalty.RieszBounds
import PParabolic.Coefficient.Resolutivity.Compactness

/-! Bounded weak supersolution limits (KKP Theorem 5.3), split out of `Obstacle/Schwarz`. -/

public section

open Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace PParabolic.Coefficient.Internal

open Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure testTimeDerivative testSpatialGradient)
open Equation.Internal.LocalEnergy.Weak.Raw (HasEnergyOnOpen)

private abbrev Point (n : ℕ) := Space n × ℝ

/-- Space-time points for bounded supersolution limits. -/
abbrev BoundedLimitPoint (n : ℕ) := Space n × ℝ

private abbrev VectorField (n : ℕ) := Point n → HilbertVec n

/-- Spatial vector fields on the space-time domain of a bounded limit. -/
abbrev BoundedLimitVectorField (n : ℕ) := BoundedLimitPoint n → HilbertVec n

/-- Buffer each compact before applying the structural estimates for the original
flux and the two positive residual measures. -/
theorem compact_supersolution_estimates {n : ℕ}
    (p : Exponent) {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {U : Set (BoundedLimitPoint n)} (hU : IsOpen U) (u : ℕ → BoundedLimitPoint n → ℝ)
    (G : ℕ → BoundedLimitVectorField n)
    (hu : ∀ i, PParabolic.Coefficient.IsWeakSupersolutionWith p A U (u i) (G i))
    (hM : ∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ i,
      ∀ᵐ z ∂volume.restrict K, |u i z| ≤ M)
    (K : Set (BoundedLimitPoint n)) (hK : IsCompact K) (hKU : K ⊆ U) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      MemLp (G i) p.q (volume.restrict K) ∧ eLpNorm (G i) p.q (volume.restrict K) ≤ ENNReal.ofReal C) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (i j : ℕ) {e : ℝ}, 0 < e →
      (∫ z in K ∩ {z | |u i z - u j z| < e},
        inner ℝ (A z (G i z) - A z (G j z)) (G i z - G j z)) ≤ B * e := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨M, hM⟩ := hM L hLU hL
  let V := interior L
  have hV : IsOpen V := isOpen_interior
  have hVU : V ⊆ U := interior_subset.trans hLU
  have hbounded (i : ℕ) : ∀ᵐ z ∂volume.restrict V, ‖u i z‖ ≤ max M 0 := by
    have hm : volume.restrict V ≤ volume.restrict L := Measure.restrict_mono_set _ interior_subset
    filter_upwards [ae_mono hm (hM i)] with z hz
    exact (Real.norm_eq_abs _).trans_le (hz.trans (le_max_left _ _))
  have hr (i : ℕ) : ∃ μ, IsRieszMeasureWith p A V (u i) (G i) μ :=
    (existsUnique_rieszMeasureWith (PParabolic.Coefficient.IsWeakSupersolutionWith.restrict
      (hu i) hV hVU)).exists
  choose μ hμ using hr
  have hG := Coefficient.Internal.rieszGradientBound (ν := ν) (Λ := Λ) A hV (le_max_right M 0) u G μ hμ hbounded
  have hF := Coefficient.Internal.rieszFluxBounds p (ν := ν) (Λ := Λ) A G hG
  have hF' (K' : Set (Point n)) (hK' : IsCompact K') (hK'V : K' ⊆ V) :
      ∃ D : ℝ, 0 ≤ D ∧ ∀ i, MemLp (fun z => A z (G i z)) p.dual.q (volume.restrict K') ∧
        eLpNorm (fun z => A z (G i z)) 1 (volume.restrict K') ≤ ENNReal.ofReal D := by
    obtain ⟨_, D, _, hD, hbound⟩ := hF K' hK' hK'V
    exact ⟨D, hD, fun i => ⟨(hbound i).1, (hbound i).2.2⟩⟩
  have hF₁ (K' : Set (Point n)) (hK' : IsCompact K') (hK'V : K' ⊆ V) :
      ∃ D : ℝ, 0 ≤ D ∧ ∀ i, MemLp (fun z => A z (G i z)) 1 (volume.restrict K') ∧
        eLpNorm (fun z => A z (G i z)) 1 (volume.restrict K') ≤ ENNReal.ofReal D := by
    let : IsFiniteMeasure (volume.restrict K') := isFiniteMeasure_restrict.mpr hK'.measure_lt_top.ne
    obtain ⟨D, hD, hbound⟩ := hF' K' hK' hK'V
    exact ⟨D, hD, fun i => ⟨(hbound i).1.mono_exponent p.dual.q_one_lt.le, (hbound i).2⟩⟩
  have hmass := Coefficient.Internal.rieszMassBound hV (le_max_right M 0) u G μ hμ hbounded hF₁
  exact ⟨hG K hK hKL, Coefficient.Internal.rieszDefectBand p (ν := ν) (Λ := Λ) A hV (le_max_right M 0)
    u G μ hμ hbounded hF' hmass K hK hKL⟩

/-- Almost everywhere value convergence lets the band estimate control the full
defect on an Egorov set. Applying structural compactness to the gradients cut
off to that set leaves only an arbitrarily small exceptional set to discard. -/
theorem gradient_cauchy_of_band {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {U : Set (BoundedLimitPoint n)} (hU : IsOpen U) (u : ℕ → BoundedLimitPoint n → ℝ)
    (G : ℕ → BoundedLimitVectorField n)
    (v : BoundedLimitPoint n → ℝ) (hu : ∀ i, AEStronglyMeasurable (u i) (volume.restrict U))
    (hlim : ∀ᵐ z ∂volume.restrict U, Tendsto (fun j => u j z) atTop (𝓝 (v z)))
    (hG : ∀ K : Set (BoundedLimitPoint n), IsCompact K → K ⊆ U → ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      MemLp (G i) p.q (volume.restrict K) ∧ eLpNorm (G i) p.q (volume.restrict K) ≤ ENNReal.ofReal C)
    (hband : ∀ K : Set (BoundedLimitPoint n), IsCompact K → K ⊆ U →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (i j : ℕ) {e : ℝ}, 0 < e →
        (∫ z in K ∩ {z | |u i z - u j z| < e},
          inner ℝ (A z (G i z) - A z (G j z)) (G i z - G j z)) ≤ C * e)
    (K : Set (BoundedLimitPoint n)) (hK : IsCompact K) (hKU : K ⊆ U) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun ij : ℕ × ℕ => (volume.restrict K) {z | δ ≤ ‖G ij.1 z - G ij.2 z‖})
      (atTop ×ˢ atTop) (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨r, _, hr, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.mp (ENNReal.half_pos hε.ne')
  let m := (volume : Measure (Point n)).restrict K
  let : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hkm : m ≤ volume.restrict U := Measure.restrict_mono_set _ hKU
  have hum (i : ℕ) := (hu i).mono_measure hkm
  have hvm := aestronglyMeasurable_of_tendsto_ae atTop hum (ae_mono hkm hlim)
  let u' (i : ℕ) := (hum i).mk (u i)
  let v' := hvm.mk v
  have heq : ∀ᵐ z ∂m, (∀ i, u i z = u' i z) ∧ v z = v' z :=
    (ae_all_iff.mpr (fun i => (hum i).ae_eq_mk)).and hvm.ae_eq_mk
  have hlim' : ∀ᵐ z ∂m, Tendsto (fun i => u' i z) atTop (𝓝 (v' z)) := by
    filter_upwards [heq, ae_mono hkm hlim] with z hz h
    simpa only [← hz.1, ← hz.2] using h
  obtain ⟨B, hB, hBm, hunif⟩ := tendstoUniformlyOn_of_ae_tendsto'
    (fun i => (hum i).stronglyMeasurable_mk.aestronglyMeasurable) hlim' hr
  let S := K ∩ Bᶜ
  have hS : MeasurableSet S := hK.measurableSet.inter hB.compl
  let H (i : ℕ) := S.indicator (G i)
  have hH (L : Set (Point n)) (hL : IsCompact L) (hLU : L ⊆ U) :
      ∃ C : ℝ, ∀ i, MemLp (H i) p.q (volume.restrict L) ∧ lpNorm (H i) p.q (volume.restrict L) ≤ C := by
    obtain ⟨C, hC, h⟩ := hG L hL hLU
    refine ⟨C, fun i => ⟨(h i).1.indicator hS.nullMeasurableSet, ?_⟩⟩
    rw [← toReal_eLpNorm]
    exact ENNReal.toReal_le_of_le_ofReal hC ((eLpNorm_indicator_le _ hS.nullMeasurableSet).trans (h i).2)
  have hfield := (IsPStructure.continuous (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)).and
    (IsPStructure.strictMono (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))
  have hd : ∀ L : Set (Point n), IsCompact L → L ⊆ U →
      Tendsto (fun ij : ℕ × ℕ => ∫⁻ z in L, ENNReal.ofReal
        (inner ℝ (A z (H ij.1 z) - A z (H ij.2 z)) (H ij.1 z - H ij.2 z)))
        (atTop ×ˢ atTop) (𝓝 0) := by
    intro L hL hLU
    obtain ⟨C, hC, hCb⟩ := hband L hL hLU
    obtain ⟨_, _, hGm⟩ := hG L hL hLU
    apply ENNReal.tendsto_nhds_zero.mpr
    intro η hη
    obtain ⟨d, _, hd, hdη⟩ := ENNReal.lt_iff_exists_real_btwn.mp hη
    let e := d / (C + 1)
    have he : 0 < e := div_pos (ENNReal.ofReal_pos.mp hd) (by linarith)
    have heC : C * e ≤ d := by
      dsimp only [e]
      rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < C + 1)]
      linarith only [ENNReal.ofReal_pos.mp hd]
    have hev := Metric.tendstoUniformlyOn_iff.mp hunif (e / 2) (half_pos he)
    filter_upwards [hev.prod_mk hev] with ij hij
    let P := {z | |u ij.1 z - u ij.2 z| < e}
    let D := fun z => inner ℝ (A z (G ij.1 z) - A z (G ij.2 z)) (G ij.1 z - G ij.2 z)
    let σ := (volume : Measure (Point n)).restrict L
    have hP : NullMeasurableSet P σ :=
      by
        have hμ : σ ≤ volume.restrict U := Measure.restrict_mono_set _ hLU
        simpa only [P, Real.norm_eq_abs, Pi.sub_apply] using
          (nullMeasurableSet_lt ((((hu ij.1).mono_measure hμ).sub ((hu ij.2).mono_measure hμ)).aemeasurable.norm) (aemeasurable_const (b := e)))
    have hrel : ∀ᵐ z ∂σ, z ∈ S → z ∈ P := by
      filter_upwards [ae_mono Measure.restrict_le_self
        ((ae_restrict_iff' hK.measurableSet).mp heq)] with z hz hzs
      have h₁ := hij.1 z hzs.2
      have h₂ := hij.2 z hzs.2
      change dist (v' z) (u' ij.1 z) < e / 2 at h₁
      change dist (v' z) (u' ij.2 z) < e / 2 at h₂
      change dist (u ij.1 z) (u ij.2 z) < e
      rw [(hz hzs.1).1 ij.1, (hz hzs.1).1 ij.2]
      exact (dist_triangle _ (v' z) _).trans_lt (by
        rw [dist_comm (u' ij.1 z)]
        linarith only [h₁, h₂])
    have hFi (i : ℕ) := memLp_flux p (ν := ν) (Λ := Λ) A Measure.restrict_le_self (hGm i).1
    have hDi : Integrable D σ :=
      Analysis.Internal.integrable_dual_inner p ((hFi ij.1).sub (hFi ij.2))
        ((hGm ij.1).1.sub (hGm ij.2).1)
    have hD₀ : 0 ≤ᵐ[σ] D := by
      filter_upwards [ae_mono Measure.restrict_le_self hfield] with z hz
      by_cases hg : G ij.1 z = G ij.2 z
      · simp [D, hg]
      · exact (hz.2 _ _ hg).le
    have hcut : (∫⁻ z in L, ENNReal.ofReal
          (inner ℝ (A z (H ij.1 z) - A z (H ij.2 z)) (H ij.1 z - H ij.2 z))) ≤
        ∫⁻ z, ENNReal.ofReal (D z) ∂(σ.restrict P) := by
      rw [← lintegral_indicator₀ hP]
      apply lintegral_mono_ae
      filter_upwards [hrel] with z hz
      by_cases hzs : z ∈ S
      · simp only [H, indicator_of_mem hzs, indicator_of_mem (hz hzs), D, le_refl]
      · simp only [H, indicator_of_notMem hzs, sub_self, inner_zero_right,
          ENNReal.ofReal_zero, zero_le]
    have hσ : σ.restrict P = volume.restrict (L ∩ P) := by
      rw [Measure.restrict_restrict₀ hP, inter_comm]
    refine hcut.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hDi.mono_measure Measure.restrict_le_self) (ae_mono Measure.restrict_le_self hD₀), hσ]
    exact (ENNReal.ofReal_le_ofReal ((hCb ij.1 ij.2 he).trans heC)).trans hdη.le
  have hCG := strict_mono_defect_cauchy_in_measure hn p U hU A
    (fun ξ => (IsPStructure.measurable (p := p) (ν := ν) (Λ := Λ) (𝒜 := A) ξ).aemeasurable)
    (ae_mono Measure.restrict_le_self hfield) H hH hd K hK hKU
  have hl := (tendstoInMeasure_iff_norm.mp hCG) δ hδ
  simp only [Pi.sub_apply, Pi.zero_apply, sub_zero] at hl
  have hsmall := ENNReal.tendsto_nhds_zero.mp hl (ε / 2) (ENNReal.half_pos hε.ne')
  filter_upwards [hsmall] with ij hij
  have hincl : {z | δ ≤ ‖G ij.1 z - G ij.2 z‖} ⊆
      (B ∪ {z | δ ≤ ‖H ij.1 z - H ij.2 z‖}) ∪ Kᶜ := by
    intro z hz
    by_cases hzK : z ∈ K
    · by_cases hzB : z ∈ B
      · exact Or.inl (Or.inl hzB)
      · have : z ∈ S := ⟨hzK, hzB⟩
        refine Or.inl (Or.inr ?_)
        change δ ≤ ‖H ij.1 z - H ij.2 z‖
        change δ ≤ ‖G ij.1 z - G ij.2 z‖ at hz
        simpa only [H, indicator_of_mem this] using hz
    · exact Or.inr hzK
  have hk0 : m Kᶜ = 0 := by
    simp only [m, Measure.restrict_apply hK.measurableSet.compl, compl_inter_self, measure_empty]
  calc
    _ ≤ (m B + m {z | δ ≤ ‖H ij.1 z - H ij.2 z‖}) + m Kᶜ :=
      (measure_mono hincl).trans ((measure_union_le _ _).trans
        (add_le_add (measure_union_le _ _) le_rfl))
    _ ≤ ε := by
      rw [hk0, add_zero, ← ENNReal.add_halves ε]
      exact add_le_add (hBm.trans hrε.le) hij


/-- KKP Theorem 5.3 on compact subsets for a single coefficient field. -/
theorem bounded_weak_supersolution_limit {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsPStructure p ν Λ A]
    (U : Set (Space n × ℝ)) (hU : IsOpen U) (u : ℕ → Space n × ℝ → ℝ)
    (v : Space n × ℝ → ℝ)
    (hs : ∀ j, PParabolic.Coefficient.IsWeakSupersolution p A U (u j))
    (hM : ∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ j,
      ∀ᵐ z ∂volume.restrict K, |u j z| ≤ M)
    (hlim : ∀ᵐ z ∂volume.restrict U, Tendsto (fun j => u j z) atTop (𝓝 (v z))) :
    PParabolic.Coefficient.IsWeakSupersolution p A U v := by
  choose G hu using hs
  have hest := compact_supersolution_estimates p (ν := ν) (Λ := Λ) A hU u G hu hM
  have hG K hK hKU := (hest K hK hKU).1
  have hband K hK hKU := (hest K hK hKU).2
  have hF := Coefficient.Internal.rieszFluxBounds p (ν := ν) (Λ := Λ) A G hG
  have hmeas (i : ℕ) := (hu i).1.rawEnergy.1
  have hdiff := gradient_cauchy_of_band hn p (ν := ν) (Λ := Λ) A hU u G v hmeas hlim hG hband
  obtain ⟨H, hHm, hlocal⟩ :=
    Regularity.Internal.LocalEnergy.Weak.exists_global_limit_of_compact_cauchy p U hU G hG
      (fun K hK hKU δ hδ => by
        simpa only [prod_atTop_atTop_eq] using hdiff K hK hKU δ hδ)
  have hval (K : Set (Point n)) (hK : IsCompact K) (hKU : K ⊆ U) :
      MemLp v p.q (volume.restrict K) ∧ Tendsto
        (fun i => eLpNorm (fun z => u i z - v z) p.q (volume.restrict K)) atTop (𝓝 0) := by
    let m := (volume : Measure (Point n)).restrict K
    let : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    have hm : m ≤ volume.restrict U := Measure.restrict_mono_set _ hKU
    have hum (i : ℕ) := (hmeas i).mono_measure hm
    have hl := ae_mono hm hlim
    have hvm := aestronglyMeasurable_of_tendsto_ae atTop hum hl
    obtain ⟨B, hB⟩ := hM K hKU hK
    have hvB : ∀ᵐ z ∂m, |v z| ≤ B := by
      filter_upwards [ae_all_iff.mpr hB, hl] with z hz ht
      exact le_of_tendsto ht.abs (Eventually.of_forall hz)
    have hconst : MemLp (fun _ : Point n => B) p.q m := memLp_const B
    have hmem : MemLp v p.q m :=
      hconst.mono' hvm (hvB.mono fun z hz => (Real.norm_eq_abs _).trans_le hz)
    refine ⟨hmem, ?_⟩
    exact FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
      p.q_ne_zero ENNReal.ofReal_ne_top hum hmem hconst
      (fun i => (hB i).mono fun _ hz => (Real.norm_eq_abs _).trans_le (hz.trans (le_abs_self B))) hl
  have henergy : HasEnergyOnOpen p U v H := by
    refine ⟨aestronglyMeasurable_of_tendsto_ae atTop hmeas hlim, hHm, ?_⟩
    intro D hD hDc a b hab hQ
    let K := closure D ×ˢ Icc a b
    have hK : IsCompact K := hDc.prod isCompact_Icc
    have hm : Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤ volume.restrict K := by
      rw [show Equation.LocalEnergy.Weak.cylinderMeasure D a b =
        volume.restrict (spaceTimeCylinder D a b) from Measure.prod_restrict D (Ioo a b)]
      apply Measure.restrict_mono _ le_rfl
      intro z hz
      exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
    obtain ⟨hHmem, hHlim, _⟩ := hlocal K hK hQ
    obtain ⟨hvmem, hvlim⟩ := hval K hK hQ
    exact Equation.LocalEnergy.Weak.HasEnergyOn.Internal.of_valueLp_gradientL1_limit p D
      (hDc.isBounded.subset subset_closure) a b u G v H
      (fun i => (hu i).1.rawEnergy.2.2 D hD hDc a b hab hQ)
      (hvmem.mono_measure hm) (hHmem.mono_measure hm)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvlim
        (fun _ => bot_le) (fun _ => eLpNorm_mono_measure _ hm))
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hHlim
        (fun _ => bot_le) (fun _ => eLpNorm_mono_measure _ hm))
  have htest (φ : Analysis.smoothTestSubmodule U) :
      Tendsto (fun i => ∫ z in U, weakIntegrand A (u i) (G i) φ z) atTop
        (𝓝 (∫ z in U, weakIntegrand A v H φ z)) := by
    let K := tsupport φ.val
    let m := (volume : Measure (Point n)).restrict K
    have hK : IsCompact K := φ.property.2.1
    have hKU : K ⊆ U := φ.property.2.2
    let : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    let F (i : ℕ) : VectorField n := fun z => A z (G i z)
    let L : VectorField n := fun z => A z (H z)
    obtain ⟨C, _, hC, _, hFm⟩ := hF K hK hKU
    have hfm : TendstoInMeasure m F atTop L := by
      apply (exists_seq_tendstoInMeasure_atTop_iff fun i => (hFm i).1.aestronglyMeasurable).mpr
      intro σ hσ
      obtain ⟨τ, hτ, hlimG⟩ := ((hlocal K hK hKU).2.2.comp hσ.tendsto_atTop).exists_seq_tendsto_ae
      refine ⟨τ, hτ, ?_⟩
      filter_upwards [hlimG, ae_mono (Measure.restrict_le_self (s := K))
        (IsPStructure.continuous (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))] with z hz hc
      exact (hc.tendsto (H z)).comp hz
    obtain ⟨hL, hF1⟩ := Coefficient.Internal.tendsto_eLpNorm_one_of_bounded_eLpNorm m p.dual F L
      (fun i => (hFm i).1) C hC (fun i => (hFm i).2.1) hfm
    obtain ⟨hv, hvlim⟩ := hval K hK hKU
    have hui (i : ℕ) := ((hu i).1.rawEnergy.memLp_compact hU hK hKU).1
    let dt := testTimeDerivative φ.val
    let dx := testSpatialGradient φ.val
    have hdt : MemLp dt p.dual.q m :=
      Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1 p.dual.q m
    have hdx : MemLp dx ∞ m :=
      Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient φ.property.1 φ.property.2.1 ∞ m
    let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
    have ht := Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_integral_mul_fixed hdt hv hui hvlim
    obtain ⟨hFi, hLi, hs⟩ :=
      Regularity.Internal.LocalEnergy.Weak.tendsto_integral_inner_of_eLpNorm_one_sub m F L dx
        (fun i => (hFm i).1.integrable p.dual.q_one_lt.le) (hL.integrable p.dual.q_one_lt.le) hdx hF1
    have hsplit (w : Point n → ℝ) (J : VectorField n) (hw : MemLp w p.q m)
        (hJ : Integrable (fun z => inner ℝ (A z (J z)) (dx z)) m) :
        (∫ z in U, weakIntegrand A w J φ z) =
          -(∫ z, dt z * w z ∂m) + ∫ z, inner ℝ (A z (J z)) (dx z) ∂m := by
      have hoff (z : Point n) (hz : z ∉ K) : weakIntegrand A w J φ z = 0 :=
        weakIntegrand_eq_zero_of_notMem_tsupport hz
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hoff z (fun hk => hz (hKU hk))),
        ← setIntegral_eq_integral_of_forall_compl_eq_zero hoff]
      have heq : weakIntegrand A w J φ = fun z =>
          -(dt z * w z) + inner ℝ (A z (J z)) (dx z) := by
        funext z
        simp only [weakIntegrand, dt, dx, neg_mul, mul_comm (w z)]
      rw [heq]
      have htInt : Integrable (fun z => -(dt z * w z)) m := (hdt.integrable_mul hw).neg
      calc
        _ = (∫ z, -(dt z * w z) ∂m) + ∫ z, inner ℝ (A z (J z)) (dx z) ∂m :=
          integral_add htInt hJ
        _ = _ := by rw [integral_neg]
    simp_rw [hsplit (u _) (G _) (hui _) (hFi _), hsplit v H hv hLi]
    exact ht.neg.add hs
  refine ⟨H, WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hU henergy MemLp.zero, ?_⟩
  intro φ hφ
  exact ge_of_tendsto (htest φ) (Eventually.of_forall fun i => (hu i).2 φ hφ)

/-- A constant value has zero gradient and zero residual. -/
theorem weakSupersolution_const {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    {A : StructureOperator n} [IsPStructure p ν Λ A] {U : Set (BoundedLimitPoint n)}
    (hU : IsOpen U) (C : ℝ) :
    PParabolic.Coefficient.IsWeakSupersolution p A U (fun _ => C) := by
  have hraw : HasEnergyOnOpen p U (fun _ => C) 0 := by
    refine ⟨aestronglyMeasurable_const, aestronglyMeasurable_const, ?_⟩
    intro D _ hD a b _ _
    let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr
      (hD.isBounded.subset subset_closure).measure_lt_top.ne
    let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    let : IsFiniteMeasure (cylinderMeasure D a b) := inferInstanceAs
      (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
    exact ⟨memLp_const C, MemLp.zero, Eventually.of_forall fun _ =>
      Equation.Internal.LocalEnergy.Weak.weakGradient_const D C⟩
  refine ⟨0, WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hU hraw MemLp.zero, ?_⟩
  intro φ _
  have hz : weakIntegrand A (fun _ => C) 0 φ =ᵐ[volume.restrict U]
      fun z => -C * testTimeDerivative φ.val z := by
    filter_upwards [ae_mono Measure.restrict_le_self (ae_flux_zero p (ν := ν) (Λ := Λ) A)] with z hz
    simp only [weakIntegrand, Pi.zero_apply, hz, inner_zero_left, add_zero]
  have hoff (z : Point n) (hz : z ∉ U) : testTimeDerivative φ.val z = 0 := by
    simp [testTimeDerivative, fderiv_of_notMem_tsupport ℝ (fun ht => hz (φ.property.2.2 ht))]
  simp only [Pi.zero_apply, zero_mul, integral_zero]
  rw [integral_congr_ae hz, integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero hoff,
    Equation.Internal.LocalEnergy.Weak.Renormalized.integral_testTimeDerivative_eq_zero
      (φ.property.1.of_le (by simp)) φ.property.2.1, mul_zero]

end PParabolic.Coefficient.Internal
