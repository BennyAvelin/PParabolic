/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Perron.Coefficient.Vocabulary
public import PParabolic.Coefficient.Wiener.Sufficiency.Difference
import all PParabolic.Supersolutions.Comparison.ContinuousLocalComparison
import PParabolic.Equation.Weak.AveragedResidual.ForwardResidual
import all PParabolic.Equation.Weak.TruncatedEnergy
import PParabolic.Analysis.MeasureTheory.ContinuousAEOrder
import PParabolic.Comparison.DifferenceEnergy.SourcePairing
import PParabolic.FunctionSpaces.Sobolev.Dirichlet.SobolevZeroViews

/-! Local weak comparison on the compactly fitted auxiliary slab. -/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace PParabolic.Coefficient.Internal

open Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure testTimeDerivative testSpatialGradient)
open Equation.Internal.LocalEnergy.Weak
open Equation.Internal.LocalEnergy.Weak.AveragedResidual
open Equation.Internal.LocalEnergy.Weak.Renormalized
open Analysis.Internal (movingTimeAverage)

variable {n : ℕ}

/-- The capped test of the distributional difference uses its actual flux in
the forward averages and in their strong limit. -/
private theorem capped_difference_test {p : Exponent} {D : Set (Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a b d : ℝ} (hab : a < b) (hdb : d < b)
    {w : Space n × ℝ → ℝ} {G F : Space n × ℝ → HilbertVec n}
    (hw : HasEnergyOn p D a b w G) (hF : MemLp F p.dual.q (cylinderMeasure D a b))
    (hres : ∀ φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D a b),
      (∀ z, 0 ≤ φ.val z) →
      (∫ z, w z * testTimeDerivative φ.val z + inner ℝ (F z) (testSpatialGradient φ.val z)
        ∂cylinderMeasure D a b) ≤ 0)
    (k : ℝ) (η : Space n × ℝ → ℝ) (hη : ContDiff ℝ 1 η)
    (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ spaceTimeCylinder D a d)
    (hη01 : ∀ z, 0 ≤ η z ∧ η z ≤ 1) :
    let V := fun y => cappedPositivePart 1 (k - w y)
    let H := fun y => if k - 1 < w y ∧ w y < k then -G y else 0
    Integrable (fun y => cappedPositiveEnergy 1 (k - w y) * testTimeDerivative η y)
      (cylinderMeasure D a b) ∧
    -(∫ y, cappedPositiveEnergy 1 (k - w y) * testTimeDerivative η y ∂cylinderMeasure D a b) +
      (∫ y, inner ℝ (F y) (η y • H y + V y • testSpatialGradient η y)
        ∂cylinderMeasure D a b) ≤ 0 := by
  let μ := (volume.restrict D).prod (volume : Measure ℝ)
  let μc := cylinderMeasure D a b
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μc :=
    inferInstanceAs (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  let s (j : ℕ) : ℝ := ((j : ℝ) + 1)⁻¹
  have hs (j : ℕ) : 0 < s j := by dsimp [s]; positivity
  have hst : Tendsto s atTop (𝓝 0) := by
    have hh : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [s, one_div] using hh
  have hsηb : tsupport η ⊆ spaceTimeCylinder D a b := fun y hy =>
    ⟨(hsη hy).1, (hsη hy).2.1, (hsη hy).2.2.trans hdb⟩
  let V (y : Space n × ℝ) := cappedPositivePart 1 (k - w y)
  let H (y : Space n × ℝ) := if k - 1 < w y ∧ w y < k then -G y else 0
  let g (y : Space n × ℝ) := η y • H y + V y • testSpatialGradient η y
  let W (j : ℕ) := averagedValue (s j) a b w
  let Vj (j : ℕ) (y : Space n × ℝ) := cappedPositivePart 1 (k - W j y)
  let Hj (j : ℕ) (y : Space n × ℝ) := if k - 1 < W j y ∧ W j y < k then
    -averagedGradient (s j) a b G y else 0
  let gj (j : ℕ) (y : Space n × ℝ) := η y • Hj j y + Vj j y • testSpatialGradient η y
  let F₀ (i : Fin n) := sourceTimeExtension a b (fun y => F y i)
  let Fj (j : ℕ) (i : Fin n) (y : Space n × ℝ) :=
    movingTimeAverage (s j) (fun t => F₀ i (y.1,t)) y.2
  obtain ⟨hgm, hgjm, hgt⟩ :=
    HasEnergyOn.Internal.capped_test_gradient_tendsto (hE := hw) hD hDb k 1 zero_lt_one η hη hcη hs hst
  obtain ⟨hti, hEi, htt⟩ :=
    capped_difference_time_limit hDb hab hw k 1 zero_le_one η hη hcη hsηb s hs hst
  have hF₀ (i : Fin n) : MemLp (F₀ i) p.dual.q μ := sourceTimeExtension_memLp _ (hF.eval_piLp i)
  have hFj (j : ℕ) (i : Fin n) : MemLp (Fj j i) p.dual.q μ :=
    memLp_spatialMovingTimeAverage (volume.restrict D) p.dual (hF₀ i) (hs j)
  let U₀ := sourceTimeExtension a b (-w)
  have hU₀ : MemLp U₀ p.q μ := sourceTimeExtension_memLp _ hw.value_memLp.neg
  have hU₁ : Integrable U₀ μ := memLp_one_iff_integrable.mp
    (sourceTimeExtension_memLp _ (memLp_one_iff_integrable.mpr
      (hw.value_memLp.neg.integrable p.q_one_lt.le)))
  have hsign (φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D a b))
      (hφ : ∀ z, 0 ≤ φ.val z) :
      (∫ z, -U₀ z * testTimeDerivative φ.val z + ∑ i, F₀ i z * testSpatialGradient φ.val z i ∂μ) ≤ 0 := by
    have hh := hres φ hφ
    change (∫ z, _ ∂(volume.restrict D).prod (volume.restrict (Ioo a b))) ≤ 0 at hh
    rw [← Measure.restrict_univ (μ := volume.restrict D), Measure.prod_restrict,
      ← integral_indicator (MeasurableSet.univ.prod measurableSet_Ioo)] at hh
    refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans_le hh
    by_cases hz : z ∈ (univ : Set (Space n)) ×ˢ Ioo a b
    · simp only [U₀, F₀, sourceTimeExtension, indicator_of_mem hz, Pi.neg_apply, neg_neg,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · simp only [U₀, F₀, sourceTimeExtension, indicator_of_notMem hz, neg_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hflux (i : Fin n) : Tendsto (fun j => ∫ y, Fj j i y * gj j y i ∂μc)
      atTop (𝓝 (∫ y, F y i * g y i ∂μc)) := by
    apply tendsto_integral_mul_of_strong_pair p (hF.eval_piLp i) (hgm.eval_piLp i)
      (fun j => (hFj j i).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))
      (fun j => (hgjm j).eval_piLp i)
    · exact tendsto_eLpNorm_source_average_sub p.dual (hF.eval_piLp i) hs hst
    · apply tendsto_eLpNorm_of_norm_le_mul hgt (C := 1)
      intro j
      filter_upwards with y
      change ‖(gj j y - g y) i‖ ≤ 1 * ‖gj j y - g y‖
      simpa only [one_mul] using PiLp.norm_apply_le (gj j y - g y) i
      exact fun j => (((hgjm j).sub hgm).eval_piLp i).aestronglyMeasurable
  have htransport (j : ℕ) :=
    cutoff_spatial_pairing_transport D a b η (Vj j) (Hj j) (Fj j) hsηb
  have hfluxi (j : ℕ) (i : Fin n) : Integrable (fun y => Fj j i y * gj j y i) μc :=
    ((hFj j i).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).integrable_mul
      ((hgjm j).eval_piLp i)
  have hlimit (j : ℕ) : (∑ i, ∫ y, Fj j i y * gj j y i ∂μc) =
      ∫ y, ∑ i, Fj j i y * gj j y i ∂μ := by
    rw [(htransport j).2, integral_finsetSum _ (fun i _ => hfluxi j i)]
  have hlimit₀ : (∑ i, ∫ y, F y i * g y i ∂μc) = ∫ y, inner ℝ (F y) (g y) ∂μc := by
    have hi (i : Fin n) : Integrable (fun y => F y i * g y i) μc :=
      (hF.eval_piLp i).integrable_mul (hgm.eval_piLp i)
    rw [← integral_finsetSum _ (fun i _ => hi i)]
    apply integral_congr_ae
    filter_upwards with y
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine ⟨hEi, ?_⟩
  have htotal := htt.neg.add (tendsto_finsetSum Finset.univ (fun i _ => hflux i))
  rw [hlimit₀] at htotal
  apply le_of_tendsto htotal
  filter_upwards [hst.eventually (gt_mem_nhds (sub_pos.mpr hdb))] with j hj
  have hsηj : tsupport η ⊆ spaceTimeCylinder D a (b - s j) := by
    intro y hy
    obtain ⟨hyD, hya, hyd⟩ := hsη hy
    exact ⟨hyD, hya, by linarith only [hyd, hj]⟩
  have havg := averaged_hasEnergyOn hDb hw (hs j) a (b - s j)
  have hcap := HasEnergyOn.Internal.capped_lower (h := havg) hD hDb k 1 zero_lt_one
  have hbV : ∀ y, ‖Vj j y‖ ≤ 1 := by
    intro y
    exact (Real.norm_of_nonneg (le_min zero_le_one (le_max_right _ _))).trans_le (min_le_left _ _)
  have hid (r : ℝ) : |deriv (id : ℝ → ℝ) r| ≤ 1 := by simp
  have hfE := nonlinearTest_memLp hD hDb hcap 1 (Eventually.of_forall hbV)
    η hη hcη hsηj id contDiff_id hid
  have hfG := nonlinearTest_spatialDistribution hD hDb hcap 1 (Eventually.of_forall hbV)
    η hη hcη hsηj id contDiff_id hid
  let f := nonlinearValue η id (Vj j)
  have hf0 (y : Space n × ℝ) : 0 ≤ f y :=
    mul_nonneg (hη01 y).1 (le_min zero_le_one (le_max_right _ _))
  have hf1 (y : Space n × ℝ) : ‖f y‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hf0 y)]
    exact (mul_le_of_le_one_left (le_min zero_le_one (le_max_right _ _)) (hη01 y).2).trans
      (min_le_left _ _)
  have hQj := memLp_forwardDifferenceQuotient hU₀ (s j)
  have hresj (φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D a (b - s j)))
      (hφ : ∀ y, 0 ≤ φ.val y) := by
    have hh := (forwardDifference_forced_residual p U₀ F₀ 0 hU₀ hU₁ hF₀ MemLp.zero
      (fun φ hφ => by simpa only [Pi.zero_apply, zero_mul, sub_zero] using hsign φ hφ)
      (hs j) φ hφ).2.2.2
    simpa only [Pi.zero_apply, integral_zero, movingTimeAverage, smul_zero, zero_mul, sub_zero] using hh
  have hg_eq : nonlinearGradient η id (Vj j) (Hj j) = gj j := by
    funext y
    simp only [nonlinearGradient, id_eq, deriv_id, mul_one, gj]
  have htest := Wiener.LocalEnergy.Weak.Testing.bounded_test_residual_nonpos p D hD a (b - s j) _ _ hQj (hFj j) hresj
    (tsupport η) hcη hsηj f (gj j) (nonlinearValue_support η id (Vj j))
    hfE.1.aestronglyMeasurable 1 hf1 hf0
    (hg_eq ▸ hfE.2) (hg_eq ▸ hfG)
  have hTi : Integrable (fun y => -(forwardDifferenceQuotient (s j)
      (sourceTimeExtension a b w) y * Vj j y * η y)) μ := (hti j).neg
  have hSi : Integrable (fun y => ∑ i, Fj j i y * gj j y i) μ :=
    (htransport j).1.mp (integrable_finsetSum Finset.univ (fun i _ => hfluxi j i))
  rw [hlimit, ← integral_neg, ← integral_add hTi hSi]
  refine (le_of_eq (integral_congr_ae (Eventually.of_forall fun y => ?_))).trans htest.2.2
  have hneg : forwardDifferenceQuotient (s j) U₀ y =
      -forwardDifferenceQuotient (s j) (sourceTimeExtension a b w) y := by
    have he (z : Space n × ℝ) :
        sourceTimeExtension a b (-w) z = -sourceTimeExtension a b w z := by
      by_cases hz : z ∈ (univ : Set (Space n)) ×ˢ Ioo a b
      · simp only [sourceTimeExtension, indicator_of_mem hz, Pi.neg_apply]
      · simp only [sourceTimeExtension, indicator_of_notMem hz, neg_zero]
    simp only [U₀, forwardDifferenceQuotient, he]
    ring
  rw [hneg]
  change _ = _ + ∑ i, Fj j i y * gj j y i
  dsimp only [f, nonlinearValue, id_eq, Vj, W]
  ring

/-- Compact support in the open time interval gives a strict upper margin for the averages. -/
private theorem exists_time_support_margin {b T : ℝ} (hbt : b < T) {ρ : ℝ → ℝ}
    (hcρ : HasCompactSupport ρ) (hsρ : tsupport ρ ⊆ Ioo b T) :
    ∃ c < T, tsupport ρ ⊆ Ioo b c := by
  by_cases hne : (tsupport ρ).Nonempty
  · have hsup := hcρ.isCompact.sSup_mem hne
    obtain ⟨c, hsc, hcT⟩ := exists_between (hsρ hsup).2
    exact ⟨c, hcT, fun t ht =>
      ⟨(hsρ ht).1, (le_csSup hcρ.isCompact.bddAbove ht).trans_lt hsc⟩⟩
  · exact ⟨b, hbt, fun t ht => (hne ⟨t, ht⟩).elim⟩

set_option linter.unusedVariables false in
/-- Continuous weak order on a compactly fitted slab, with an allowed constant
discrepancy on the parabolic boundary. -/
theorem _root_.PParabolic.Coefficient.Internal.localWeakDifferenceTest
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b T : ℝ) (hbt : b < T) (hfit : closure D ×ˢ Icc b T ⊆ U)
    (u v : Space n × ℝ → ℝ) (Gu Gv : Space n × ℝ → HilbertVec n)
    (huc : ContinuousOn u U) (hvc : ContinuousOn v U)
    (δ : ℝ) (horder : ∀ z ∈ parabolicBoundary D b T, u z ≤ v z + δ)
    (hu : PParabolic.Coefficient.IsWeakSubsolutionWith p A U u Gu)
    (hv : PParabolic.Coefficient.IsWeakSolutionWith p A U v Gv) :
    ∀ z ∈ spaceTimeCylinder D b T, u z ≤ v z + δ := by
  let Q := spaceTimeCylinder D b T
  let C := closure D ×ˢ Icc b T
  let μ := cylinderMeasure D b T
  let V : Space n × ℝ → ℝ := fun z => v z + δ
  have hDcompact : IsCompact (closure D) := hDb.isCompact_closure
  have hQC : Q ⊆ C := fun _ hz => ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
  have hQopen : IsOpen Q := hD.prod isOpen_Ioo
  have hμ : μ = volume.restrict Q := Measure.prod_restrict D (Ioo b T)
  have hμvol : μ ≤ volume := hμ.symm ▸ Measure.restrict_le_self
  have huC : ContinuousOn u C := huc.mono hfit
  have hVC : ContinuousOn V C := (hvc.mono hfit).add continuousOn_const
  have hvV : PParabolic.Coefficient.IsWeakSolutionWith p A U V Gv := hv.add_const δ
  intro z hz
  change u z ≤ V z
  by_contra! hbad
  let ε := (u z - V z) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hbad)
  have hzε : ε < u z - V z := half_lt_self (sub_pos.mpr hbad)
  obtain ⟨χ, hχ, hcχ, hsχ, hχ01, hone, hcut⟩ :=
    Wiener.Comparison.exists_smooth_discrepancy_cutoff_with_flux_zero
      D hD hDb b T u V huC hVC horder ε hε
  obtain ⟨s, hbs, _, hbottom⟩ :=
    Supersolutions.Internal.Comparison.exists_positive_discrepancy_bottom_gap
      D hD hDb b T hbt u V huC hVC horder ε hε
  let F : Space n × ℝ → HilbertVec n := fun y => A y (Gu y) - A y (Gv y)
  have huE := hu.1.rawEnergy.2.2 D hD hDcompact b T hbt hfit
  have hvE := hvV.1.rawEnergy.2.2 D hD hDcompact b T hbt hfit
  have hw := hasEnergyOn_sub hD hDb hvE huE
  have hF : MemLp F p.dual.q μ := (memLp_flux p (ν := ν) (Λ := Λ) A
    hμvol huE.gradient_memLp).sub
    (memLp_flux p (ν := ν) (Λ := Λ) A hμvol hvE.gradient_memLp)
  have huQ := hu.restrict hQopen (hQC.trans hfit)
  have hvQ := hvV.restrict hQopen (hQC.trans hfit)
  have hres (φ : Analysis.smoothTestSubmodule Q) (hφ : ∀ y, 0 ≤ φ.val y) :
      (∫ y, (V y - u y) * testTimeDerivative φ.val y +
        inner ℝ (F y) (testSpatialGradient φ.val y) ∂μ) ≤ 0 := by
    have huφ : (∫ y in Q, Coefficient.weakIntegrand A u Gu φ y) ≤ 0 := by
      simpa only [Pi.zero_apply, zero_mul, integral_zero] using huQ.2 φ hφ
    have hvφ : (∫ y in Q, Coefficient.weakIntegrand A V Gv φ y) = 0 := by
      simpa only [Pi.zero_apply, zero_mul, integral_zero] using hvQ.2 φ
    have he (y : Space n × ℝ) :
        (V y - u y) * testTimeDerivative φ.val y +
          inner ℝ (F y) (testSpatialGradient φ.val y) =
        Coefficient.weakIntegrand A u Gu φ y - Coefficient.weakIntegrand A V Gv φ y := by
      dsimp only [Coefficient.weakIntegrand, F]
      rw [inner_sub_left]
      ring
    simp_rw [hμ, he]
    rw [integral_sub (huQ.1.integrableTests φ) (hvQ.1.integrableTests φ), hvφ, sub_zero]
    exact huφ
  let f : Space n × ℝ → ℝ := fun y => χ y.1 * cappedPositiveEnergy 1 (u y - V y - ε)
  let E : ℝ → ℝ := fun t => ∫ x in D, f (x,t)
  have hfC : ContinuousOn f C := (hχ.continuous.comp continuous_fst).continuousOn.mul
    ((cappedPositiveEnergy_contDiff 1).continuous.comp_continuousOn
      ((huC.sub hVC).sub continuousOn_const))
  have hfi : Integrable f μ := by
    rw [hμ]
    exact (hfC.integrableOn_compact (hDcompact.prod isCompact_Icc)).mono_set hQC
  have hEi : Integrable E (volume.restrict (Ioo b T)) := hfi.integral_prod_right
  have hE0 : ∀ t ∈ Ioo b s, E t = 0 := by
    intro t ht
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    have hbelow := hbottom (x,t) ⟨subset_closure hx, ht.1.le, ht.2.le⟩
    change χ x * cappedPositiveEnergy 1 (u (x,t) - V (x,t) - ε) = 0
    rw [cappedPositiveEnergy_eq_zero_of_nonpos zero_le_one (sub_nonpos.mpr hbelow.le), mul_zero]
  have hdis (ρ : ℝ → ℝ) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hcρ : HasCompactSupport ρ)
      (hsρ : tsupport ρ ⊆ Ioo b T) (hρ01 : ∀ t, 0 ≤ ρ t ∧ ρ t ≤ 1) :
      -(∫ t in Ioo b T, E t * deriv ρ t) ≤ 0 := by
    obtain ⟨c, hcT, hsρc⟩ := exists_time_support_margin hbt hcρ hsρ
    let η := Trace.productTest χ ρ
    have hη := Trace.contDiff_productTest hχ hρ
    have hcη := Trace.hasCompactSupport_productTest hcχ hcρ
    have hsη : tsupport η ⊆ spaceTimeCylinder D b c := fun y hy =>
      ⟨hsχ (Trace.tsupport_productTest hy).1, hsρc (Trace.tsupport_productTest hy).2⟩
    have hη01 (y : Space n × ℝ) : 0 ≤ η y ∧ η y ≤ 1 :=
      ⟨mul_nonneg (hχ01 y.1).1 (hρ01 y.2).1,
        (mul_le_of_le_one_right (hχ01 y.1).1 (hρ01 y.2).2).trans (hχ01 y.1).2⟩
    obtain ⟨hJi, hineq⟩ := capped_difference_test hD hDb hbt hcT hw hF hres
      (-ε) η (hη.of_le (by simp)) hcη hsη hη01
    have hgap (y : Space n × ℝ) : -ε - (V y - u y) = u y - V y - ε := by ring
    simp only [hgap] at hJi hineq
    have hflux : 0 ≤
        ∫ y, inner ℝ (F y)
          (η y • (if -ε - 1 < V y - u y ∧ V y - u y < -ε then -(Gv y - Gu y) else 0) +
            cappedPositivePart 1 (u y - V y - ε) • testSpatialGradient η y) ∂μ := by
      apply integral_nonneg_of_ae
      filter_upwards [hμ.symm ▸ ae_restrict_mem hQopen.measurableSet,
        ae_mono hμvol (IsPStructure.strictMono p ν Λ (𝒜 := A))] with y hy hm
      rw [inner_add_right, inner_smul_right, inner_smul_right,
        Trace.productTest_spatialGradient hχ hρ, inner_smul_right, mul_left_comm
          (cappedPositivePart 1 (u y - V y - ε)) (ρ y.2),
        hcut 1 zero_lt_one y (hQC hy) (F y), mul_zero, add_zero]
      apply mul_nonneg (hη01 y).1
      split_ifs
      · rw [neg_sub]
        by_cases he : Gu y = Gv y
        · rw [he, sub_self, inner_zero_right]
        · exact (hm _ _ he).le
      · rw [inner_zero_right]
    have htime := (le_add_of_nonneg_right hflux).trans hineq
    have htimeEq (y : Space n × ℝ) :
        cappedPositiveEnergy 1 (u y - V y - ε) * testTimeDerivative η y = f y * deriv ρ y.2 := by
      rw [Trace.productTest_timeDerivative hχ hρ]
      dsimp only [f]
      ring
    simp_rw [htimeEq] at hJi htime
    change -(∫ y, f y * deriv ρ y.2 ∂(volume.restrict D).prod (volume.restrict (Ioo b T))) ≤ 0 at htime
    rw [integral_prod_symm _ hJi] at htime
    simpa only [E, integral_mul_const] using htime
  have hEnp := Wiener.Comparison.ae_nonpos_of_time_distribution_bottom_zero hbs hEi hE0 hdis
  have hmass : (∫ y, f y ∂μ) ≤ 0 := by
    change (∫ y, f y ∂(volume.restrict D).prod (volume.restrict (Ioo b T))) ≤ 0
    rw [integral_prod_symm _ hfi]
    exact integral_nonpos_of_ae hEnp
  have hf0 (y : Space n × ℝ) : 0 ≤ f y :=
    mul_nonneg (hχ01 y.1).1 (cappedPositiveEnergy_nonneg zero_le_one _)
  have hzero := (integral_eq_zero_iff_of_nonneg hf0 hfi).mp
    (le_antisymm hmass (integral_nonneg hf0))
  rw [hμ] at hzero
  have hfz := Measure.eqOn_open_of_ae_eq hzero hQopen (hfC.mono hQC) continuousOn_const hz
  have hχz : χ z.1 = 1 := (hone z (hQC hz) hzε.le).self_of_nhds
  change χ z.1 * cappedPositiveEnergy 1 (u z - V z - ε) = 0 at hfz
  rw [hχz, one_mul] at hfz
  exact (Supersolutions.Internal.Comparison.cappedPositiveEnergy_pos zero_lt_one
    (sub_pos.mpr hzε)).ne' hfz

open FunctionSpaces (ValueLp spatialMeasure DirichletSpace)
open FunctionSpaces.Evolution (Time ClosedTime HPath DirichletDual timeMeasure initialTime timeSliceMeasure)
open FunctionSpaces.Internal.Evolution (SourceValueInclusion HasDistributionalTimeDerivative
  source_truncated_chain_rule)
open Analysis.Internal.Analysis (positivePartEnergy_eq_zero_iff positivePartEnergy_nonneg)

/-- Continuity on a compact slab gives the literal value in the pivot at every closed time. -/
private theorem exists_identified_closed_path {D : Set (Space n)} {b T : ℝ}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {u : Space n × ℝ → ℝ}
    (hu : ContinuousOn u (closure D ×ˢ Icc b T)) :
    ∃ P : HPath D b T, ∀ t : ClosedTime b T, IsIdentifiedSlice u P t := by
  let μ := spatialMeasure D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hK := hDb.isCompact_closure.prod (isCompact_Icc (a := b) (b := T))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hu
  have hm (t : ClosedTime b T) : MemLp (fun x => u (x, t.val)) 2 μ := by
    have hc : ContinuousOn (fun x : Space n => u (x, t.val)) (closure D) :=
      hu.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hx => ⟨hx, t.property⟩)
    exact MemLp.of_bound
      ((hc.mono subset_closure).aestronglyMeasurable hD.measurableSet) M
      ((ae_restrict_mem hD.measurableSet).mono fun x hx =>
        hM (x, t.val) ⟨subset_closure hx, t.property⟩)
  let P (t : ClosedTime b T) := (hm t).toLp (fun x => u (x, t.val))
  have hP (t : ClosedTime b T) :
      (P t : Space n → ℝ) =ᵐ[μ] fun x => u (x, t.val) := (hm t).coeFn_toLp
  have hC : Continuous P := by
    rw [Metric.continuous_iff]
    intro t ε hε
    let C : ℝ := (measureUnivNNReal μ : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹
    have hC₀ : 0 ≤ C := Real.rpow_nonneg (by positivity) _
    let r := ε / (C + 1)
    have hr : 0 < r := div_pos hε (by linarith only [hC₀])
    obtain ⟨d, hd, hclose⟩ := Metric.uniformContinuousOn_iff.mp
      (hK.uniformContinuousOn_of_continuous hu) r hr
    refine ⟨d, hd, fun s hs => ?_⟩
    have hbd : ∀ᵐ x ∂μ, ‖(P s - P t) x‖ ≤ r := by
      filter_upwards [ae_restrict_mem hD.measurableSet, Lp.coeFn_sub (P s) (P t),
        hP s, hP t] with x hx hsub hxs hxt
      rw [hsub, Pi.sub_apply, hxs, hxt, ← dist_eq_norm]
      exact (hclose (x,s.val) ⟨subset_closure hx, s.property⟩
        (x,t.val) ⟨subset_closure hx, t.property⟩
        (by rw [dist_prod_same_left]; exact hs)).le
    rw [dist_eq_norm]
    exact (Lp.norm_le_of_ae_bound hr.le hbd).trans_lt (by
      change C * r < ε
      have he : r * (C + 1) = ε := div_mul_cancel₀ _ (by linarith only [hC₀])
      linarith only [he, hr])
  exact ⟨⟨P, hC⟩, fun t => (hP t).symm⟩

/-- Positive slices with nonpositive continuous lateral values have a common
zero-trace Bochner representative for the value and the strict gradient mask. -/
private theorem positive_lateral_profile {p : Exponent} {D : Set (Space n)} {b T : ℝ}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {w : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hw : HasEnergyOn p D b T w G) (hc : ContinuousOn w (closure D ×ˢ Icc b T))
    (hside : ∀ z ∈ frontier D ×ˢ Icc b T, w z ≤ 0) :
    HasZeroLateralProfileOn p hD (Ioo b T) (fun z => max (w z) 0)
      (fun z => if 0 < w z then G z else 0) := by
  classical
  let μ := spatialMeasure D
  let ν := (volume : Measure ℝ).restrict (Ioo b T)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let V (z : Space n × ℝ) := max (w z) 0
  let K (z : Space n × ℝ) := if 0 < w z then G z else 0
  have hV : MemLp V p.q (cylinderMeasure D b T) :=
    (LipschitzWith.id.max_const (0 : ℝ)).comp_memLp (max_self 0) hw.value_memLp
  have hK : MemLp K p.q (cylinderMeasure D b T) :=
    FunctionSpaces.Internal.SobolevTruncation.memLp_levelGradient hw.value_memLp.aestronglyMeasurable hw.gradient_memLp 0
  obtain ⟨v, hv, hvs⟩ := Analysis.Internal.exists_lp_sections (μ := μ) (ν := ν) p V hV
  obtain ⟨g, hg, hgs⟩ := Analysis.Internal.exists_lp_sections (μ := μ) (ν := ν) p K hK
  let y (t : ℝ) : FunctionSpaces.SobolevLpPair p D := WithLp.toLp p.q (v t, g t)
  have hy : MemLp y p.q ν := memLp_prodLp_iff.mpr ⟨hv, hg⟩
  have hzero : ∀ᵐ t ∂ν, y t ∈ FunctionSpaces.zeroTraceGraph p hD := by
    filter_upwards [hw.weakGradient, Analysis.Internal.ae_memLp_sections p hw.value_memLp,
      Analysis.Internal.ae_memLp_sections p hw.gradient_memLp, ae_restrict_mem measurableSet_Ioo,
      hvs, hgs] with t ht hwt hGt htime htV htG
    let wt : FunctionSpaces.W1pFunction D p.q :=
      ⟨fun x => w (x,t), fun x i => G (x,t) i, hwt, fun i => hGt.eval_piLp i, ht⟩
    have hct : ContinuousOn wt.toFun (closure D) :=
      hc.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hx => ⟨hx, Ioo_subset_Icc_self htime⟩)
    obtain ⟨zt, hzt, hzg⟩ :=
      Equation.Internal.LocalEnergy.Weak.exists_w10p_positivePart_of_continuous_boundary_nonpos
        p hD hDb wt hct (fun x hx => hside (x,t) ⟨hx, Ioo_subset_Icc_self htime⟩)
    refine ⟨zt, ?_, ?_⟩
    · exact htV.trans (EventuallyEq.of_eq hzt.symm)
    · exact htG.trans (Eventually.of_forall fun x => by
        change K (x,t) = HilbertVec.ofVec (zt.grad x)
        rw [hzg]
        apply PiLp.ext
        intro i
        by_cases hx : 0 < w (x,t) <;> simp [K, wt, hx])
  let Z (t : ℝ) : SobolevZero p hD :=
    if ht : y t ∈ FunctionSpaces.zeroTraceGraph p hD then ⟨y t, ht⟩ else 0
  have hZ : (fun t => (Z t).val) =ᵐ[ν] y := hzero.mono fun t ht => by simp [Z, ht]
  have hZm : AEStronglyMeasurable Z ν :=
    (Topology.IsEmbedding.aestronglyMeasurable_comp_iff Topology.IsEmbedding.subtypeVal).mp
      (hy.aestronglyMeasurable.congr hZ.symm)
  refine ⟨Z, hy.congr_norm hZm (hZ.symm.fun_comp norm), ?_⟩
  filter_upwards [hZ, hvs, hgs] with t ht hvt hgt
  exact ⟨by rw [ht]; exact hvt, by rw [ht]; exact hgt⟩

set_option linter.unusedVariables false in
/-- In dimension at least two and the Wiener exponent range, two continuous homogeneous structural
weak solutions on an open set give energy paths and a positive-part comparison on each enclosed
slab with bounded open base and ordered shifted parabolic boundary values. -/
theorem _root_.PParabolic.Coefficient.Internal.localHomogeneousDifferenceTest
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b T : ℝ) (hbt : b < T) (hfit : closure D ×ˢ Icc b T ⊆ U)
    (u v : Space n × ℝ → ℝ) (Gu Gv : Space n × ℝ → HilbertVec n)
    (huc : ContinuousOn u U) (hvc : ContinuousOn v U)
    (δ : ℝ) (horder : ∀ z ∈ parabolicBoundary D b T, u z ≤ v z + δ)
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A U u Gu)
    (hv : PParabolic.Coefficient.IsWeakSolutionWith p A U v Gv) :
    (∃ henergy : IsEnergyExponent n p, ∃ (Pu Pv : HPath D b T)
        (zu zv : Time b T → Sobolev p hD) (du dv : Time b T → DirichletDual hn p hD hDb),
      IsFullEnergyOn hn p hD hDb henergy u Gu Pu zu du ∧
      IsFullEnergyOn hn p hD hDb henergy v Gv Pv zv dv ∧
      (∀ t : ClosedTime b T, IsIdentifiedSlice u Pu t ∧ IsIdentifiedSlice v Pv t) ∧
      HasZeroLateralProfileOn p hD (Ioo b T) (differenceExcess (fun z => v z + δ) u 0)
        (differenceExcessGradient (fun z => v z + δ) u Gv Gu 0) ∧
      ∀ᵐ x ∂volume.restrict D, u (x,b) ≤ v (x,b) + δ) ∧
    ∀ z ∈ spaceTimeCylinder D b T, u z ≤ v z + δ := by
  let μ := spatialMeasure D
  let τ := timeMeasure b T
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have henergy := hp.isEnergyExponent hn p
  let hp' := (isEnergyExponent_iff n p).mp henergy
  have hDc := hDb.isCompact_closure
  have huC := huc.mono hfit
  have hvC := hvc.mono hfit
  obtain ⟨Pu, hPu⟩ := exists_identified_closed_path hD hDb huC
  obtain ⟨Pv, hPv⟩ := exists_identified_closed_path hD hDb hvC
  obtain ⟨zu, du, hEu, hdu⟩ := hu.exists_fullEnergyOn (hn := hn) (ho := hD) (hb := hDb)
    (hp := henergy) (ν := ν) (Λ := Λ) hDc hbt hfit Pu
    (Eventually.of_forall fun t => hPu (Time.toClosed t))
  obtain ⟨zv, dv, hEv, hdv⟩ := hv.exists_fullEnergyOn (hn := hn) (ho := hD) (hb := hDb)
    (hp := henergy) (ν := ν) (Λ := Λ) hDc hbt hfit Pv
    (Eventually.of_forall fun t => hPv (Time.toClosed t))
  let V (z : Space n × ℝ) := v z + δ
  let g (z : Space n × ℝ) := u z - V z
  let G (z : Space n × ℝ) := Gu z - Gv z
  have hVC : ContinuousOn V (closure D ×ˢ Icc b T) := hvC.add continuousOn_const
  have huE := hu.1.rawEnergy.2.2 D hD hDc b T hbt hfit
  have hvE := (hv.add_const δ).1.rawEnergy.2.2 D hD hDc b T hbt hfit
  have hgE : HasEnergyOn p D b T g G := hasEnergyOn_sub hD hDb huE hvE
  have hgC : ContinuousOn g (closure D ×ˢ Icc b T) := huC.sub hVC
  have hside : ∀ z ∈ frontier D ×ˢ Icc b T, g z ≤ 0 := fun z hz =>
    sub_nonpos.mpr (horder z (Or.inr hz))
  obtain ⟨Z, hZ, hZid⟩ := positive_lateral_profile hD hDb hgE hgC hside
  have hbottom : ∀ᵐ x ∂μ, u (x,b) ≤ V (x,b) := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    exact horder (x,b) (Or.inl ⟨subset_closure hx, rfl⟩)
  refine ⟨⟨henergy, Pu, Pv, zu, zv, du, dv, hEu.toIsFullEnergyOn, hEv.toIsFullEnergyOn,
    fun t => ⟨hPu t, hPv t⟩, ⟨Z, hZ, ?_⟩, hbottom⟩, ?_⟩
  · simpa only [differenceExcess, differenceExcessGradient, g, G, V, sub_zero] using hZid
  let e := SobolevZero.Internal.dirichletSpaceEquiv hn p hD hDb
  let W (t : Time b T) := e (Z t.val)
  have hW : MemLp W p.q τ := e.toContinuousLinearMap.comp_memLp' (Trace.memLp_on_time hZ)
  let J : SourceValueInclusion hn p hD hDb :=
    ⟨FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp',
      DirichletSpace.toValueLp_ae hp'⟩
  let P : HPath D b T := Pu - Pv
  let d (t : Time b T) := du t - dv t
  let hkLp : MemLp (fun _ : Space n => δ) 2 μ := memLp_const δ
  let k : ValueLp D := hkLp.toLp _
  have hk : (k : Space n → ℝ) =ᵐ[μ] fun _ => δ := hkLp.coeFn_toLp
  have hP (t : ClosedTime b T) :
      (P t : Space n → ℝ) =ᵐ[μ] fun x => u (x,t.val) - v (x,t.val) :=
    (Lp.coeFn_sub (Pu t) (Pv t)).trans ((hPu t).symm.sub (hPv t).symm)
  have hgP (t : ClosedTime b T) :
      ((P t - k : ValueLp D) : Space n → ℝ) =ᵐ[μ] fun x => g (x,t.val) := by
    filter_upwards [Lp.coeFn_sub (P t) k, hP t, hk] with x hs hx hδ
    rw [hs, Pi.sub_apply, hx, hδ]
    dsimp only [g, V]
    ring
  have hduLp : MemLp du p.dual.q τ := by rw [Exponent.dual_q]; exact hEu.full.2.1
  have hdvLp : MemLp dv p.dual.q τ := by rw [Exponent.dual_q]; exact hEv.full.2.1
  have hd : MemLp d p.dual.q τ := hduLp.sub hdvLp
  have hdP : HasDistributionalTimeDerivative hn p hD hDb hp' P d :=
    hEu.full.2.2.2.sub hp' hEv.full.2.2.2 hduLp hdvLp
  have hZtime := (ae_restrict_iff_subtype measurableSet_Ioo).mp hZid
  have hshared : ∀ᵐ t ∂τ, J.toValue (W t) = Lp.posPart (P.interior t - k) := by
    filter_upwards [hZtime] with t ht
    apply Lp.ext
    refine (J.value_ae (W t)).trans (ht.1.trans ?_)
    filter_upwards [Lp.coeFn_posPart (P.interior t - k), hgP (Time.toClosed t)] with x hs hx
    rw [hs]
    exact (congrArg (fun r : ℝ => max r 0) hx).symm
  obtain ⟨E, _, _, _, _, _, hEinc, hEpoint⟩ :=
    source_truncated_chain_rule hbt J P k hd hW hdP hshared
  let Fu (z : Space n × ℝ) := A z (Gu z)
  let Fv (z : Space n × ℝ) := A z (Gv z)
  have hμle : cylinderMeasure D b T ≤ volume := by
    have heq : cylinderMeasure D b T = volume.restrict (spaceTimeCylinder D b T) :=
      Measure.prod_restrict D (Ioo b T)
    rw [heq]
    exact Measure.restrict_le_self
  have hFu : MemLp Fu p.dual.q (cylinderMeasure D b T) :=
    memLp_flux p (ν := ν) (Λ := Λ) A hμle huE.gradient_memLp
  have hFv : MemLp Fv p.dual.q (cylinderMeasure D b T) :=
    memLp_flux p (ν := ν) (Λ := Λ) A hμle hvE.gradient_memLp
  have hmon : ∀ᵐ t ∂τ, ∀ᵐ x ∂μ,
      ∀ a c : HilbertVec n, a ≠ c →
        0 < inner ℝ (A (x,t.val) a - A (x,t.val) c) (a - c) :=
    (ae_restrict_iff_subtype measurableSet_Ioo).mp
      (ae_spatial_sections (ae_mono hμle (IsPStructure.strictMono p ν Λ (𝒜 := A))))
  have hpair : ∀ᵐ t ∂τ, d t (W t) ≤ 0 := by
    filter_upwards [hdu, hdv, hmon, hZtime,
      (ae_restrict_iff_subtype measurableSet_Ioo).mp (Analysis.Internal.ae_memLp_sections p.dual hFu),
      (ae_restrict_iff_subtype measurableSet_Ioo).mp (Analysis.Internal.ae_memLp_sections p.dual hFv)]
      with t hut hvt hmt hzt hFut hFvt
    let grad := (W t).gradientLp
    have hgrad : MemLp (grad : Space n → HilbertVec n) p.q μ := Lp.memLp grad
    have hiu := Comparison.Internal.integrable_inner_of_dual_memLp μ p hFut hgrad
    have hiv := Comparison.Internal.integrable_inner_of_dual_memLp μ p hFvt hgrad
    have hflux : 0 ≤ ∫ x, inner ℝ (Fu (x,t.val) - Fv (x,t.val)) (grad x) ∂μ := by
      apply integral_nonneg_of_ae
      filter_upwards [hmt, hzt.2] with x hx hz
      change grad x = (if 0 < g (x,t.val) then G (x,t.val) else 0) at hz
      change 0 ≤ inner ℝ (Fu (x,t.val) - Fv (x,t.val)) (grad x)
      rw [hz]
      split_ifs
      · by_cases he : Gu (x,t.val) = Gv (x,t.val)
        · simp only [G, he, sub_self, inner_zero_right, le_refl]
        · exact (hx _ _ he).le
      · rw [inner_zero_right]
    simp only [inner_sub_left, integral_sub hiu hiv] at hflux
    change (du t - dv t) (W t) ≤ 0
    simp only [sub_apply, hut (W t), hvt (W t), Pi.zero_apply,
      zero_mul, integral_zero, zero_sub]
    exact sub_nonpos.mpr (neg_le_neg (sub_nonneg.mp hflux))
  have horderTime (t : ClosedTime b T) : ∀ᵐ x ∂μ, u (x,t.val) ≤ V (x,t.val) := by
    have hinit : E b = 0 := by
      have he := hEpoint (initialTime hbt)
      change E b = _ at he
      rw [he, positivePartEnergy_eq_zero_iff]
      filter_upwards [hP (initialTime hbt), hk, hbottom] with x hx hkx hb
      rw [hx, hkx]
      change u (x,b) - v (x,b) ≤ δ
      exact sub_le_iff_le_add.mpr (by simpa only [V, add_comm] using hb)
    have htE := hEinc (initialTime hbt) t t.property.1
    change E t.val - E b = _ at htE
    rw [hinit, sub_zero] at htE
    have hle : E t.val ≤ 0 := htE.trans_le
      (integral_nonpos_of_ae (ae_mono Measure.restrict_le_self hpair))
    have hz : Analysis.Internal.Analysis.positivePartEnergy (P t) k = 0 :=
      le_antisymm ((hEpoint t).symm.trans_le hle) (positivePartEnergy_nonneg (P t) k)
    filter_upwards [(positivePartEnergy_eq_zero_iff _ _).mp hz, hP t, hk] with x hx hpx hkx
    rw [hpx, hkx] at hx
    exact (sub_le_iff_le_add.mp hx).trans_eq (add_comm δ _)
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  let s : ClosedTime b T := ⟨t, Ioo_subset_Icc_self ht⟩
  have hslice {f : Space n × ℝ → ℝ}
      (hf : ContinuousOn f (closure D ×ˢ Icc b T)) :
      ContinuousOn (fun y : Space n => f (y,t)) D :=
    hf.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hy => ⟨subset_closure hy, s.property⟩)
  exact Analysis.leOn_of_continuousOn_of_ae_le hD (hslice huC) (hslice hVC) (horderTime s) x hx

/-- For two functions continuous on the closed slab over a bounded open base, parabolic boundary
order gives an interior slab about each point with arbitrarily small boundary error. -/
private theorem exists_interior_slab_of_boundary_order
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b T : ℝ) (hbt : b < T) (u v : Space n × ℝ → ℝ)
    (huC : ContinuousOn u (closure D ×ˢ Icc b T))
    (hvC : ContinuousOn v (closure D ×ˢ Icc b T))
    (horder : ∀ y ∈ parabolicBoundary D b T, u y ≤ v y) :
    ∀ z ∈ spaceTimeCylinder D b T, ∀ ε > (0 : ℝ),
      ∃ (E : Set (Space n)) (s t : ℝ), IsOpen E ∧ IsCompact (closure E) ∧ s < t ∧
        closure E ×ˢ Icc s t ⊆ spaceTimeCylinder D b T ∧ z ∈ spaceTimeCylinder E s t ∧
        ∀ y ∈ parabolicBoundary E s t, u y ≤ v y + ε := by
  intro z hz ε hε
  let K := (closure D ×ˢ Icc b T) ∩ (fun y => u y - v y) ⁻¹' Ici ε
  obtain ⟨hK, hKD⟩ :=
    Supersolutions.Internal.Comparison.positive_discrepancy_compact
      D hD hDb b T u v huC hvC horder ε hε
  have hproj : Prod.fst '' K ∪ {z.1} ⊆ D :=
    union_subset (by rintro _ ⟨y, hy, rfl⟩; exact (hKD hy).1)
      (singleton_subset_iff.mpr hz.1)
  obtain ⟨E, hE, hprojE, hED, hEc⟩ := exists_open_between_and_isCompact_closure
    ((hK.image continuous_fst).union (isCompact_singleton (x := z.1))) hD hproj
  obtain ⟨a, hba, _, hbottom⟩ :=
    Supersolutions.Internal.Comparison.exists_positive_discrepancy_bottom_gap
      D hD hDb b T hbt u v huC hvC horder ε hε
  obtain ⟨s, hbs, hs⟩ := exists_between (lt_min hba hz.2.1)
  obtain ⟨t, hzt, htT⟩ := exists_between hz.2.2
  have hsa : s < a := hs.trans_le (min_le_left _ _)
  have hsz : s < z.2 := hs.trans_le (min_le_right _ _)
  have hfit : closure E ×ˢ Icc s t ⊆ spaceTimeCylinder D b T :=
    fun _ hy => ⟨hED hy.1, hbs.trans_le hy.2.1, hy.2.2.trans_lt htT⟩
  refine ⟨E, s, t, hE, hEc, hsz.trans hzt, hfit,
    ⟨hprojE (Or.inr (mem_singleton z.1)), hsz, hzt⟩, ?_⟩
  intro y hy
  rcases hy with hy | hy
  · have hys : y.2 = s := hy.2
    have hgap := hbottom y ⟨subset_closure (hED hy.1),
      hys.symm ▸ hbs.le, hys.symm ▸ hsa.le⟩
    exact (sub_lt_iff_lt_add.mp hgap).le.trans_eq (add_comm ε (v y))
  · by_contra! hbad
    have hyQ := hfit ⟨frontier_subset_closure hy.1, hy.2⟩
    have hyK : y ∈ K := ⟨⟨subset_closure hyQ.1, Ioo_subset_Icc_self hyQ.2⟩,
      (le_sub_iff_add_le.mpr ((add_comm (v y) ε).symm.trans_le hbad.le))⟩
    have hyFront := hy.1
    rw [hE.frontier_eq] at hyFront
    exact hyFront.2 (hprojE (Or.inl (mem_image_of_mem Prod.fst hyK)))

/-- Weak comparison on the open cylinder by the compact interior comparisons
of Poisson modification of a subsolution and comparison on a finite union of boxes. -/
theorem _root_.PParabolic.Coefficient.Internal.compactWeakOrder
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b T : ℝ) (hbt : b < T) (u v : Space n × ℝ → ℝ) (Gu Gv : Space n × ℝ → HilbertVec n)
    (hu : (PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder D b T) u Gu ∨
      PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b T) u Gu))
    (hv : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b T) v Gv)
    (huc : ContinuousOn u (spaceTimeCylinder D b T))
    (hvc : ContinuousOn v (spaceTimeCylinder D b T))
    (hdata : (ContinuousOn u (closure D ×ˢ Icc b T) ∧ ContinuousOn v (closure D ×ˢ Icc b T) ∧
      ∀ z ∈ parabolicBoundary D b T, u z ≤ v z) ∨
      (∀ (z : Space n × ℝ), z ∈ spaceTimeCylinder D b T → ∀ ε > (0 : ℝ),
        ∃ (E : Set (Space n)) (s t : ℝ), IsOpen E ∧ IsCompact (closure E) ∧ s < t ∧
          closure E ×ˢ Icc s t ⊆ spaceTimeCylinder D b T ∧ z ∈ spaceTimeCylinder E s t ∧
          ∀ y ∈ parabolicBoundary E s t, u y ≤ v y + ε)) :
    ∀ z ∈ spaceTimeCylinder D b T, u z ≤ v z := by
  have hlocal := hdata.elim
    (fun ⟨huC, hvC, horder⟩ =>
      exists_interior_slab_of_boundary_order D hD hDb b T hbt u v huC hvC horder) id
  intro z hz
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨E, s, t, hE, hEc, hst, hfit, hzE, horder⟩ := hlocal z hz ε hε
  have hEb : Bornology.IsBounded E := hEc.isBounded.subset subset_closure
  have hQ : IsOpen (spaceTimeCylinder D b T) := hD.prod isOpen_Ioo
  rcases hu with hu | hu
  · exact localWeakDifferenceTest hn p hp ν Λ ν₁ A _ hQ E hE hEb s t hst hfit
      u v Gu Gv huc hvc ε horder hu hv z hzE
  · exact (localHomogeneousDifferenceTest hn p hp ν Λ ν₁ A _ hQ E hE hEb s t hst hfit
      u v Gu Gv huc hvc ε horder hu hv).2 z hzE

end PParabolic.Coefficient.Internal
