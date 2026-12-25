/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Perron.Coefficient.Vocabulary
public import PParabolic.Coefficient.Resolutivity.Corrections
import PParabolic.Coefficient.Foundations.Representatives
public import PParabolic.Coefficient.Wiener.SourceObjects
import PParabolic.Coefficient.Resolutivity.Envelope
import PParabolic.Coefficient.Regularity.InteriorModulus
import PParabolic.Coefficient.Resolutivity.Estimates
import PParabolic.Coefficient.Resolutivity.Limits
import PParabolic.Coefficient.Resolutivity.Solve
import PParabolic.Coefficient.Dirichlet.BoundaryData
import PParabolic.Coefficient.Comparison.Localization
import all PParabolic.Equation.Weak.TruncatedEnergy
import all PParabolic.Supersolutions.LocalEnergy.Weak.CanonicalSource

/-! Bounded weak comparison on parabolic boxes,
locality of coefficient Perron classes, and their reduction to bounded competitors. -/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace PParabolic.Coefficient.Internal

open Equation.LocalEnergy.Weak
open Equation.Internal.LocalEnergy.Weak
open Equation.Internal.LocalEnergy.Weak.AveragedResidual
open Equation.Internal.LocalEnergy.Weak.Renormalized
open Analysis.Internal (movingTimeAverage)
open Analysis.Comparison
open Wiener.LocalEnergy.Weak (canonical_discrepancy_cutoff canonical_discrepancy_bottom_gap
  ae_nonpos_of_time_distribution_bottom_zero_ae)

set_option autoImplicit false

variable {n : ℕ}

/-- The full essential lower envelope is lower semicontinuous by its neighborhood formula. -/
private theorem full_lowerSemicontinuous (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) :
    LowerSemicontinuous (essLiminf U u) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro a
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  change a < essLiminf U u z at hz
  unfold essLiminf at hz
  obtain ⟨s, hs⟩ := lt_iSup_iff.mp hz
  obtain ⟨hs, hlt⟩ := lt_iSup_iff.mp hs
  obtain ⟨V, hVs, hV, hzV⟩ := mem_nhds_iff.mp hs
  refine Filter.mem_of_superset ((hV.preimage continuous_subtype_val).mem_nhds hzV) ?_
  intro y hy
  have hn := hV.mem_nhds (show y.val ∈ V from hy)
  have hle := essInf_antitone_measure (f := fun x => (u x : EReal))
    ((Measure.restrict_mono hVs (le_refl (volume.restrict U))).absolutelyContinuous)
  exact hlt.trans_le (hle.trans (le_iSup_of_le V (le_iSup_of_le hn le_rfl)))

/-- The full essential lower envelope lies below the original values almost everywhere. -/
private theorem full_le_ae (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) :
    ∀ᵐ z ∂volume.restrict U, ∀ hz : z ∈ U, essLiminf U u ⟨z, hz⟩ ≤ (u z : EReal) := by
  let μ : Measure (Space n × ℝ) := volume.restrict U
  let S (q : ℚ) : Set (Space n × ℝ) := {y | u y < (q : ℝ)}
  have hsupport (q : ℚ) : ∀ᵐ z ∂μ, z ∈ S q → z ∈ (μ.restrict (S q)).support := by
    let V := (μ.restrict (S q)).supportᶜ
    have hV : MeasurableSet V := Measure.isOpen_compl_support.measurableSet
    have hnull : (μ.restrict (S q)) V = 0 := Measure.measure_compl_support
    rw [Measure.restrict_apply hV] at hnull
    rw [ae_iff]
    suffices heq : {z | ¬(z ∈ S q → z ∈ (μ.restrict (S q)).support)} = V ∩ S q by
      rwa [heq]
    ext z
    simp [V, and_comm]
  filter_upwards [ae_all_iff.mpr hsupport] with z hz hzU
  rw [Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_sSup]
  refine sSup_le ?_
  rintro a ⟨s, hs, hnull⟩
  by_contra! hlt
  obtain ⟨r, hur, hra⟩ := EReal.exists_between_coe_real hlt
  obtain ⟨q, huz, hqr⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.mp hur)
  obtain ⟨V, hVs, hV, hzV⟩ := mem_nhds_iff.mp hs
  have hpos := (Measure.mem_support_iff_forall _).mp (hz q huz) V (hV.mem_nhds hzV)
  rw [Measure.restrict_apply hV.measurableSet, inter_comm,
    ← Measure.restrict_apply' hV.measurableSet] at hpos
  have hle : (μ.restrict V) (S q) ≤ (μ.restrict s) {y | (u y : EReal) < a} :=
    ((Measure.restrict_mono hVs le_rfl) _).trans'
      (measure_mono (fun y hy => (EReal.coe_lt_coe_iff.mpr (hy.trans hqr)).trans hra))
  exact hpos.ne' (le_antisymm (hle.trans_eq hnull) bot_le)

/-- The capped test of the distributional difference uses its actual flux in
the forward averages and in their strong limit. -/
private theorem capped_difference_distribution {p : Exponent} {D : Set (Space n)}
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

/-- A spatial cutoff covering the active discrepancy removes the cutoff
flux and leaves a scalar time-distribution inequality. -/
private theorem comparison_time_distribution (p : Exponent) {ν Λ : ℝ} (A : StructureOperator n)
    [hA : IsPStructure p ν Λ A] {D : Set (Space n)} (hD : IsOpen D) {a b : ℝ} (hab : a < b)
    {u v : Space n × ℝ → ℝ} {Gu Gv : Space n × ℝ → HilbertVec n}
    (hu : Coefficient.IsWeakSupersolutionWith p A (spaceTimeCylinder D a b) u Gu)
    (hv : Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a b) v Gv)
    (δ : ℝ) (χ : Space n → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hcχ : HasCompactSupport χ)
    (hsχ : tsupport χ ⊆ D) (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχone : ∀ᵐ y ∂cylinderMeasure D a b, δ < v y - u y →
      χ =ᶠ[𝓝 y.1] (fun _ => 1))
    (ρ : ℝ → ℝ) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hcρ : HasCompactSupport ρ)
    (hsρ : tsupport ρ ⊆ Ioo a b) (hρ01 : ∀ t, 0 ≤ ρ t ∧ ρ t ≤ 1) :
    let J := fun y => χ y.1 * cappedPositiveEnergy 1 (v y - u y - δ) * deriv ρ y.2
    Integrable J (cylinderMeasure D a b) ∧ -(∫ y, J y ∂cylinderMeasure D a b) ≤ 0 := by
  let η := Trace.productTest χ ρ
  have hη := Trace.contDiff_productTest hχ hρ
  have hcη := Trace.hasCompactSupport_productTest hcχ hcρ
  have hsη : tsupport η ⊆ spaceTimeCylinder D a b := fun y hy =>
    ⟨hsχ (Trace.tsupport_productTest hy).1, hsρ (Trace.tsupport_productTest hy).2⟩
  have hη01 (y : Space n × ℝ) : 0 ≤ η y ∧ η y ≤ 1 :=
    ⟨mul_nonneg (hχ01 y.1).1 (hρ01 y.2).1,
      (mul_le_of_le_one_right (hχ01 y.1).1 (hρ01 y.2).2).trans (hχ01 y.1).2⟩
  obtain ⟨V, hV, hcV, hVD, α, c, haα, hαc, hcb, hsV⟩ :=
    exists_enclosing_subcylinder hD hab hcη hsη
  let β := (c + b) / 2
  have hcβ : c < β := by dsimp [β]; linarith only [hcb]
  have hβb : β < b := by dsimp [β]; linarith only [hcb]
  have hαβ : α < β := hαc.trans hcβ
  have hQ : closure V ×ˢ Icc α β ⊆ spaceTimeCylinder D a b := by
    rintro y ⟨hyV, hyt⟩
    exact ⟨hVD hyV, haα.trans_le hyt.1, hyt.2.trans_lt hβb⟩
  have hsub : spaceTimeCylinder V α β ⊆ spaceTimeCylinder D a b := fun y hy =>
    hQ ⟨subset_closure hy.1, hy.2.1.le, hy.2.2.le⟩
  let μ := cylinderMeasure V α β
  have hμ : μ = volume.restrict (spaceTimeCylinder V α β) := Measure.prod_restrict _ _
  have hμ' : cylinderMeasure D a b = volume.restrict (spaceTimeCylinder D a b) :=
    Measure.prod_restrict _ _
  have hμμ : μ ≤ cylinderMeasure D a b := by
    rw [hμ, hμ']
    exact Measure.restrict_mono hsub le_rfl
  have huE := hu.1.rawEnergy.2.2 V hV hcV α β hαβ hQ
  have hvE := hv.1.rawEnergy.2.2 V hV hcV α β hαβ hQ
  let F (z : Space n × ℝ) := A z (Gv z) - A z (Gu z)
  have hμvol : μ ≤ volume := by rw [hμ]; exact Measure.restrict_le_self
  have hF : MemLp F p.dual.q μ := (memLp_flux p (ν := ν) (Λ := Λ) A
    hμvol hvE.gradient_memLp).sub
    (memLp_flux p (ν := ν) (Λ := Λ) A hμvol huE.gradient_memLp)
  have hw := hasEnergyOn_sub hV (hcV.isBounded.subset subset_closure) huE hvE
  have hres (φ : Analysis.smoothTestSubmodule (spaceTimeCylinder V α β))
      (hφ : ∀ z, 0 ≤ φ.val z) :
      (∫ z, (u z - v z) * testTimeDerivative φ.val z +
        inner ℝ (F z) (testSpatialGradient φ.val z) ∂μ) ≤ 0 := by
    have hVopen : IsOpen (spaceTimeCylinder V α β) := hV.prod isOpen_Ioo
    have huV := hu.restrict hVopen hsub
    have hvV := hv.restrict hVopen hsub
    have hus : 0 ≤ ∫ z in spaceTimeCylinder V α β, Coefficient.weakIntegrand A u Gu φ z := by
      simpa only [Pi.zero_apply, zero_mul, integral_zero] using huV.2 φ hφ
    have hvs : (∫ z in spaceTimeCylinder V α β, Coefficient.weakIntegrand A v Gv φ z) = 0 := by
      simpa only [Pi.zero_apply, zero_mul, integral_zero] using hvV.2 φ
    rw [hμ, ← integral_congr_ae (Eventually.of_forall (fun z => show
      Coefficient.weakIntegrand A v Gv φ z - Coefficient.weakIntegrand A u Gu φ z =
      (u z - v z) * testTimeDerivative φ.val z + inner ℝ (F z) (testSpatialGradient φ.val z) by
        dsimp only [Coefficient.weakIntegrand, F]
        rw [inner_sub_left]
        ring)), integral_sub (hvV.1.integrableTests φ) (huV.1.integrableTests φ), hvs, zero_sub]
    exact neg_nonpos.mpr hus
  obtain ⟨hJi, hineq⟩ := capped_difference_distribution hV (hcV.isBounded.subset subset_closure)
    hαβ hcβ hw hF hres (-δ) η (hη.of_le (by simp)) hcη hsV hη01
  have hflux : 0 ≤ ∫ y, inner ℝ (F y)
      (η y • (if -δ - 1 < u y - v y ∧ u y - v y < -δ then -(Gu y - Gv y) else 0) +
        cappedPositivePart 1 (-δ - (u y - v y)) • testSpatialGradient η y) ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_mono hμμ hχone, ae_mono hμvol hA.strictMono] with y hy hm
    have herror : cappedPositivePart 1 (-δ - (u y - v y)) • testSpatialGradient η y = 0 := by
      by_cases h : δ < v y - u y
      · have hz : FunctionSpaces.smoothSpatialGradient χ y.1 = 0 := by
          apply PiLp.ext
          intro i
          change fderiv ℝ χ y.1 (FunctionSpaces.Internal.basisVec i) = 0
          rw [(hy h).fderiv_eq, fderiv_const_apply]
          rfl
        rw [Trace.productTest_spatialGradient hχ hρ, hz, smul_zero, smul_zero]
      · rw [cappedPositivePart, max_eq_right (by linarith only [le_of_not_gt h]),
          min_eq_right zero_le_one, zero_smul]
    rw [herror, add_zero, inner_smul_right]
    apply mul_nonneg (hη01 y).1
    split_ifs with h
    · rw [neg_sub]
      by_cases he : Gv y = Gu y
      · simp only [he, sub_self, inner_zero_right, le_refl]
      · exact (hm _ _ he).le
    · rw [inner_zero_right]
  have ht : -(∫ y, cappedPositiveEnergy 1 (-δ - (u y - v y)) * testTimeDerivative η y ∂μ) ≤ 0 :=
    (le_add_of_nonneg_right hflux).trans hineq
  let f (y : Space n × ℝ) := cappedPositiveEnergy 1 (-δ - (u y - v y)) * testTimeDerivative η y
  have hsf : Function.support f ⊆ spaceTimeCylinder V α β := by
    intro y hy
    have hd : testTimeDerivative η y ≠ 0 := fun h => hy (by dsimp only [f]; rw [h, mul_zero])
    have hh := hsV (tsupport_fderiv_apply_subset (f := η) ℝ (0, 1) (subset_tsupport _ hd))
    exact ⟨hh.1, hh.2.1, hh.2.2.trans hcβ⟩
  have hf (y : Space n × ℝ) :
      f y = χ y.1 * cappedPositiveEnergy 1 (v y - u y - δ) * deriv ρ y.2 := by
    dsimp only [f, η]
    rw [Trace.productTest_timeDerivative hχ hρ, show -δ - (u y - v y) = v y - u y - δ by ring]
    ring
  have hi : Integrable f volume := by
    apply (integrableOn_iff_integrable_of_support_subset (μ := volume) hsf).mp
    unfold IntegrableOn
    rw [← hμ]
    exact hJi
  have hsmall : (∫ y, f y ∂μ) = ∫ y, f y := by
    rw [hμ]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
      Function.notMem_support.mp (fun h => hy (hsf h))
  have hlarge : (∫ y, f y ∂cylinderMeasure D a b) = ∫ y, f y := by
    rw [hμ']
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
      Function.notMem_support.mp (fun h => hy (hsub (hsf h)))
  have hμ'vol : cylinderMeasure D a b ≤ volume := by rw [hμ']; exact Measure.restrict_le_self
  refine ⟨(hi.mono_measure hμ'vol).congr (Eventually.of_forall hf), ?_⟩
  rw [← integral_congr_ae (Eventually.of_forall hf), hlarge, ← hsmall]
  exact ht

set_option linter.unusedVariables false in
/-- Bounded weak comparison on a compactly contained parabolic box, with the
boundary and interior orders stated using the full essential lower limit. -/
theorem bounded_weak_box_comparison {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (U : Set (Space n × ℝ)) (hU : IsOpen U) (x y : Space n) (b c : ℝ)
    (hxy : ∀ i, x i < y i) (hbc : b < c) (hB : closure (comparisonBox x y b c) ⊆ U)
    (u v : Space n × ℝ → ℝ) (M : ℝ)
    (hv : PParabolic.Coefficient.IsWeakSupersolution p A U v)
    (hvb : ∀ᵐ z ∂(volume.restrict U), |v z| ≤ M)
    (hu : PParabolic.Coefficient.IsParabolic p A (comparisonBox x y b c) u)
    (huc : ContinuousOn u (closure (comparisonBox x y b c)))
    (hbd : ∀ z ∈ (comparisonBoundary x y b c), ∀ hz : z ∈ U,
      (u z : EReal) ≤ essLiminf U v ⟨z, hz⟩) :
    u ≤ᵐ[volume.restrict (comparisonBox x y b c)] v ∧
      (∀ z ∈ (comparisonBox x y b c), ∀ hz : z ∈ U,
        (u z : EReal) ≤ essLiminf U v ⟨z, hz⟩) := by
  let D := spatialBox x y
  let Q := spaceTimeCylinder D b c
  let C := closure D ×ˢ Icc b c
  let μ := cylinderMeasure D b c
  have hD : IsOpen D := Equation.Internal.Comparison.spatialBox_isOpen x y
  have hcD : IsCompact (closure D) := Equation.Internal.Comparison.spatialBox_closure_isCompact x y
  have hDb := hcD.isBounded.subset subset_closure
  have hCeq : closure (comparisonBox x y b c) = C :=
    Equation.Internal.Comparison.comparisonBox_closure x y hbc
  have hCU : C ⊆ U := hCeq ▸ hB
  have hQC : Q ⊆ C := fun _ hz => ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
  have hQU := hQC.trans hCU
  have hQopen : IsOpen Q := hD.prod isOpen_Ioo
  have hμ : μ = volume.restrict Q := Measure.prod_restrict D (Ioo b c)
  have hμU : μ ≤ volume.restrict U := hμ.symm ▸ Measure.restrict_mono hQU le_rfl
  let w := Function.extend (Subtype.val : U → Space n × ℝ) (essLiminf U v) (fun _ => 0)
  have hw (z : U) : w z.val = essLiminf U v z :=
    Subtype.val_injective.extend_apply _ _ z
  have hwC : LowerSemicontinuousOn w C :=
    (lowerSemicontinuous_restrict_iff.mp
      (show LowerSemicontinuous (fun z : U => w z.val) by
        rw [funext hw]
        exact full_lowerSemicontinuous U v)).mono hCU
  have hmem : ∀ᵐ z ∂μ, z ∈ Q := hμ.symm ▸ ae_restrict_mem hQopen.measurableSet
  have hAE : ∀ᵐ z ∂μ, w z ≤ (v z : EReal) := by
    filter_upwards [ae_mono hμU (full_le_ae U v), hmem] with z hy hyQ
    rw [hw ⟨z, hQU hyQ⟩]
    exact hy (hQU hyQ)
  have huC : ContinuousOn u C := hCeq ▸ huc
  have hbdC : ∀ z ∈ (closure D ×ˢ {b}) ∪ (frontier D ×ˢ Icc b c), (u z : EReal) ≤ w z := by
    intro z hy
    have hyC : z ∈ C := by
      rcases hy with hy | hy
      · have ht : z.2 = b := hy.2
        exact ⟨hy.1, ht.symm ▸ left_mem_Icc.mpr hbc.le⟩
      · exact ⟨frontier_subset_closure hy.1, hy.2⟩
    rw [hw ⟨z, hCU hyC⟩]
    exact hbd z hy (hCU hyC)
  obtain ⟨Gv, hv⟩ := hv
  obtain ⟨Gu, hu⟩ := hu.2
  have hvQ := hv.restrict hQopen hQU
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b c)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ :=
    inferInstanceAs (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b c))))
  have hvI : Integrable v μ :=
    (hv.1.rawEnergy.2.2 D hD hcD b c hbc hCU).value_memLp.integrable p.q_one_lt.le
  have huI : Integrable u μ := by
    rw [hμ]
    exact (huC.integrableOn_compact (hcD.prod isCompact_Icc)).mono_set hQC
  have horder (δ : ℝ) (hδ : 0 < δ) : ∀ᵐ z ∂μ, u z ≤ v z + δ := by
    obtain ⟨χ, hχ, hcχ, hsχ, hχ01, hχone⟩ :=
      canonical_discrepancy_cutoff D hD hDb b c u w huC hwC hbdC δ hδ
    obtain ⟨s, hbs, _, hbottom⟩ :=
      canonical_discrepancy_bottom_gap D hD hDb b c hbc u w huC hwC hbdC δ hδ
    have hone : ∀ᵐ z ∂μ, δ < u z - v z → χ =ᶠ[𝓝 z.1] (fun _ => 1) := by
      filter_upwards [hAE, hmem] with z hy hyQ hlt
      apply hχone z (hQC hyQ)
      exact ((EReal.coe_le_coe_iff.mpr hlt.le).trans_eq (EReal.coe_sub (u z) (v z))).trans
        (EReal.sub_le_sub le_rfl hy)
    let f (z : Space n × ℝ) := χ z.1 * cappedPositiveEnergy 1 (u z - v z - δ)
    let E (t : ℝ) := ∫ ξ, f (ξ,t) ∂volume.restrict D
    have hEi : Integrable (fun z => cappedPositiveEnergy 1 (u z - v z - δ)) μ := by
      convert integrable_cappedPositiveEnergy_of_integrable (hvI.sub huI) (-δ) 1 zero_le_one using 1
      funext z
      congr 1
      change u z - v z - δ = -δ - (v z - u z)
      ring
    have hfi : Integrable f μ := hEi.bdd_mul
      ((hχ.continuous.comp continuous_fst).aestronglyMeasurable)
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hχ01 z.1).1]
        exact (hχ01 z.1).2)
    have hEint : Integrable E (volume.restrict (Ioo b c)) := hfi.integral_prod_right
    have hEbottom : ∀ᵐ t ∂volume.restrict (Ioo b c), t < s → E t = 0 := by
      filter_upwards [FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hAE,
        ae_restrict_mem measurableSet_Ioo] with t ht htI hts
      apply integral_eq_zero_of_ae
      filter_upwards [ht, ae_restrict_mem hD.measurableSet] with ξ hx hxD
      have hh := (EReal.sub_le_sub (y := (u (ξ,t) : EReal)) le_rfl hx).trans_lt
        (hbottom (ξ,t) ⟨subset_closure hxD, htI.1.le, hts.le⟩)
      rw [← EReal.coe_sub, EReal.coe_lt_coe_iff] at hh
      change f (ξ,t) = 0
      rw [show f (ξ,t) = χ ξ * cappedPositiveEnergy 1 (u (ξ,t) - v (ξ,t) - δ) from rfl,
        cappedPositiveEnergy_eq_zero_of_nonpos zero_le_one (sub_nonpos.mpr hh.le), mul_zero]
    have hdis (ρ : ℝ → ℝ) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hcρ : HasCompactSupport ρ)
        (hsρ : tsupport ρ ⊆ Ioo b c) (hρ01 : ∀ t, 0 ≤ ρ t ∧ ρ t ≤ 1) :
        -(∫ t in Ioo b c, E t * deriv ρ t) ≤ 0 := by
      obtain ⟨hri, hr⟩ := comparison_time_distribution p (ν := ν) (Λ := Λ) A
        hD hbc hvQ hu δ χ hχ hcχ hsχ hχ01 hone ρ hρ hcρ hsρ hρ01
      change -(∫ z, f z * deriv ρ z.2
        ∂(volume.restrict D).prod (volume.restrict (Ioo b c))) ≤ 0 at hr
      rw [integral_prod_symm _ hri] at hr
      simpa only [E, integral_mul_const] using hr
    have hEnp := ae_nonpos_of_time_distribution_bottom_zero_ae hbs hEint hEbottom hdis
    have hmass : (∫ z, f z ∂μ) ≤ 0 := by
      change (∫ z, f z ∂(volume.restrict D).prod (volume.restrict (Ioo b c))) ≤ 0
      rw [integral_prod_symm _ hfi]
      exact integral_nonpos_of_ae hEnp
    have hf0 (z : Space n × ℝ) : 0 ≤ f z :=
      mul_nonneg (hχ01 z.1).1 (cappedPositiveEnergy_nonneg zero_le_one _)
    have hzero := (integral_eq_zero_iff_of_nonneg hf0 hfi).mp
      (le_antisymm hmass (integral_nonneg hf0))
    filter_upwards [hzero, hone] with z hy hyχ
    by_contra! h
    have hpos : 0 < u z - v z - δ := by linarith only [h]
    have hχy : χ z.1 = 1 := (hyχ (by linarith only [h])).self_of_nhds
    dsimp only [f] at hy
    rw [hχy, one_mul] at hy
    exact (Supersolutions.Internal.Comparison.cappedPositiveEnergy_pos zero_lt_one hpos).ne' hy
  have hcomparison : u ≤ᵐ[volume.restrict Q] v := by
    let δ (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
    have hδ (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
    have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    rw [← hμ]
    filter_upwards [ae_all_iff.mpr (fun j => horder (δ j) (hδ j))] with z hy
    have hvδ : Tendsto (fun j => v z + δ j) atTop (𝓝 (v z)) := by
      simpa only [add_zero] using tendsto_const_nhds.add ht
    exact ge_of_tendsto hvδ (Eventually.of_forall hy)
  refine ⟨hcomparison, ?_⟩
  intro z hz hzU
  have huAt : ContinuousAt u z := (huC.mono hQC).continuousAt (hQopen.mem_nhds hz)
  apply Analysis.LocalEnergy.Singular.Lower.continuous_lower_le_essLiminf
    U v u ⟨z, hzU⟩ Q (hQopen.mem_nhds hz) huAt
  rw [Measure.restrict_restrict hQopen.measurableSet, inter_eq_left.mpr hQU]
  exact hcomparison

/-- Field agreement on the Perron domain preserves both classes, both envelopes, and
resolutivity. -/
theorem perron_agrees_of_local_field_agreement {n : ℕ} (p : Exponent)
    (A B : StructureOperator n) (Θ : PerronDomain n) (hAB : FieldsAgree Θ.carrier A B)
    (f : C(frontier Θ.carrier, ℝ)) :
    PParabolic.Coefficient.upperPerronClass p A Θ f =
      PParabolic.Coefficient.upperPerronClass p B Θ f ∧
    PParabolic.Coefficient.lowerPerronClass p A Θ f =
      PParabolic.Coefficient.lowerPerronClass p B Θ f ∧
    (∀ z : Θ.carrier, PParabolic.Coefficient.upperPerronEnvelope p A Θ f z =
      PParabolic.Coefficient.upperPerronEnvelope p B Θ f z ∧
      PParabolic.Coefficient.lowerPerronEnvelope p A Θ f z =
        PParabolic.Coefficient.lowerPerronEnvelope p B Θ f z) ∧
    (PParabolic.Coefficient.IsResolutive p A Θ f ↔ PParabolic.Coefficient.IsResolutive p B Θ f) :=
  ⟨Coefficient.FieldsAgree.upperPerronClass_eq hAB f,
    Coefficient.FieldsAgree.lowerPerronClass_eq hAB f,
    fun z => ⟨congrFun (Coefficient.FieldsAgree.upperPerronEnvelope_eq hAB f) z,
      congrFun (Coefficient.FieldsAgree.lowerPerronEnvelope_eq hAB f) z⟩,
    Coefficient.FieldsAgree.isResolutive_iff hAB f⟩

/-- The constant component in the bounded Perron reduction solves the homogeneous equation. -/
private theorem perron_weak_solution_const (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    {D : Set (Space n × ℝ)} (hD : IsOpen D) (k : ℝ) :
    Coefficient.IsWeakSolutionWith p A D (fun _ => k) 0 := by
  have hzero : Coefficient.IsWeakSolutionWith p A D 0 0 := by
    apply (isWeakSolutionWith_iff_raw (ν := ν) (Λ := Λ) hD).mpr
    refine ⟨⟨aestronglyMeasurable_const, aestronglyMeasurable_const, ?_⟩, MemLp.zero, ?_⟩
    · intro E _ hE a t _ _
      exact Equation.Internal.Comparison.constant_energy p
        (hE.isBounded.subset subset_closure) a t 0
    · intro φ
      have hflux := ae_flux_zero p (ν := ν) (Λ := Λ) A
      have hzeroIntegrand : Coefficient.weakIntegrand A 0 0 φ =ᵐ[volume.restrict D] 0 := by
        filter_upwards [ae_mono (Measure.restrict_le_self (s := D)) hflux] with z hz
        simp [Coefficient.weakIntegrand, hz]
      change (∫ z in D, Coefficient.weakIntegrand A 0 0 φ z) = ∫ z in D, 0 * φ.val z
      rw [integral_congr_ae hzeroIntegrand]
      simp only [Pi.zero_apply, integral_zero, zero_mul]
  simpa only [Pi.zero_apply, zero_add] using hzero.add_const k

/-- Weak box order against a constant makes the cap superparabolic. -/
private theorem perron_superparabolic_const (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D : Set (Space n × ℝ)) (k : ℝ) :
    IsSuperparabolic p A D (fun _ => (k : EReal)) := by
  refine ⟨lowerSemicontinuousOn_const, fun _ _ => EReal.coe_ne_bot k, ?_, ?_⟩
  · intro z hz
    exact subset_closure ⟨hz, EReal.coe_ne_top k⟩
  · intro a b s t hab hst _ q hq hpar hbd z hz
    have hconst := perron_weak_solution_const p ν Λ A
      (isOpen_univ : IsOpen (univ : Set (Space n × ℝ))) k
    have hcan (y : (univ : Set (Space n × ℝ))) :
        essLiminf univ (fun _ => k) y = (k : EReal) :=
      Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt univ isOpen_univ
        (fun _ => k) y continuousAt_const
    have horder := (bounded_weak_box_comparison hn p ν Λ A univ isOpen_univ a b s t hab hst
      (subset_univ _) q (fun _ => k) |k| ⟨0, hconst.to_super_and_sub.1⟩
      (Eventually.of_forall fun _ => le_rfl) hpar hq
      (fun y hy hyU => (hcan ⟨y, hyU⟩).symm ▸ hbd y hy)).2 z hz (mem_univ z)
    rwa [hcan] at horder

/-- Bounded upper and lower truncations retain the class conditions and transfer their order
to the original pair in `thm:coefficient-resolutivity` (forthcoming revision of arXiv:2610.26466). -/
theorem bounded_perron_class_truncation {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A] (Θ : PerronDomain n)
    (f : C(frontier Θ.carrier, ℝ)) (U V : Space n × ℝ → EReal)
    (hu : U ∈ PParabolic.Coefficient.upperPerronClass p A Θ f)
    (hv : V ∈ PParabolic.Coefficient.lowerPerronClass p A Θ f) :
    ∃ C : ℝ, (∀ ζ : frontier Θ.carrier, -(C : EReal) ≤ (f ζ : EReal) ∧ (f ζ : EReal) ≤ C) ∧
      let Uc : Space n × ℝ → EReal := fun z => min (U z) C
      let Vc : Space n × ℝ → EReal := fun z => max (V z) (-(C : EReal))
      Uc ∈ PParabolic.Coefficient.upperPerronClass p A Θ f ∧
        Vc ∈ PParabolic.Coefficient.lowerPerronClass p A Θ f ∧
        (∃ L R : ℝ, ∀ z ∈ Θ.carrier, (L : EReal) ≤ Uc z ∧ Uc z ≤ R ∧
          (L : EReal) ≤ Vc z ∧ Vc z ≤ R) ∧
        (∀ ζ : frontier Θ.carrier,
          limsup Vc (𝓝[Θ.carrier] ζ.val) ≤ liminf Uc (𝓝[Θ.carrier] ζ.val)) ∧
        ((∀ z ∈ Θ.carrier, Vc z ≤ Uc z) → ∀ z ∈ Θ.carrier, V z ≤ U z) := by
  have hfront : IsCompact (frontier Θ.carrier) :=
    Θ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  let : CompactSpace (frontier Θ.carrier) := isCompact_iff_compactSpace.mp hfront
  obtain ⟨B, hB⟩ := (isCompact_range f.continuous).isBounded.exists_norm_le
  let C := max B 0
  have hC : (-(C : EReal)) ≤ C := by
    rw [← EReal.coe_neg, EReal.coe_le_coe_iff]
    exact (neg_nonpos.mpr (le_max_right B 0)).trans (le_max_right B 0)
  have hf (ζ : frontier Θ.carrier) : -(C : EReal) ≤ (f ζ : EReal) ∧ (f ζ : EReal) ≤ C := by
    have h := (hB _ (mem_range_self ζ)).trans (le_max_left B 0)
    rw [Real.norm_eq_abs] at h
    exact ⟨EReal.coe_neg C ▸ EReal.coe_le_coe_iff.mpr (abs_le.mp h).1,
      EReal.coe_le_coe_iff.mpr (abs_le.mp h).2⟩
  obtain ⟨huS, ⟨l, hl⟩, huB⟩ := hu
  obtain ⟨hvS, ⟨r, hr⟩, hvB⟩ := hv
  let Uc : Space n × ℝ → EReal := fun z => min (U z) C
  let Vc : Space n × ℝ → EReal := fun z => max (V z) (-(C : EReal))
  let L := min l (-C)
  let R := max r C
  have hL : (L : EReal) ≤ -(C : EReal) := by
    rw [← EReal.coe_neg]
    exact EReal.coe_le_coe_iff.mpr (min_le_right l (-C))
  have hR : (C : EReal) ≤ R := EReal.coe_le_coe_iff.mpr (le_max_right r C)
  have hbounds (z : Space n × ℝ) (hz : z ∈ Θ.carrier) :
      (L : EReal) ≤ Uc z ∧ Uc z ≤ R ∧ (L : EReal) ≤ Vc z ∧ Vc z ≤ R :=
    ⟨le_min ((EReal.coe_le_coe_iff.mpr (min_le_left l (-C))).trans (hl z hz)) (hL.trans hC),
      (min_le_right _ _).trans hR, hL.trans (le_max_right _ _),
      max_le ((hr z hz).trans (EReal.coe_le_coe_iff.mpr (le_max_left r C))) (hC.trans hR)⟩
  have hUc (ζ : frontier Θ.carrier) : (f ζ : EReal) ≤ liminf Uc (𝓝[Θ.carrier] ζ.val) := by
    apply (Filter.le_liminf_iff).2
    intro a ha
    filter_upwards [(Filter.le_liminf_iff).1 (huB ζ) a ha] with z hz
    exact lt_min hz (ha.trans_le (hf ζ).2)
  have hVc (ζ : frontier Θ.carrier) : limsup Vc (𝓝[Θ.carrier] ζ.val) ≤ (f ζ : EReal) := by
    apply (Filter.limsup_le_iff).2
    intro a ha
    filter_upwards [(Filter.limsup_le_iff).1 (hvB ζ) a ha] with z hz
    exact max_lt hz ((hf ζ).1.trans_lt ha)
  have hconst := perron_superparabolic_const hn p ν Λ A Θ.carrier C
  have hsub : IsSubparabolic p A Θ.carrier Vc := by
    change IsSuperparabolic p A Θ.carrier (fun z => -(Vc z))
    have hneg : (fun z => -(Vc z)) = fun z => min (-(V z)) (C : EReal) := by
      funext z
      dsimp only [Vc]
      rcases le_total (V z) (-(C : EReal)) with h | h
      · rw [max_eq_right h, neg_neg, min_eq_right
          (by simpa only [neg_neg] using EReal.neg_le_neg_iff.mpr h)]
      · rw [max_eq_left h, min_eq_left
          (by simpa only [neg_neg] using EReal.neg_le_neg_iff.mpr h)]
    rw [hneg]
    exact IsSuperparabolic.min hvS hconst
  refine ⟨C, hf, ⟨huS.min hconst, ⟨L, fun z hz => (hbounds z hz).1⟩, hUc⟩,
    ⟨hsub, ⟨R, fun z hz => (hbounds z hz).2.2.2⟩, hVc⟩, ⟨L, R, hbounds⟩,
    fun ζ => (hVc ζ).trans (hUc ζ), ?_⟩
  intro h z hz
  exact (le_max_left _ _).trans ((h z hz).trans (min_le_left _ _))

/-- Constant boundary extrema and bounded coefficient comparison give full-frontier Perron order. -/
theorem perron_order_finiteness {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A] (Θ : PerronDomain n)
    (f : C(frontier Θ.carrier, ℝ)) :
    (PParabolic.Coefficient.upperPerronClass p A Θ f).Nonempty ∧
    (PParabolic.Coefficient.lowerPerronClass p A Θ f).Nonempty ∧
    (∀ (V U : Space n × ℝ → EReal),
      V ∈ PParabolic.Coefficient.lowerPerronClass p A Θ f →
      U ∈ PParabolic.Coefficient.upperPerronClass p A Θ f →
      ∀ z : Θ.carrier, V z.val ≤ PParabolic.Coefficient.lowerPerronEnvelope p A Θ f z ∧
        PParabolic.Coefficient.lowerPerronEnvelope p A Θ f z ≤
          PParabolic.Coefficient.upperPerronEnvelope p A Θ f z ∧
        PParabolic.Coefficient.upperPerronEnvelope p A Θ f z ≤ U z.val) ∧
    ∀ z : Θ.carrier,
      (⨅ ζ : frontier Θ.carrier, (f ζ : EReal)) ≤
        PParabolic.Coefficient.lowerPerronEnvelope p A Θ f z ∧
      PParabolic.Coefficient.lowerPerronEnvelope p A Θ f z ≤
        PParabolic.Coefficient.upperPerronEnvelope p A Θ f z ∧
      PParabolic.Coefficient.upperPerronEnvelope p A Θ f z ≤
        (⨆ ζ : frontier Θ.carrier, (f ζ : EReal)) := by
  have hfront : IsCompact (frontier Θ.carrier) :=
    Θ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hfrontNonempty : (frontier Θ.carrier).Nonempty := by
    refine nonempty_frontier_iff.mpr ⟨Θ.nonempty, ?_⟩
    intro h
    exact NormedSpace.unbounded_univ ℝ (Space n × ℝ) (h ▸ Θ.isBounded)
  let : CompactSpace (frontier Θ.carrier) := isCompact_iff_compactSpace.mp hfront
  let : Nonempty (frontier Θ.carrier) := hfrontNonempty.to_subtype
  obtain ⟨ζmin, _, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty f.continuous.continuousOn
  obtain ⟨ζmax, _, hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty f.continuous.continuousOn
  have hUpper : (fun _ => (f ζmax : EReal)) ∈ Coefficient.upperPerronClass p A Θ f := by
    refine ⟨perron_superparabolic_const hn p ν Λ A Θ.carrier (f ζmax),
      ⟨f ζmax, fun _ _ => le_rfl⟩, ?_⟩
    intro ζ
    let : NeBot (𝓝[Θ.carrier] ζ.val) :=
      mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure ζ.property)
    rw [Filter.liminf_const]
    exact EReal.coe_le_coe_iff.mpr (hmax (mem_univ ζ))
  have hLower : (fun _ => (f ζmin : EReal)) ∈ Coefficient.lowerPerronClass p A Θ f := by
    refine ⟨?_, ⟨f ζmin, fun _ _ => le_rfl⟩, ?_⟩
    · change IsSuperparabolic p A Θ.carrier (fun _ => -(f ζmin : EReal))
      rw [← EReal.coe_neg]
      exact perron_superparabolic_const hn p ν Λ A Θ.carrier (-f ζmin)
    · intro ζ
      let : NeBot (𝓝[Θ.carrier] ζ.val) :=
        mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure ζ.property)
      rw [Filter.limsup_const]
      exact EReal.coe_le_coe_iff.mpr (hmin (mem_univ ζ))
  have hcompare (v : Coefficient.lowerPerronClass p A Θ f)
      (u : Coefficient.upperPerronClass p A Θ f) (z : Θ.carrier) : v.val z.val ≤ u.val z.val := by
    obtain ⟨C, _, huc, hvc, ⟨L, R, hbounds⟩, hboundary, htransfer⟩ :=
      bounded_perron_class_truncation hn p ν Λ A Θ f u.val v.val u.property v.property
    have hbounded {w : Space n × ℝ → EReal}
        (hw : ∀ y ∈ Θ.carrier, (L : EReal) ≤ w y ∧ w y ≤ (R : EReal)) :
        BoundedCompetitor Θ.carrier w := by
      refine ⟨max (-L) R, fun y hy => ⟨?_, ?_⟩⟩
      · have hL : -max (-L) R ≤ L := by
          simpa only [neg_neg] using neg_le_neg (le_max_left (-L) R)
        exact (EReal.coe_le_coe_iff.mpr hL).trans (hw y hy).1
      · exact (hw y hy).2.trans (EReal.coe_le_coe_iff.mpr (le_max_right (-L) R))
    have hu := hbounded (fun y hy => ⟨(hbounds y hy).1, (hbounds y hy).2.1⟩)
    have hv := hbounded (fun y hy => (hbounds y hy).2.2)
    have horder := bounded_coefficient_comparison hn p Θ ν Λ A _ _
      ⟨Θ.isOpen, huc.1⟩ ⟨Θ.isOpen, hvc.1⟩ hu hv hboundary
    exact htransfer (fun y hy => horder ⟨y, hy⟩) z.val z.property
  have hmiddle (z : Θ.carrier) :
      Coefficient.lowerPerronEnvelope p A Θ f z ≤ Coefficient.upperPerronEnvelope p A Θ f z :=
    iSup_le fun v => le_iInf fun u => hcompare v u z
  have hlower (v : Coefficient.lowerPerronClass p A Θ f) (z : Θ.carrier) :
      v.val z.val ≤ Coefficient.lowerPerronEnvelope p A Θ f z :=
    le_iSup (fun w : Coefficient.lowerPerronClass p A Θ f => w.val z.val) v
  have hupper (u : Coefficient.upperPerronClass p A Θ f) (z : Θ.carrier) :
      Coefficient.upperPerronEnvelope p A Θ f z ≤ u.val z.val :=
    iInf_le (fun w : Coefficient.upperPerronClass p A Θ f => w.val z.val) u
  refine ⟨⟨_, hUpper⟩, ⟨_, hLower⟩,
    fun V U hV hU z => ⟨hlower ⟨V, hV⟩ z, hmiddle z, hupper ⟨U, hU⟩ z⟩, ?_⟩
  intro z
  exact ⟨(iInf_le (fun ζ => (f ζ : EReal)) ζmin).trans (hlower ⟨_, hLower⟩ z),
    hmiddle z, (hupper ⟨_, hUpper⟩ z).trans (le_iSup (fun ζ => (f ζ : EReal)) ζmax)⟩

/-- A finite interval of shifts around `b` gives a real bound on the difference. -/
private theorem perron_abs_toReal_sub_le_of_finite {a b : EReal} {d : ℝ}
    (hb_bot : b ≠ ⊥) (hb_top : b ≠ ⊤)
    (hlo : b - (d : EReal) ≤ a) (hhi : a ≤ b + (d : EReal)) :
    |a.toReal - b.toReal| ≤ d := by
  have hb := EReal.coe_toReal hb_top hb_bot
  rw [← hb, ← EReal.coe_sub] at hlo
  rw [← hb, ← EReal.coe_add] at hhi
  have ha_bot := (EReal.bot_lt_coe (b.toReal - d)).trans_le hlo
  have ha_top := hhi.trans_lt (EReal.coe_lt_top (b.toReal + d))
  have hlo' := EReal.toReal_le_toReal hlo (EReal.coe_ne_bot _) ha_top.ne
  have hhi' := EReal.toReal_le_toReal hhi (ne_of_gt ha_bot) (EReal.coe_ne_top _)
  rw [EReal.toReal_coe] at hlo' hhi'
  exact abs_le.mpr ⟨by linarith only [hlo'], by linarith only [hhi']⟩

open PParabolic.Coefficient.Internal (frontierDistance) in
/-- Order and constant shifts bound the literal essential norms of the two differences. -/
theorem _root_.PParabolic.Coefficient.Internal.perron_uniform_stability
    {n : ℕ} (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n)
    [IsResolutivityStructure p ν Λ A] (Θ : PerronDomain n) (f g : C(frontier Θ.carrier, ℝ))
    (hUpper : AEStronglyMeasurable
      (fun z : Θ.carrier => (PParabolic.Coefficient.upperPerronEnvelope p A Θ f z).toReal -
        (PParabolic.Coefficient.upperPerronEnvelope p A Θ g z).toReal)
      (Measure.comap Subtype.val volume))
    (hLower : AEStronglyMeasurable
      (fun z : Θ.carrier => (PParabolic.Coefficient.lowerPerronEnvelope p A Θ f z).toReal -
        (PParabolic.Coefficient.lowerPerronEnvelope p A Θ g z).toReal)
      (Measure.comap Subtype.val volume)) :
    eLpNorm (fun z : Θ.carrier => (PParabolic.Coefficient.upperPerronEnvelope p A Θ f z).toReal -
      (PParabolic.Coefficient.upperPerronEnvelope p A Θ g z).toReal) ⊤
        (Measure.comap Subtype.val volume) ≤ ENNReal.ofReal (frontierDistance Θ f g) ∧
    eLpNorm (fun z : Θ.carrier => (PParabolic.Coefficient.lowerPerronEnvelope p A Θ f z).toReal -
      (PParabolic.Coefficient.lowerPerronEnvelope p A Θ g z).toReal) ⊤
        (Measure.comap Subtype.val volume) ≤ ENNReal.ofReal (frontierDistance Θ f g) := by
  let d := frontierDistance Θ f g
  have hd : 0 ≤ d := Real.sSup_nonneg (by rintro _ ⟨ζ, rfl⟩; exact abs_nonneg _)
  have hc : IsCompact (frontier Θ.carrier) :=
    Θ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  let : CompactSpace (frontier Θ.carrier) := isCompact_iff_compactSpace.mp hc
  have hlo : (↑(-‖g‖) : EReal) ≤ ⨅ ζ : frontier Θ.carrier, (g ζ : EReal) :=
    le_iInf fun ζ => EReal.coe_le_coe_iff.mpr (g.neg_norm_le_apply ζ)
  have hhi : (⨆ ζ : frontier Θ.carrier, (g ζ : EReal)) ≤ (‖g‖ : EReal) :=
    iSup_le fun ζ => EReal.coe_le_coe_iff.mpr (g.apply_le_norm ζ)
  have hfinite {b : EReal} (hl : (↑(-‖g‖) : EReal) ≤ b) (hu : b ≤ (‖g‖ : EReal)) :
      b ≠ ⊥ ∧ b ≠ ⊤ :=
    ⟨ne_of_gt ((EReal.bot_lt_coe _).trans_le hl), (hu.trans_lt (EReal.coe_lt_top _)).ne⟩
  have hbound {a b : EReal} (h : b - (d : EReal) ≤ a ∧ a ≤ b + (d : EReal))
      (hb : 1 ≤ n → b ≠ ⊥ ∧ b ≠ ⊤) : |a.toReal - b.toReal| ≤ d := by
    by_cases hn : 1 ≤ n
    · exact perron_abs_toReal_sub_le_of_finite (hb hn).1 (hb hn).2 h.1 h.2
    -- At dimension zero, the shift inequalities themselves synchronize the endpoints.
    by_cases hb_bot : b = ⊥
    · have ha : a = ⊥ := le_bot_iff.mp (by simpa only [hb_bot, EReal.bot_add] using h.2)
      simpa only [ha, hb_bot, EReal.toReal_bot, sub_self, abs_zero] using hd
    by_cases hb_top : b = ⊤
    · have ha : a = ⊤ := top_le_iff.mp (by simpa only [hb_top, EReal.top_sub_coe] using h.1)
      simpa only [ha, hb_top, EReal.toReal_top, sub_self, abs_zero] using hd
    exact perron_abs_toReal_sub_le_of_finite hb_bot hb_top h.1 h.2
  have horder (hn : 1 ≤ n) := (perron_order_finiteness hn p ν Λ A Θ g).2.2.2
  have hpoint := Internal.perron_pointwise_stability p ν Λ A Θ f g
  constructor
  · rw [eLpNorm_exponent_top hUpper]
    apply eLpNormEssSup_le_of_ae_bound
    exact Eventually.of_forall fun z => hbound (hpoint z).1 fun hn =>
      hfinite (hlo.trans ((horder hn z).1.trans (horder hn z).2.1))
        ((horder hn z).2.2.trans hhi)
  · rw [eLpNorm_exponent_top hLower]
    apply eLpNormEssSup_le_of_ae_bound
    exact Eventually.of_forall fun z => hbound (hpoint z).2 fun hn =>
      hfinite (hlo.trans (horder hn z).1)
        ((horder hn z).2.1.trans ((horder hn z).2.2.trans hhi))

/-- Lower and upper competitors bound the ordered Perron envelopes at every interior point. -/
theorem _root_.PParabolic.Coefficient.Internal.perron_sandwich
    {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n)
    [IsResolutivityStructure p ν Λ A] (Θ : PerronDomain n) (f : C(frontier Θ.carrier, ℝ))
    (U V : Space n × ℝ → EReal) (hU : U ∈ PParabolic.Coefficient.upperPerronClass p A Θ f)
    (hV : V ∈ PParabolic.Coefficient.lowerPerronClass p A Θ f) :
    ∀ z : Θ.carrier, V z.val ≤ PParabolic.Coefficient.lowerPerronEnvelope p A Θ f z ∧
      PParabolic.Coefficient.lowerPerronEnvelope p A Θ f z ≤
        PParabolic.Coefficient.upperPerronEnvelope p A Θ f z ∧
      PParabolic.Coefficient.upperPerronEnvelope p A Θ f z ≤ U z.val := by
  exact (perron_order_finiteness hn p ν Λ A Θ f).2.2.1 V U hV hU

open PParabolic.Coefficient.Internal (frontierDistance) in
/-- Pointwise stability transfers resolutivity from uniformly dense full-frontier data. -/
theorem _root_.PParabolic.Coefficient.Internal.perron_uniform_density_transfer
    {n : ℕ} (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n)
    [IsResolutivityStructure p ν Λ A] (Θ : PerronDomain n)
    (G : Set (C(frontier Θ.carrier, ℝ)))
    (hdense : ∀ (f : C(frontier Θ.carrier, ℝ)) (ε : ℝ),
      0 < ε → ∃ g ∈ G, frontierDistance Θ f g < ε)
    (hres : ∀ f ∈ G, PParabolic.Coefficient.IsResolutive p A Θ f) :
    ∀ f : C(frontier Θ.carrier, ℝ), PParabolic.Coefficient.IsResolutive p A Θ f := by
  intro f z
  let upper (g : C(frontier Θ.carrier, ℝ)) := Coefficient.upperPerronEnvelope p A Θ g z
  have hcompare {a b : EReal}
      (happrox : ∀ g ∈ G, a ≤ upper g + (frontierDistance Θ f g : EReal) ∧
        upper g - (frontierDistance Θ f g : EReal) ≤ b) : a ≤ b := by
    by_contra! hgap
    obtain ⟨r, hbr, hra⟩ := EReal.exists_between_coe_real hgap
    obtain ⟨s, hrs, hsa⟩ := EReal.exists_between_coe_real hra
    have hrs' : r < s := EReal.coe_lt_coe_iff.mp hrs
    obtain ⟨g, hg, hd⟩ := hdense f ((s - r) / 2) (half_pos (sub_pos.mpr hrs'))
    let d := frontierDistance Θ f g
    obtain ⟨ha, hb⟩ := happrox g hg
    have hupper : upper g ≤ (r : EReal) + (d : EReal) :=
      (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot d)) (.inl (EReal.coe_ne_top d))).mp
        (hb.trans hbr.le)
    have hlt : a < (s : EReal) := calc
      a ≤ upper g + (d : EReal) := ha
      _ ≤ ((r : EReal) + (d : EReal)) + (d : EReal) := add_le_add hupper le_rfl
      _ < (s : EReal) := by
        rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_lt_coe_iff]
        linarith only [hd]
    exact (hsa.trans hlt).false
  apply le_antisymm
  · apply hcompare
    intro g hg
    have hpoint := Internal.perron_pointwise_stability p ν Λ A Θ f g z
    refine ⟨?_, hpoint.1.1⟩
    simpa only [upper, ← hres g hg z] using hpoint.2.2
  · apply hcompare
    intro g hg
    have hpoint := Internal.perron_pointwise_stability p ν Λ A Θ f g z
    refine ⟨hpoint.1.2, ?_⟩
    simpa only [upper, ← hres g hg z] using hpoint.2.1

/-- The full-frontier Perron sandwich applies to each pair of canonical competitors. -/
theorem perron_order_of_canonical_competitors {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A] (Θ : PerronDomain n)
    (f : C(frontier Θ.carrier, ℝ)) (U V : ℕ → Space n × ℝ → EReal)
    (hu : ∀ m, U m ∈ PParabolic.Coefficient.upperPerronClass p A Θ f)
    (hv : ∀ j, V j ∈ PParabolic.Coefficient.lowerPerronClass p A Θ f) :
    ∀ m j (z : Θ.carrier), V j z.val ≤ PParabolic.Coefficient.lowerPerronEnvelope p A Θ f z ∧
      PParabolic.Coefficient.lowerPerronEnvelope p A Θ f z ≤
        PParabolic.Coefficient.upperPerronEnvelope p A Θ f z ∧
      PParabolic.Coefficient.upperPerronEnvelope p A Θ f z ≤ U m z.val := by
  intro m j
  exact Internal.perron_sandwich hn p ν Λ A Θ f (U m) (V j) (hu m) (hv j)

set_option linter.unusedVariables false in
/-- Uniformly bounded signed weak competitors with a collar along the full frontier. -/
theorem signed_correction_competitors {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D₀ : Set (Space n)) (b T : ℝ) (hD₀ : ∃ r : ℝ, 0 < r ∧ D₀ = euclideanBall r) (hT : 0 < T)
    (Θ : PerronDomain n) (hΘ : closure Θ.carrier ⊆ (spaceTimeCylinder D₀ b (b + T)))
    (O : ℕ → CorrectionPartition b (b + T) n) (hO : ∀ j, closure (O j).carrier ⊆ Θ.carrier)
    (F H : Space n × ℝ → ℝ) (aF GH : Space n × ℝ → HilbertVec n) (S : Space n × ℝ → ℝ)
    (h : ℝ) (q : Space n × ℝ → ℝ)
    (hF : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D₀ b (b + T)) F aF S)
    (hFc : ∃ V : Set (Space n × ℝ), IsOpen V ∧
      closure (spaceTimeCylinder D₀ b (b + T)) ⊆ V ∧ ContinuousOn F V)
    (hh : h = 1 + lpNorm S ∞ (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
    (hq : ∀ z, q z = -S z - h)
    (Hj wm wt : ℕ → Space n × ℝ → ℝ) (Gj Jm Jt : ℕ → Space n × ℝ → HilbertVec n)
    (hH : PParabolic.Coefficient.IsWeakSolutionWith p (shiftedField A aF)
      Θ.carrier H GH (fun _ => h))
    (hHb : ∀ᵐ z ∂(volume.restrict Θ.carrier), 0 ≤ H z ∧ H z ≤ h * (z.2 - b))
    (hHj : ∀ j, PParabolic.Coefficient.IsWeakSubsolutionWith p (shiftedField A aF)
      (spaceTimeCylinder D₀ b (b + T)) (Hj j) (Gj j) (fun _ => h) ∧
      PParabolic.Coefficient.IsWeakSolutionWith p (shiftedField A aF)
        (O j).carrier (Hj j) (Gj j) (fun _ => h) ∧
      ((Hj j) =ᵐ[volume.restrict ((spaceTimeCylinder D₀ b (b + T)) \ (O j).carrier)] 0) ∧
      (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))),
        0 ≤ Hj j z ∧ Hj j z ≤ h * (z.2 - b)) ∧
      Hj j ≤ᵐ[(volume.restrict (spaceTimeCylinder D₀ b (b + T)))] Hj (j + 1))
    (hwm : ∀ m, PParabolic.Coefficient.IsWeakSupersolutionWith p (shiftedField A (aF + GH))
      (spaceTimeCylinder D₀ b (b + T)) (wm m) (Jm m) q ∧
      PParabolic.Coefficient.IsWeakSolutionWith p (shiftedField A (aF + GH))
        (O m).carrier (wm m) (Jm m) q ∧
      ((wm m) =ᵐ[volume.restrict ((spaceTimeCylinder D₀ b (b + T)) \ (O m).carrier)] 0) ∧
      (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))),
        -T * lpNorm q ∞ (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ≤ wm m z ∧ wm m z ≤ 0))
    (hwt : ∀ j, PParabolic.Coefficient.IsWeakSolutionWith p (shiftedField A (aF + Gj j))
      Θ.carrier (wt j) (Jt j) q ∧
      (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))),
        -T * lpNorm q ∞ (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ≤ wt j z ∧ wt j z ≤ 0)) :
    let U := fun m => F + H + wm m;
    let V := fun j => F + Hj j + wt j;
    ∃ M : ℝ,
      (∀ m, PParabolic.Coefficient.IsWeakSupersolutionWith p A Θ.carrier (U m) (aF + GH + Jm m) 0 ∧
        (∀ᵐ z ∂(volume.restrict Θ.carrier), |(U m) z| ≤ M) ∧
        (∀ ζ : frontier Θ.carrier, ∃ N : Set (Space n × ℝ),
          N ∈ 𝓝 ζ.val ∧ ∀ᵐ z ∂volume.restrict (Θ.carrier ∩ N), F z ≤ U m z)) ∧
      (∀ j, PParabolic.Coefficient.IsWeakSubsolutionWith p A Θ.carrier (V j) (aF + Gj j + Jt j) 0 ∧
        (∀ᵐ z ∂(volume.restrict Θ.carrier), |(V j) z| ≤ M) ∧
        (∀ ζ : frontier Θ.carrier, ∃ N : Set (Space n × ℝ),
          N ∈ 𝓝 ζ.val ∧ ∀ᵐ z ∂volume.restrict (Θ.carrier ∩ N), V j z ≤ F z)) := by
  dsimp only
  let Q := spaceTimeCylinder D₀ b (b + T)
  have hsub : Θ.carrier ⊆ Q := subset_closure.trans hΘ
  have hbal : ∀ᵐ z ∂volume.restrict Θ.carrier, S z + h + q z = 0 :=
    Filter.Eventually.of_forall fun z => by
      rw [hq z]
      ring
  have hFΘ := hF.restrict Θ.isOpen hsub
  have hwmb (j : ℕ) := ae_restrict_of_ae_restrict_of_subset hsub (hwm j).2.2.2
  have hwtb (j : ℕ) := ae_restrict_of_ae_restrict_of_subset hsub (hwt j).2
  have hHjb (j : ℕ) := ae_restrict_of_ae_restrict_of_subset hsub (hHj j).2.2.2.1
  obtain ⟨W, hWopen, hWsub, hFW⟩ := hFc
  have hQc : IsCompact (closure Q) := by
    obtain ⟨r, _, rfl⟩ := hD₀
    exact ((Analysis.isBounded_euclideanBall r).prod
      (Metric.isBounded_Ioo b (b + T))).isCompact_closure
  obtain ⟨C, hC⟩ := hQc.exists_bound_of_continuousOn (hFW.mono hWsub)
  have hh0 : 0 ≤ h := by
    rw [hh]
    exact add_nonneg zero_le_one lpNorm_nonneg
  let B := T * lpNorm q ∞ (volume.restrict Q)
  have hbound {z : Space n × ℝ} (hz : z ∈ Θ.carrier) {u v : ℝ}
      (hu : 0 ≤ u ∧ u ≤ h * (z.2 - b)) (hv : -B ≤ v ∧ v ≤ 0) :
      |F z + u + v| ≤ C + h * T + B := by
    have hzQ := hsub hz
    have ht : z.2 - b ≤ T := sub_le_iff_le_add.mpr (add_comm b T ▸ hzQ.2.2.le)
    have hFz : |F z| ≤ C := by simpa only [Real.norm_eq_abs] using hC z (subset_closure hzQ)
    have hu' : |u| ≤ h * T := by
      rw [abs_of_nonneg hu.1]
      exact hu.2.trans (mul_le_mul_of_nonneg_left ht hh0)
    have hv' : |v| ≤ B := by
      rw [abs_of_nonpos hv.2]
      simpa only [neg_neg] using neg_le_neg hv.1
    calc
      |F z + u + v| ≤ |F z + u| + |v| := abs_add_le _ _
      _ ≤ C + h * T + B := add_le_add ((abs_add_le _ _).trans (add_le_add hFz hu')) hv'
  have hcollar (j : ℕ) : ∃ N : Set (Space n × ℝ), IsOpen N ∧ frontier Θ.carrier ⊆ N ∧
      ∀ᵐ z ∂volume.restrict (Θ.carrier ∩ N),
        F z ≤ (F + H + wm j) z ∧ (F + Hj j + wt j) z ≤ F z := by
    let K := closure (O j).carrier
    have hK : IsCompact K := Θ.isBounded.isCompact_closure.of_isClosed_subset
      isClosed_closure ((hO j).trans subset_closure)
    have hdiff : Θ.carrier \ K ⊆ Q \ (O j).carrier :=
      fun z hz => ⟨hsub hz.1, fun hzo => hz.2 (subset_closure hzo)⟩
    obtain ⟨N, hN, hfront, horder⟩ := Internal.competitor_collar Θ F H (wm j) (Hj j) (wt j)
      ⟨W, hWopen, frontier_subset_closure.trans (hΘ.trans (subset_closure.trans hWsub)), hFW⟩
      (hHb.mono fun _ hz => hz.1) ((hwtb j).mono fun _ hz => hz.2)
      K K hK hK (hO j) (hO j)
      (ae_restrict_of_ae_restrict_of_subset hdiff (hwm j).2.2.1)
      (ae_restrict_of_ae_restrict_of_subset hdiff (hHj j).2.2.1)
    exact ⟨N, hN, hfront, by simpa only [inter_comm Θ.carrier N] using horder⟩
  refine ⟨C + h * T + B, ?_, ?_⟩
  · intro m
    refine ⟨Internal.signed_competitor_super p ν Λ A Θ.carrier F H (wm m) aF GH (Jm m) S q h
      hbal hFΘ hH ((hwm m).1.restrict Θ.isOpen hsub), ?_, ?_⟩
    · filter_upwards [ae_restrict_mem Θ.isOpen.measurableSet, hHb, hwmb m] with z hz hp hv
      simpa only [Pi.add_apply] using hbound hz hp (by simpa only [B, neg_mul] using hv)
    · intro ζ
      obtain ⟨N, hN, hfront, horder⟩ := hcollar m
      exact ⟨N, hN.mem_nhds (hfront ζ.property), horder.mono fun _ hz => hz.1⟩
  · intro j
    refine ⟨Internal.signed_competitor_sub p ν Λ A Θ.carrier F (Hj j) (wt j) aF (Gj j) (Jt j) S q h
      hbal hFΘ ((hHj j).1.restrict Θ.isOpen hsub) (hwt j).1, ?_, ?_⟩
    · filter_upwards [ae_restrict_mem Θ.isOpen.measurableSet, hHjb j, hwtb j] with z hz hp hv
      simpa only [Pi.add_apply] using hbound hz hp (by simpa only [B, neg_mul] using hv)
    · intro ζ
      obtain ⟨N, hN, hfront, horder⟩ := hcollar j
      exact ⟨N, hN.mem_nhds (hfront ζ.property), horder.mono fun _ hz => hz.2⟩

/-- A bounded modification allows the locally bounded representative theorem to be applied
to a supersolution with an essential bound. -/
private theorem full_eq_ae_of_bounded_weak_super (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D : Set (Space n × ℝ)) (hD : IsOpen D) (u : Space n × ℝ → ℝ) (M : ℝ)
    (hu : Coefficient.IsWeakSupersolution p A D u)
    (hub : ∀ᵐ z ∂volume.restrict D, |u z| ≤ M) :
    ∀ᵐ z ∂volume.restrict D, ∀ hz : z ∈ D, essLiminf D u ⟨z, hz⟩ = (u z : EReal) := by
  let w : Space n × ℝ → ℝ := fun z => if |u z| ≤ M then u z else 0
  have huw : u =ᵐ[volume.restrict D] w :=
    hub.mono fun z hz => (if_pos hz).symm
  have hwb : locallyBoundedValues D w := by
    intro z _
    refine ⟨max M 0, Eventually.of_forall fun y => ?_⟩
    by_cases hy : |u y| ≤ M
    · simpa only [w, if_pos hy] using hy.trans (le_max_left M 0)
    · simpa only [w, if_neg hy, abs_zero] using le_max_right M 0
  have hw : Coefficient.IsWeakSupersolution p A D w := by
    obtain ⟨G, hG⟩ := hu
    refine ⟨G, WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hD
      (raw_energy_congr_ae_open hG.1.rawEnergy huw) hG.1.source_memLp, ?_⟩
    intro φ hφ
    have hpair : Coefficient.weakIntegrand A u G φ =ᵐ[volume.restrict D]
        Coefficient.weakIntegrand A w G φ := by
      filter_upwards [huw] with z hz
      simp only [Coefficient.weakIntegrand, hz]
    rw [← integral_congr_ae hpair]
    exact hG.2 φ hφ
  filter_upwards [(Internal.liaoCanonicalFull p ν Λ A D hD w hwb hw).2, huw] with z hz heq hzD
  rw [Analysis.LocalEnergy.Singular.Lower.essLiminf_congr_ae D huw, hz hzD, ← heq]

/-- A bounded weak supersolution has a real canonical representative in the comparison class. -/
private theorem exists_canonical_super (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D : Set (Space n × ℝ)) (hD : IsOpen D) (u : Space n × ℝ → ℝ) (M : ℝ)
    (hu : Coefficient.IsWeakSupersolution p A D u)
    (hub : ∀ᵐ z ∂volume.restrict D, |u z| ≤ M) :
    ∃ U : Space n × ℝ → ℝ, (∀ z : D, (U z.val : EReal) = essLiminf D u z) ∧
      LowerSemicontinuousOn U D ∧
      Coefficient.IsSuperparabolic p A D (fun z => (U z : EReal)) ∧ U =ᵐ[volume.restrict D] u := by
  classical
  let U : Space n × ℝ → ℝ := fun z => if hz : z ∈ D then (essLiminf D u ⟨z, hz⟩).toReal else 0
  have hrep (z : D) : (U z.val : EReal) = essLiminf D u z := by
    have hconst (c : ℝ) : essLiminf D (fun _ => c) z = (c : EReal) :=
      Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt D hD _ z continuousAt_const
    have hlo := Analysis.LocalEnergy.Singular.Lower.essLiminf_mono_ae D
      (V := fun _ => -M) (W := u) (hub.mono fun _ hy => (abs_le.mp hy).1) z
    have hhi := Analysis.LocalEnergy.Singular.Lower.essLiminf_mono_ae D
      (V := u) (W := fun _ => M) (hub.mono fun _ hy => (abs_le.mp hy).2) z
    rw [hconst] at hlo hhi
    simpa only [U, dif_pos z.property] using
      EReal.coe_toReal (ne_of_lt (hhi.trans_lt (EReal.coe_lt_top M)))
        (ne_of_gt ((EReal.bot_lt_coe (-M)).trans_le hlo))
  have hlsc : LowerSemicontinuousOn (fun z => (U z : EReal)) D := by
    apply lowerSemicontinuous_restrict_iff.mp
    change LowerSemicontinuous (fun z : D => (U z.val : EReal))
    rw [funext hrep]
    exact full_lowerSemicontinuous D u
  have hlscReal : LowerSemicontinuousOn U D := by
    intro z hz a ha
    exact (hlsc z hz (a : EReal) (EReal.coe_lt_coe_iff.mpr ha)).mono
      fun _ hy => EReal.coe_lt_coe_iff.mp hy
  refine ⟨U, hrep, hlscReal, ⟨hD, hlsc, fun z _ => EReal.coe_ne_bot (U z), ?_, ?_⟩, ?_⟩
  · intro z hz
    exact subset_closure ⟨hz, EReal.coe_ne_top (U z)⟩
  · intro a b s t hab hst hbox g hgc hgp hbd z hz
    have hzD := hbox (subset_closure hz)
    change (g z : EReal) ≤ (U z : EReal)
    rw [hrep ⟨z, hzD⟩]
    exact (bounded_weak_box_comparison hn p ν Λ A D hD a b s t hab hst hbox
      g u M hu hub hgp hgc (fun y hy hyD => (hrep ⟨y, hyD⟩) ▸ hbd y hy)).2 z hz hzD
  · filter_upwards [full_eq_ae_of_bounded_weak_super p ν Λ A D hD u M hu hub,
      ae_restrict_mem hD.measurableSet] with z hz hzD
    exact EReal.coe_eq_coe_iff.mp ((hrep ⟨z, hzD⟩).trans (hz hzD))

/-- The two full essential-limit representatives are real-valued comparison competitors. -/
theorem exists_signed_canonical_competitors {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A] (Θ : PerronDomain n)
    (u v : Space n × ℝ → ℝ) (M : ℝ)
    (hu : PParabolic.Coefficient.IsWeakSupersolution p A Θ.carrier u)
    (hv : PParabolic.Coefficient.IsWeakSubsolution p A Θ.carrier v)
    (hub : ∀ᵐ z ∂(volume.restrict Θ.carrier), |u z| ≤ M)
    (hvb : ∀ᵐ z ∂(volume.restrict Θ.carrier), |v z| ≤ M) :
    ∃ U V : Space n × ℝ → ℝ,
      (∀ z : Θ.carrier, (U z.val : EReal) = essLiminf Θ.carrier u z) ∧
      (∀ z : Θ.carrier, (V z.val : EReal) = -essLiminf Θ.carrier (fun y => -v y) z) ∧
      LowerSemicontinuousOn U Θ.carrier ∧ UpperSemicontinuousOn V Θ.carrier ∧
      PParabolic.Coefficient.IsSuperparabolic p A Θ.carrier (fun z => (U z : EReal)) ∧
      PParabolic.Coefficient.IsSubparabolic p A Θ.carrier (fun z => (V z : EReal)) ∧
      U =ᵐ[(volume.restrict Θ.carrier)] u ∧ V =ᵐ[(volume.restrict Θ.carrier)] v := by
  obtain ⟨U, hU, hUl, hUs, hUae⟩ :=
    exists_canonical_super hn p ν Λ A Θ.carrier Θ.isOpen u M hu hub
  have hvNeg : Coefficient.IsWeakSupersolution p A Θ.carrier (-v) := by
    simpa only [neg_zero] using hv.neg (ν := ν) (Λ := Λ)
  have hvNegB : ∀ᵐ z ∂volume.restrict Θ.carrier, |-v z| ≤ M := by
    simpa only [abs_neg] using hvb
  obtain ⟨R, hR, hRl, hRs, hRae⟩ :=
    exists_canonical_super hn p ν Λ A Θ.carrier Θ.isOpen _ M hvNeg hvNegB
  refine ⟨U, fun z => -R z, hU, ?_, hUl, ?_, hUs, ?_, hUae, ?_⟩
  · intro z
    rw [EReal.coe_neg, hR z]
    rfl
  · exact continuous_neg.comp_lowerSemicontinuousOn_antitone hRl
      (fun _ _ hle => neg_le_neg hle)
  · change Coefficient.IsSuperparabolic p A Θ.carrier (fun z => -((-R z : ℝ) : EReal))
    simpa only [EReal.coe_neg, neg_neg] using hRs
  · exact hRae.mono fun z hz => (congrArg Neg.neg hz).trans (neg_neg (v z))

/-- The two signed cancellation lemmas give the full equation on the same gradient
when both corrections already satisfy equations on the test domain. -/
private theorem signed_competitor_solution (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A] {D : Set (Space n × ℝ)}
    {F H w : Space n × ℝ → ℝ} {aF GH J : Space n × ℝ → HilbertVec n}
    {S q : Space n × ℝ → ℝ} {h : ℝ}
    (hbal : ∀ᵐ z ∂volume.restrict D, S z + h + q z = 0)
    (hF : Coefficient.IsWeakSolutionWith p A D F aF S)
    (hH : Coefficient.IsWeakSolutionWith p (shiftedField A aF) D H GH (fun _ => h))
    (hw : Coefficient.IsWeakSolutionWith p (shiftedField A (aF + GH)) D w J q) :
    Coefficient.IsWeakSolutionWith p A D (F + H + w) (aF + GH + J) 0 :=
  Coefficient.IsWeakSolutionWith.of_super_and_sub
    (Internal.signed_competitor_super p ν Λ A D F H w aF GH J S q h hbal hF hH hw.to_super_and_sub.1)
    (Internal.signed_competitor_sub p ν Λ A D F H w aF GH J S q h hbal hF hH.to_super_and_sub.2 hw)

set_option linter.unusedVariables false in
/-- Each compact interior set has an open buffer where both signed competitors
eventually satisfy the homogeneous equation with their designated gradients. -/
theorem eventually_homogeneous_signed_competitors {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D₀ : Set (Space n)) (b T : ℝ) (hD₀ : ∃ r : ℝ, 0 < r ∧ D₀ = euclideanBall r) (hT : 0 < T)
    (Θ : PerronDomain n) (hΘ : closure Θ.carrier ⊆ (spaceTimeCylinder D₀ b (b + T)))
    (O : ℕ → CorrectionPartition b (b + T) n) (hO : ∀ j, closure (O j).carrier ⊆ Θ.carrier)
    (F H : Space n × ℝ → ℝ) (aF GH : Space n × ℝ → HilbertVec n) (S : Space n × ℝ → ℝ)
    (h : ℝ) (q : Space n × ℝ → ℝ)
    (hF : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D₀ b (b + T)) F aF S)
    (hFc : ∃ V : Set (Space n × ℝ), IsOpen V ∧
      closure (spaceTimeCylinder D₀ b (b + T)) ⊆ V ∧ ContinuousOn F V)
    (hh : h = 1 + lpNorm S ∞ (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
    (hq : ∀ z, q z = -S z - h)
    (Hj wm wt : ℕ → Space n × ℝ → ℝ) (Gj Jm Jt : ℕ → Space n × ℝ → HilbertVec n)
    (hH : PParabolic.Coefficient.IsWeakSolutionWith p (shiftedField A aF)
      Θ.carrier H GH (fun _ => h))
    (hHb : ∀ᵐ z ∂(volume.restrict Θ.carrier), 0 ≤ H z ∧ H z ≤ h * (z.2 - b))
    (hHj : ∀ j, PParabolic.Coefficient.IsWeakSubsolutionWith p (shiftedField A aF)
      (spaceTimeCylinder D₀ b (b + T)) (Hj j) (Gj j) (fun _ => h) ∧
      PParabolic.Coefficient.IsWeakSolutionWith p (shiftedField A aF)
        (O j).carrier (Hj j) (Gj j) (fun _ => h) ∧
      ((Hj j) =ᵐ[volume.restrict ((spaceTimeCylinder D₀ b (b + T)) \ (O j).carrier)] 0) ∧
      (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))),
        0 ≤ Hj j z ∧ Hj j z ≤ h * (z.2 - b)) ∧
      Hj j ≤ᵐ[(volume.restrict (spaceTimeCylinder D₀ b (b + T)))] Hj (j + 1))
    (hwm : ∀ m, PParabolic.Coefficient.IsWeakSupersolutionWith p (shiftedField A (aF + GH))
      (spaceTimeCylinder D₀ b (b + T)) (wm m) (Jm m) q ∧
      PParabolic.Coefficient.IsWeakSolutionWith p (shiftedField A (aF + GH))
        (O m).carrier (wm m) (Jm m) q ∧
      ((wm m) =ᵐ[volume.restrict ((spaceTimeCylinder D₀ b (b + T)) \ (O m).carrier)] 0) ∧
      (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))),
        -T * lpNorm q ∞ (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ≤ wm m z ∧ wm m z ≤ 0))
    (hwt : ∀ j, PParabolic.Coefficient.IsWeakSolutionWith p (shiftedField A (aF + Gj j))
      Θ.carrier (wt j) (Jt j) q ∧
      (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))),
        -T * lpNorm q ∞ (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ≤ wt j z ∧ wt j z ≤ 0))
    (hm : Monotone (fun j => (O j).carrier)) (hex : (⋃ j, (O j).carrier) = Θ.carrier) :
    let U := fun m => F + H + wm m;
    let V := fun j => F + Hj j + wt j;
    ∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ Θ.carrier →
      ∃ W : Set (Space n × ℝ), IsOpen W ∧ K ⊆ W ∧ IsCompact (closure W) ∧
        closure W ⊆ Θ.carrier ∧
        (∀ᶠ m : ℕ in atTop, PParabolic.Coefficient.IsWeakSolutionWith p A W (U m) (aF + GH + Jm m) 0) ∧
        (∀ᶠ j : ℕ in atTop, PParabolic.Coefficient.IsWeakSolutionWith p A W (V j) (aF + Gj j + Jt j) 0) := by
  dsimp only
  intro K hK hKΘ
  have hOpen (j : ℕ) : IsOpen (O j).carrier := (hwm j).2.1.1.isOpen
  obtain ⟨N, hKN⟩ := hK.elim_directed_cover (fun j => (O j).carrier) hOpen
    (hex.symm ▸ hKΘ) hm.directed_le
  let W := (O N).carrier
  have hWo : IsOpen W := hOpen N
  have hWΘ : W ⊆ Θ.carrier := subset_closure.trans (hO N)
  have hWc : IsCompact (closure W) := (Θ.isBounded.subset hWΘ).isCompact_closure
  have hFW := hF.restrict hWo (hWΘ.trans (subset_closure.trans hΘ))
  have hbal : ∀ᵐ z ∂volume.restrict W, S z + h + q z = 0 :=
    Eventually.of_forall fun z => by rw [hq z]; ring
  have hinside : ∀ᶠ j in atTop, W ⊆ (O j).carrier :=
    (eventually_ge_atTop N).mono fun _ hj => hm hj
  refine ⟨W, hWo, hKN, hWc, hO N, ?_, ?_⟩
  · exact hinside.mono fun m hmW => signed_competitor_solution p ν Λ A hbal hFW
      (hH.restrict hWo hWΘ) ((hwm m).2.1.restrict hWo hmW)
  · exact hinside.mono fun j hjW => signed_competitor_solution p ν Λ A hbal hFW
      ((hHj j).2.1.restrict hWo hjW) ((hwt j).1.restrict hWo hWΘ)

/-- A continuous boundary datum below a function almost everywhere near a point
bounds the ordinary lower limit of its full essential lower representative there. -/
private theorem canonical_liminf_ge_of_ae_collar (D : Set (Space n × ℝ)) (hD : IsOpen D)
    (ζ : Space n × ℝ) (F u : Space n × ℝ → ℝ) (U : Space n × ℝ → EReal)
    (hF : ContinuousAt F ζ) (hU : ∀ z : D, U z.val = essLiminf D u z)
    (N : Set (Space n × ℝ)) (hN : N ∈ 𝓝 ζ)
    (hu : ∀ᵐ z ∂volume.restrict (D ∩ N), F z ≤ u z) :
    (F ζ : EReal) ≤ liminf U (𝓝[D] ζ) := by
  apply (Filter.le_liminf_iff).2
  intro a ha
  obtain ⟨c, hac, hc⟩ := EReal.exists_between_coe_real ha
  have hnear : {y | c < F y} ∈ 𝓝 ζ := hF (lt_mem_nhds (EReal.coe_lt_coe_iff.mp hc))
  obtain ⟨O, hOsub, hO, hζO⟩ := mem_nhds_iff.mp (inter_mem hN hnear)
  have hcAe : ∀ᵐ y ∂(volume.restrict D).restrict O, c ≤ u y := by
    rw [Measure.restrict_restrict hO.measurableSet, inter_comm O D]
    have hsub : D ∩ O ⊆ D ∩ N := inter_subset_inter_right D (hOsub.trans inter_subset_left)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hu,
      ae_restrict_mem (hD.measurableSet.inter hO.measurableSet)] with y hy hyO
    exact (hOsub hyO.2).2.le.trans hy
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hO.mem_nhds hζO)] with y hyD hyO
  exact hac.trans_le ((Analysis.Internal.LocalEnergy.Singular.Lower.le_canonicalLower_of_ae_nhds
    D u ⟨y, hyD⟩ c O (hO.mem_nhds hyO) hcAe).trans_eq (hU ⟨y, hyD⟩).symm)

set_option linter.unusedVariables false in
/-- Bounded canonical representatives with the collar order belong to the full-frontier
Perron classes. -/
theorem canonical_mem_perron_classes {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A] (Θ : PerronDomain n)
    (f : C(frontier Θ.carrier, ℝ)) (F : Space n × ℝ → ℝ)
    (htrace : ∀ ζ : frontier Θ.carrier, f ζ = F ζ.val)
    (hF : ∀ ζ : frontier Θ.carrier, ContinuousAt F ζ.val) (u v U V : Space n × ℝ → ℝ)
    (M : ℝ) (hU : ∀ z ∈ Θ.carrier, |U z| ≤ M) (hV : ∀ z ∈ Θ.carrier, |V z| ≤ M)
    (hUl : ∀ z : Θ.carrier, (U z.val : EReal) = essLiminf Θ.carrier u z)
    (hVu : ∀ z : Θ.carrier, (V z.val : EReal) = -essLiminf Θ.carrier (fun y => -v y) z)
    (hs : PParabolic.Coefficient.IsSuperparabolic p A Θ.carrier (fun z => (U z : EReal)))
    (hb : PParabolic.Coefficient.IsSubparabolic p A Θ.carrier (fun z => (V z : EReal)))
    (hu : ∀ ζ : frontier Θ.carrier, ∃ N : Set (Space n × ℝ), N ∈ 𝓝 ζ.val ∧
      ∀ᵐ z ∂volume.restrict (Θ.carrier ∩ N), F z ≤ u z)
    (hv : ∀ ζ : frontier Θ.carrier, ∃ N : Set (Space n × ℝ), N ∈ 𝓝 ζ.val ∧
      ∀ᵐ z ∂volume.restrict (Θ.carrier ∩ N), v z ≤ F z) :
    (fun z => (U z : EReal)) ∈ PParabolic.Coefficient.upperPerronClass p A Θ f ∧
    (fun z => (V z : EReal)) ∈ PParabolic.Coefficient.lowerPerronClass p A Θ f := by
  refine ⟨⟨hs.2, ⟨-M, fun z hz => EReal.coe_le_coe_iff.mpr (abs_le.mp (hU z hz)).1⟩, ?_⟩,
    ⟨hb.2, ⟨M, fun z hz => EReal.coe_le_coe_iff.mpr (abs_le.mp (hV z hz)).2⟩, ?_⟩⟩
  · intro ζ
    rw [htrace ζ]
    obtain ⟨N, hN, hNu⟩ := hu ζ
    exact canonical_liminf_ge_of_ae_collar Θ.carrier Θ.isOpen ζ.val F u
      (fun z => (U z : EReal)) (hF ζ) hUl N hN hNu
  · intro ζ
    rw [htrace ζ]
    obtain ⟨N, hN, hNv⟩ := hv ζ
    have hneg (z : Θ.carrier) : -(V z.val : EReal) = essLiminf Θ.carrier (fun y => -v y) z := by
      rw [hVu z, neg_neg]
    have hlim := canonical_liminf_ge_of_ae_collar Θ.carrier Θ.isOpen ζ.val
      (fun z => -F z) (fun z => -v z) (-(fun z => (V z : EReal)))
      (hF ζ).neg hneg N hN (hNv.mono fun _ hy => neg_le_neg hy)
    rw [EReal.liminf_neg, EReal.coe_neg, EReal.neg_le_neg_iff] at hlim
    exact hlim

set_option linter.unusedVariables false in
/-- After relabeling by the background subsequence, the two canonical competitor
families have a common a.e. limit, with a further extraction for the lower family. -/
theorem exists_common_ae_canonical_competitor_limit {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (D₀ : Set (Space n)) (b T : ℝ) (hD₀ : ∃ r : ℝ, 0 < r ∧ D₀ = euclideanBall r)
    (hT : 0 < T) (Θ : PerronDomain n) (hΘ : closure Θ.carrier ⊆ (spaceTimeCylinder D₀ b (b + T)))
    (F H w : Space n × ℝ → ℝ) (Hj wm wt U V : ℕ → Space n × ℝ → ℝ)
    (hH : ∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))),
      Tendsto (fun j => Hj j z) atTop (𝓝 (H z)))
    (hw : ∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))),
      Tendsto (fun j => wm j z) atTop (𝓝 (w z)))
    (hwLp : MemLp w 2 (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
    (hwtLp : ∀ j, MemLp (wt j) 2 (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
    (hwt : Tendsto (fun j => eLpNorm (wt j - w) 2 (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
      atTop (𝓝 0))
    (hU : ∀ m, U m =ᵐ[(volume.restrict Θ.carrier)] F + H + wm m)
    (hV : ∀ j, V j =ᵐ[(volume.restrict Θ.carrier)] F + Hj j + wt j) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ z ∂(volume.restrict Θ.carrier),
      Tendsto (fun m => U m z) atTop (𝓝 (F z + H z + w z)) ∧
      Tendsto (fun j => V (σ j) z) atTop (𝓝 (F z + H z + w z)) := by
  obtain ⟨σ, hσ, hlim⟩ := Internal.common_ae_competitor_limit
    (spaceTimeCylinder D₀ b (b + T)) Θ (subset_closure.trans hΘ) F H w Hj wm wt
    (fun m z => (U m z : EReal)) (fun j z => (V j z : EReal)) hH hw hwLp hwtLp hwt
    (fun m => (hU m).mono fun _ hz => congrArg Real.toEReal hz)
    (fun j => (hV j).mono fun _ hz => congrArg Real.toEReal hz)
  refine ⟨σ, hσ, hlim.mono ?_⟩
  intro z hz
  exact ⟨EReal.tendsto_coe.mp hz.1, EReal.tendsto_coe.mp hz.2⟩

/-- A continuous representative on a neighborhood determines the full ambient
essential lower limit there. -/
private theorem perron_ess_liminf_eq_of_local_representative
    {D W : Set (Space n × ℝ)} (hD : IsOpen D) (hW : IsOpen W) (hWD : W ⊆ D)
    {f g : Space n × ℝ → ℝ} (hg : ContinuousOn g W) (hgf : g =ᵐ[volume.restrict W] f)
    {z : Space n × ℝ} (hz : z ∈ W) :
    essLiminf D f ⟨z, hWD hz⟩ = (g z : EReal) := by
  classical
  let w := W.piecewise g f
  have hwf : w =ᵐ[volume.restrict D] f := by
    filter_upwards [ae_restrict_of_ae (ae_imp_of_ae_restrict hgf)] with y hy
    by_cases h : y ∈ W
    · simpa only [w, piecewise_eq_of_mem W g f h] using hy h
    · exact piecewise_eq_of_notMem W g f h
  have hw : w =ᶠ[𝓝 z] g :=
    mem_of_superset (hW.mem_nhds hz) fun y hy => piecewise_eq_of_mem W g f hy
  have hwc : ContinuousAt w z := (hg.continuousAt (hW.mem_nhds hz)).congr hw.symm
  rw [Analysis.LocalEnergy.Singular.Lower.essLiminf_congr_ae D hwf.symm,
    Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt D hD w _ hwc,
    hw.eq_of_nhds]

/-- A common interior modulus upgrades a.e. convergence to locally uniform
convergence. A point of a.e. convergence in each small open ball controls
the Cauchy differences throughout that ball. -/
private theorem perron_locally_uniformly_on_of_ae_limit
    {D : Set (Space n × ℝ)} (hD : IsOpen D) (F : ℕ → Space n × ℝ → ℝ)
    (u : Space n × ℝ → ℝ) (hae : ∀ᵐ x ∂volume.restrict D,
      Tendsto (fun i => F i x) atTop (𝓝 (u x)))
    (hmod : ∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ D → ∃ α C : ℝ, 0 < α ∧
      ∀ᶠ i in atTop, ∀ x ∈ K, ∀ y ∈ K, dist (F i x) (F i y) ≤ C * dist x y ^ α) :
    ∃ v : Space n × ℝ → ℝ, v =ᵐ[volume.restrict D] u ∧
      TendstoLocallyUniformlyOn F v atTop D := by
  have hcauchy (ε : ℝ) (hε : 0 < ε) (x : Space n × ℝ) (hx : x ∈ D) :
      ∃ s ∈ 𝓝 x, s ⊆ D ∧ ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, ∀ z ∈ s,
        dist (F i z) (F j z) ≤ 3 * (ε / 4) := by
    obtain ⟨R, hR, hRD⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds hx)
    let r := R / 2
    have hr : 0 < r := half_pos hR
    have hrD : Metric.closedBall x r ⊆ D :=
      (Metric.closedBall_subset_ball (half_lt_self hR)).trans hRD
    obtain ⟨α, C, hα, hmodK⟩ := hmod (Metric.closedBall x r) (isCompact_closedBall x r) hrD
    have hprofile : Continuous (fun t : ℝ => C * t ^ α) :=
      continuous_const.mul (Real.continuous_rpow_const hα.le)
    have hsmall : {t : ℝ | C * t ^ α < ε / 4} ∈ 𝓝 0 :=
      hprofile.continuousAt (gt_mem_nhds (by simpa only [Real.zero_rpow hα.ne', mul_zero]
        using (show 0 < ε / 4 by positivity)))
    obtain ⟨δ, hδ, hδsmall⟩ := Metric.mem_nhds_iff.mp hsmall
    let s := Metric.ball x (min r (δ / 2))
    have hxS : x ∈ s := Metric.mem_ball_self (lt_min hr (half_pos hδ))
    have hsK : s ⊆ Metric.closedBall x r :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans Metric.ball_subset_closedBall
    have hsD := hsK.trans hrD
    have haeS := ae_restrict_of_ae_restrict_of_subset hsD hae
    let : NeZero ((volume : Measure (Space n × ℝ)).restrict s) :=
      ⟨by
        intro hzero
        have hmass := congrArg (fun μ : Measure (Space n × ℝ) => μ univ) hzero
        simp only [Measure.restrict_apply_univ, Measure.coe_zero, Pi.zero_apply] at hmass
        exact Metric.isOpen_ball.measure_ne_zero _ ⟨x, hxS⟩ hmass⟩
    obtain ⟨y, hyS, hy⟩ := ((ae_restrict_mem Metric.isOpen_ball.measurableSet).and haeS).exists
    have hdiff : ∀ᶠ i in atTop, ∀ z ∈ s, dist (F i z) (F i y) < ε / 4 := by
      filter_upwards [hmodK] with i hi z hz
      have hzy : dist z y < δ := by
        have hzx : dist z x < δ / 2 := (Metric.mem_ball.mp hz).trans_le (min_le_right _ _)
        have hyx : dist y x < δ / 2 := (Metric.mem_ball.mp hyS).trans_le (min_le_right _ _)
        have htri := dist_triangle_right z y x
        linarith
      have hball : dist z y ∈ Metric.ball (0 : ℝ) δ := by
        simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hzy
      exact (hi z (hsK hz) y (hsK hyS)).trans_lt (hδsmall hball)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hdiff
    obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (ε / 4) (by positivity)
    refine ⟨s, Metric.isOpen_ball.mem_nhds hxS, hsD, max N₁ N₂, fun i hi j hj z hz => ?_⟩
    have hiy := hN₁ i ((le_max_left _ _).trans hi) z hz
    have hjy := hN₁ j ((le_max_left _ _).trans hj) z hz
    have hij := hN₂ i ((le_max_right _ _).trans hi) j ((le_max_right _ _).trans hj)
    have htriangle := dist_triangle4 (F i z) (F i y) (F j y) (F j z)
    rw [dist_comm (F j y) (F j z)] at htriangle
    linarith
  let v (z : Space n × ℝ) := limUnder atTop (fun i => F i z)
  have hv (z : Space n × ℝ) (hz : z ∈ D) : Tendsto (fun i => F i z) atTop (𝓝 (v z)) := by
    apply CauchySeq.tendsto_limUnder
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨s, hs, _, N, hN⟩ := hcauchy ε hε z hz
    exact ⟨N, fun i hi j hj => (hN i hi j hj z (mem_of_mem_nhds hs)).trans_lt (by linarith)⟩
  refine ⟨v, ?_, Metric.tendstoLocallyUniformlyOn_iff.mpr ?_⟩
  · filter_upwards [hae, ae_restrict_mem hD.measurableSet] with z hzu hz
    exact tendsto_nhds_unique (hv z hz) hzu
  · intro ε hε x hx
    obtain ⟨s, hs, hsD, N, hN⟩ := hcauchy ε hε x hx
    refine ⟨s, nhdsWithin_le_nhds hs, eventually_atTop.mpr ⟨N, fun i hi z hz => ?_⟩⟩
    have hle : dist (v z) (F i z) ≤ 3 * (ε / 4) :=
      le_of_tendsto ((hv z (hsD hz)).dist tendsto_const_nhds)
        (eventually_atTop.mpr ⟨N, fun j hj => hN j hj i hi z hz⟩)
    exact hle.trans_lt (by linarith)

/-- Eventually homogeneous canonical competitors share a locally uniform
continuous realization of their common almost-everywhere limit. -/
theorem eventually_homogeneous_canonical_common_limit {n : ℕ}
    (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (Θ : PerronDomain n) (u : Space n × ℝ → ℝ)
    (U V : ℕ → Space n × ℝ → ℝ)
    (hU : ∀ m, ∀ z : Θ.carrier, ((U m) z.val : EReal) = essLiminf Θ.carrier (U m) z)
    (hV : ∀ j, ∀ z : Θ.carrier, ((V j) z.val : EReal) = -essLiminf Θ.carrier (fun y => -(V j) y) z)
    (M : ℝ) (hM : ∀ i z, z ∈ Θ.carrier → |U i z| ≤ M ∧ |V i z| ≤ M)
    (hae : ∀ᵐ z ∂(volume.restrict Θ.carrier), Tendsto (fun m => U m z) atTop (𝓝 (u z)) ∧
      Tendsto (fun j => V j z) atTop (𝓝 (u z)))
    (heq : ∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ Θ.carrier →
      ∃ W : Set (Space n × ℝ), IsOpen W ∧ K ⊆ W ∧ IsCompact (closure W) ∧ closure W ⊆ Θ.carrier ∧
        (∀ᶠ m : ℕ in atTop, PParabolic.Coefficient.IsWeakSolution p A W (U m)) ∧
        (∀ᶠ j : ℕ in atTop, PParabolic.Coefficient.IsWeakSolution p A W (V j))) :
    (∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ Θ.carrier →
      ∃ W : Set (Space n × ℝ), IsOpen W ∧ K ⊆ W ∧ W ⊆ Θ.carrier ∧
        (∀ᶠ m : ℕ in atTop, ContinuousOn (U m) W) ∧
        (∀ᶠ j : ℕ in atTop, ContinuousOn (V j) W)) ∧
    ∃ v : Space n × ℝ → ℝ, ContinuousOn v Θ.carrier ∧ v =ᵐ[(volume.restrict Θ.carrier)] u ∧
      TendstoLocallyUniformlyOn U v atTop Θ.carrier ∧
      TendstoLocallyUniformlyOn V v atTop Θ.carrier := by
  classical
  have hbuffer (K : Set (Space n × ℝ)) (hK : IsCompact K) (hKΘ : K ⊆ Θ.carrier) :
      ∃ W : Set (Space n × ℝ), IsOpen W ∧ K ⊆ W ∧ W ⊆ Θ.carrier ∧
        ∃ α C : ℝ, 0 < α ∧
        (∀ᶠ i in atTop, ContinuousOn (U i) W ∧
          ∀ x ∈ K, ∀ y ∈ K, dist (U i x) (U i y) ≤ C * dist x y ^ α) ∧
        (∀ᶠ i in atTop, ContinuousOn (V i) W ∧
          ∀ x ∈ K, ∀ y ∈ K, dist (V i x) (V i y) ≤ C * dist x y ^ α) := by
    obtain ⟨W, hW, hKW, _, hclW, hWU, hWV⟩ := heq K hK hKΘ
    have hWΘ := subset_closure.trans hclW
    have hA : IsPStructure p ν Λ A := inferInstance
    obtain ⟨α, C, hα, _, _, hmod⟩ :=
      PParabolic.Coefficient.Internal.bounded_homogeneous_interior_modulus_open
        hn p ν Λ hA.ν_pos hA.Λ_pos W hW K hK hKW M
    have hbound (f : Space n × ℝ → ℝ) (hf : ∀ z ∈ Θ.carrier, |f z| ≤ M) :
        ∀ᵐ z ∂volume.restrict W, |f z| ≤ M :=
      (ae_restrict_mem hW.measurableSet).mono fun z hz => hf z (hWΘ hz)
    have htransfer {f g : Space n × ℝ → ℝ} (hg : ContinuousOn g W) (hfg : EqOn f g W)
        (hm : ∀ x ∈ K, ∀ y ∈ K, |g x - g y| ≤ C * dist x y ^ α) :
        ContinuousOn f W ∧ ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) ≤ C * dist x y ^ α := by
      refine ⟨hg.congr hfg, fun x hx y hy => ?_⟩
      rw [hfg (hKW hx), hfg (hKW hy), Real.dist_eq]
      exact hm x hx y hy
    refine ⟨W, hW, hKW, hWΘ, α, C, hα, ?_, ?_⟩
    · filter_upwards [hWU] with i hi
      obtain ⟨g, hg, hgf, hm⟩ := hmod A (U i) hi (hbound (U i) fun z hz => (hM i z hz).1)
      refine htransfer hg (fun z hz => EReal.coe_eq_coe_iff.mp ?_) hm
      exact (hU i ⟨z, hWΘ hz⟩).trans
        (perron_ess_liminf_eq_of_local_representative Θ.isOpen hW hWΘ hg hgf hz)
    · filter_upwards [hWV] with i hi
      obtain ⟨g, hg, hgf, hm⟩ := hmod A (V i) hi (hbound (V i) fun z hz => (hM i z hz).2)
      have hneg : (fun z => -g z) =ᵐ[volume.restrict W] fun z => -V i z :=
        hgf.mono fun _ hz => congrArg Neg.neg hz
      refine htransfer hg (fun z hz => EReal.coe_eq_coe_iff.mp ?_) hm
      rw [hV i ⟨z, hWΘ hz⟩,
        perron_ess_liminf_eq_of_local_representative Θ.isOpen hW hWΘ hg.neg hneg hz,
        Pi.neg_apply, EReal.coe_neg, neg_neg]
  have hcont (K : Set (Space n × ℝ)) (hK : IsCompact K) (hKΘ : K ⊆ Θ.carrier) :
      ∃ W : Set (Space n × ℝ), IsOpen W ∧ K ⊆ W ∧ W ⊆ Θ.carrier ∧
        (∀ᶠ i in atTop, ContinuousOn (U i) W) ∧ (∀ᶠ i in atTop, ContinuousOn (V i) W) := by
    obtain ⟨W, hW, hKW, hWΘ, _, _, _, hWU, hWV⟩ := hbuffer K hK hKΘ
    exact ⟨W, hW, hKW, hWΘ, hWU.mono fun _ h => h.1, hWV.mono fun _ h => h.1⟩
  obtain ⟨v, hvu, hUv⟩ := perron_locally_uniformly_on_of_ae_limit Θ.isOpen U u
    (hae.mono fun _ h => h.1) (fun K hK hKΘ => by
      obtain ⟨_, _, _, _, α, C, hα, hUmod, _⟩ := hbuffer K hK hKΘ
      exact ⟨α, C, hα, hUmod.mono fun _ h => h.2⟩)
  obtain ⟨w, hwu, hVw⟩ := perron_locally_uniformly_on_of_ae_limit Θ.isOpen V u
    (hae.mono fun _ h => h.2) (fun K hK hKΘ => by
      obtain ⟨_, _, _, _, α, C, hα, _, hVmod⟩ := hbuffer K hK hKΘ
      exact ⟨α, C, hα, hVmod.mono fun _ h => h.2⟩)
  have hcontinuous (F : ℕ → Space n × ℝ → ℝ) (g : Space n × ℝ → ℝ)
      (hFg : TendstoLocallyUniformlyOn F g atTop Θ.carrier)
      (hF : ∀ W : Set (Space n × ℝ),
        (∀ᶠ i in atTop, ContinuousOn (U i) W) → (∀ᶠ i in atTop, ContinuousOn (V i) W) →
        ∀ᶠ i in atTop, ContinuousOn (F i) W) : ContinuousOn g Θ.carrier := by
    intro z hz
    obtain ⟨W, hW, hzW, hWΘ, hWU, hWV⟩ :=
      hcont {z} isCompact_singleton (singleton_subset_iff.mpr hz)
    exact (((hFg.mono hWΘ).continuousOn (hF W hWU hWV).frequently).continuousAt
      (hW.mem_nhds (hzW (mem_singleton z)))).continuousWithinAt
  have hv := hcontinuous U v hUv (fun _ h _ => h)
  have hw := hcontinuous V w hVw (fun _ _ h => h)
  have hwv : EqOn w v Θ.carrier :=
    Measure.eqOn_open_of_ae_eq (hwu.trans hvu.symm) Θ.isOpen hw hv
  exact ⟨hcont, v, hv, hvu, hUv, hVw.congr_right hwv⟩

set_option linter.unusedVariables false in
/-- In dimension at least one, for a structural resolutivity field locally uniform convergence
of the two sequences in the Perron sandwich identifies both envelopes pointwise with the common
continuous limit on the Perron domain. -/
theorem perron_pointwise_squeeze {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A] (Θ : PerronDomain n)
    (f : C(frontier Θ.carrier, ℝ)) (U V : ℕ → Space n × ℝ → ℝ) (u : Space n × ℝ → ℝ)
    (hu : ContinuousOn u Θ.carrier)
    (hUV : ∀ m j (z : Θ.carrier),
      (V j z.val : EReal) ≤ PParabolic.Coefficient.lowerPerronEnvelope p A Θ f z ∧
      PParabolic.Coefficient.lowerPerronEnvelope p A Θ f z ≤
        PParabolic.Coefficient.upperPerronEnvelope p A Θ f z ∧
      PParabolic.Coefficient.upperPerronEnvelope p A Θ f z ≤ (U m z.val : EReal))
    (hU : TendstoLocallyUniformlyOn U u atTop Θ.carrier)
    (hV : TendstoLocallyUniformlyOn V u atTop Θ.carrier) :
    ∀ z : Θ.carrier, PParabolic.Coefficient.lowerPerronEnvelope p A Θ f z =
        PParabolic.Coefficient.upperPerronEnvelope p A Θ f z ∧
      PParabolic.Coefficient.upperPerronEnvelope p A Θ f z = (u z.val : EReal) := by
  intro z
  have hlower : (u z.val : EReal) ≤ PParabolic.Coefficient.lowerPerronEnvelope p A Θ f z :=
    le_of_tendsto' (EReal.tendsto_coe.mpr (hV.tendsto_at z.property)) (fun j => (hUV 0 j z).1)
  have hupper : PParabolic.Coefficient.upperPerronEnvelope p A Θ f z ≤ (u z.val : EReal) :=
    ge_of_tendsto' (EReal.tendsto_coe.mpr (hU.tendsto_at z.property)) (fun m => (hUV m 0 z).2.2)
  have horder := (hUV 0 0 z).2.1
  exact ⟨le_antisymm horder (hupper.trans hlower), le_antisymm hupper (hlower.trans horder)⟩

/-- A pointwise essential-limit representative inherits the original essential bound. -/
private theorem perron_canonical_abs_le (D : Set (Space n × ℝ)) (hD : IsOpen D)
    {u U : Space n × ℝ → ℝ} {M : ℝ} (hb : ∀ᵐ z ∂volume.restrict D, |u z| ≤ M)
    (hU : ∀ z : D, (U z.val : EReal) = essLiminf D u z) :
    ∀ z ∈ D, |U z| ≤ M := by
  intro z hz
  let x : D := ⟨z, hz⟩
  have hlo := Analysis.LocalEnergy.Singular.Lower.essLiminf_mono_ae D
    (V := fun _ => -M) (W := u) (hb.mono fun _ hy => (abs_le.mp hy).1) x
  have hhi := Analysis.LocalEnergy.Singular.Lower.essLiminf_mono_ae D
    (V := u) (W := fun _ => M) (hb.mono fun _ hy => (abs_le.mp hy).2) x
  rw [Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt D hD _ x
    continuousAt_const, ← hU x] at hlo hhi
  exact abs_le.mpr ⟨EReal.coe_le_coe_iff.mp hlo, EReal.coe_le_coe_iff.mp hhi⟩

/-- The homogeneous equation transfers to the canonical function on each open buffer. -/
private theorem perron_weak_solution_of_ae_eq (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    {D : Set (Space n × ℝ)} {u U : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : Coefficient.IsWeakSolutionWith p A D u G)
    (huU : u =ᵐ[volume.restrict D] U) : Coefficient.IsWeakSolution p A D U := by
  refine ⟨G, WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hu.1.isOpen
    (raw_energy_congr_ae_open hu.1.rawEnergy huU) hu.1.source_memLp, ?_⟩
  intro φ
  have hpair : Coefficient.weakIntegrand A u G φ =ᵐ[volume.restrict D]
      Coefficient.weakIntegrand A U G φ := by
    filter_upwards [huU] with z hz
    simp only [Coefficient.weakIntegrand, hz]
  rw [← integral_congr_ae hpair]
  exact hu.2 φ

/-- Bounded-source traces are resolutive by the two signed correction families. -/
private theorem perron_resolutive_of_source_trace {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D₀ : Set (Space n)) (b T : ℝ) (hD₀ : ∃ r : ℝ, 0 < r ∧ D₀ = euclideanBall r)
    (hT : 0 < T) (Θ : PerronDomain n) (hΘ : closure Θ.carrier ⊆ spaceTimeCylinder D₀ b (b + T))
    (F : Space n × ℝ → ℝ) (aF : Space n × ℝ → HilbertVec n) (S : Space n × ℝ → ℝ)
    (hFc : ∃ V : Set (Space n × ℝ), IsOpen V ∧ closure (spaceTimeCylinder D₀ b (b + T)) ⊆ V ∧
      ContinuousOn F V)
    (haF : MemLp aF p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
    (hF : Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D₀ b (b + T)) F aF S)
    (f : C(frontier Θ.carrier, ℝ)) (htrace : ∀ ζ : frontier Θ.carrier, f ζ = F ζ.val) :
    Coefficient.IsResolutive p A Θ f := by
  let Q := spaceTimeCylinder D₀ b (b + T)
  let μ := volume.restrict Q
  let h := 1 + lpNorm S ∞ μ
  let q : Space n × ℝ → ℝ := fun z => -S z - h
  have hh : 0 < h := add_pos_of_pos_of_nonneg zero_lt_one lpNorm_nonneg
  have hΘQ : Θ.carrier ⊆ Q := subset_closure.trans hΘ
  obtain ⟨hq, hqneg, _⟩ := bounded_correction_sources D₀ b T hD₀ hT S hF.1.source_memLp
  obtain ⟨O, hOc, hmono, hex, hslab, _⟩ :=
    exists_correction_partition_exhaustion D₀ b T hD₀ hT Θ hΘ
  have hO (j : ℕ) := (hOc j).2
  obtain ⟨CH, _, hpositive⟩ := exists_positive_interior_corrections hn p ν Λ A D₀ b T hD₀ hT aF haF h hh
  obtain ⟨P, _, hHj, hGj⟩ := hpositive Θ hΘ O hO hmono hex
  let Hj (j : ℕ) := -(P j).value
  let Gj (j : ℕ) := -(P j).gradient
  obtain ⟨H, GH, hHlim, _, _, hHb, hHzero, _, hHenergy, hHeq, hGinMeasure, ha, B, haB, hajB⟩ :=
    positive_interior_correction_limit hn p ν Λ A D₀ b T hD₀ hT Θ hΘ aF haF h hh
      O hO hmono hex Hj Gj hHj CH hGj
  let a := aF + GH
  let aj (j : ℕ) := aF + Gj j
  obtain ⟨CJ, _, hnegative⟩ :=
    exists_negative_interior_correction_limits hn p ν Λ A D₀ b T hD₀ hT q hq hqneg B
  obtain ⟨Wj, W, wt, w, Jt, J, hWj, hW, hw, hwt, hJmB, _, _, _⟩ :=
    hnegative Θ hΘ O hO hmono hex aj a ha hajB haB
  obtain ⟨hwAE, hwP, hw2, hwBound, hwZero, hJ, hwEnergy⟩ := hw
  obtain ⟨_, hJinMeasure, hwteq⟩ :=
    negative_interior_limit_equations hn p ν Λ A D₀ b T hD₀ hT Θ hΘ O hO hmono hex
      aj a ha B hajB haB q hq hqneg Wj W hWj hW wt w hw2 (fun j => (hwt j).2.2.1)
      hwP (fun j => (hwt j).2.1) Jt J (fun j => (hwt j).2.2.2.2.2.2) hwEnergy
  let wm (m : ℕ) := (W m).value
  let Jm (m : ℕ) := (W m).gradient
  have hwmZero (m : ℕ) : wm m =ᵐ[volume.restrict (Q \ (O m).carrier)] 0 := by
    filter_upwards [ae_restrict_mem (hF.1.isOpen.measurableSet.diff
      (hHj m).2.1.1.isOpen.measurableSet)]
      with z hz
    change (W m).value z = 0
    unfold CorrectionSlabs.value
    refine Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun hi => hz.2 ?_) _
    have hzi : z ∈ (O m).carrier ∩ (univ ×ˢ Ioo ((O m).time i.castSucc) ((O m).time i.succ)) :=
      hslab m i ▸ hi
    exact hzi.1
  have hwm (m : ℕ) : Coefficient.IsWeakSupersolutionWith p (shiftedField A a) Q (wm m) (Jm m) q ∧
      Coefficient.IsWeakSolutionWith p (shiftedField A a) (O m).carrier (wm m) (Jm m) q ∧
      (wm m =ᵐ[volume.restrict (Q \ (O m).carrier)] 0) ∧
      ∀ᵐ z ∂μ, -T * lpNorm q ∞ μ ≤ wm m z ∧ wm m z ≤ 0 := by
    obtain ⟨hs, he⟩ := (interior_correction_zero_extension hn p ν Λ A D₀ b T hD₀ hT a ha
      q hq (hqneg.mono fun _ hz => hz.trans (by norm_num))).1 (O m) ((hO m).trans hΘQ) (W m) (hW m)
    exact ⟨hs, he, hwmZero m, hwBound.mono fun _ hz => hz.2.2.2 m⟩
  have hHjZero (j : ℕ) : Hj j =ᵐ[volume.restrict (Q \ Θ.carrier)] 0 :=
    (hHj j).2.2.1.filter_mono (ae_mono (Measure.restrict_mono
      (sdiff_subset_sdiff_right (subset_closure.trans (hO j))) le_rfl))
  have hwmZeroΘ (m : ℕ) : wm m =ᵐ[volume.restrict (Q \ Θ.carrier)] 0 :=
    (hwmZero m).filter_mono (ae_mono (Measure.restrict_mono
      (sdiff_subset_sdiff_right (subset_closure.trans (hO m))) le_rfl))
  -- The negative gradient subsequence proves the fixed-background bound.
  -- The positive background subsequence is used for the subsequent limit.
  obtain ⟨ρ, τ, hρ, hτ, hρae, hτae, _⟩ :=
    exists_global_gradient_subsequences hn p D₀ b T hD₀ hT Θ hΘ Hj wm H w Gj Jm GH J aF
      (fun j => (hHj j).1.1.rawEnergy) (fun m => (hwm m).1.1.rawEnergy)
      hHenergy hwEnergy haF hHjZero hwmZeroΘ hHzero hwZero
      hGinMeasure hJinMeasure CH CJ hGj hJmB
  have hA : IsResolutivityStructure p ν Λ A := inferInstance
  obtain ⟨C, _, hfixed⟩ := negative_correction_fixed_background_bound hn p ν Λ
    hA.ν_pos hA.Λ_pos D₀ b T hD₀ hT q hq hqneg B
  have hwtLp (j : ℕ) := (hwt j).2.2.1.1
  have hwtSq := negative_correction_background_limit hn p ν Λ A D₀ b T hD₀ hT aj a ha B hajB
    J hJ ρ hρ hρae wt w hw2.1 hwtLp C
    (hfixed A Θ hΘ O hO hmono hex aj a ha hajB haB Wj W hWj hW wt w
      hw2 (fun j => (hwt j).2.2.1) J hJ τ hτ hτae)
  have hwtL2 : Tendsto (fun j => eLpNorm (wt (ρ j) - w) 2 μ) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hwtSq
    have hnorm : Tendsto (fun j => lpNorm (wt (ρ j) - w) 2 μ) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq_eq_abs,
        abs_of_nonneg lpNorm_nonneg] using hsqrt
    have he : Tendsto (fun j => ENNReal.ofReal (lpNorm (wt (ρ j) - w) 2 μ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
    exact he.congr fun j => ofReal_lpNorm ((hwtLp (ρ j)).sub hw2.1)
  have hHbΘ : ∀ᵐ z ∂volume.restrict Θ.carrier, 0 ≤ H z ∧ H z ≤ h * (z.2 - b) :=
    ae_restrict_of_ae_restrict_of_subset hΘQ (hHb.mono fun _ hz => ⟨hz.1, hz.2.1⟩)
  have hwtData (j : ℕ) : Coefficient.IsWeakSolutionWith p (shiftedField A (aj j))
      Θ.carrier (wt j) (Jt j) q ∧
      ∀ᵐ z ∂μ, -T * lpNorm q ∞ μ ≤ wt j z ∧ wt j z ≤ 0 :=
    ⟨(hwteq j).1, (hwt j).2.2.2.1.mono fun _ hz => ⟨hz.1, hz.2.1⟩⟩
  let u (m : ℕ) := F + H + wm m
  let v (j : ℕ) := F + Hj j + wt j
  obtain ⟨M, hu, hv⟩ := signed_correction_competitors hn p ν Λ A D₀ b T hD₀ hT Θ hΘ O hO
    F H aF GH S h q hF hFc rfl (fun _ => rfl) Hj wm wt Gj Jm Jt hHeq hHbΘ hHj hwm hwtData
  choose U V hUl hVu _ _ hUs hVs hUae hVae using fun i =>
    exists_signed_canonical_competitors hn p ν Λ A Θ (u i) (v i) M
      ⟨_, (hu i).1⟩ ⟨_, (hv i).1⟩ (hu i).2.1 (hv i).2.1
  have hUbound (m : ℕ) := perron_canonical_abs_le Θ.carrier Θ.isOpen (hu m).2.1 (hUl m)
  have hVbound (j : ℕ) : ∀ z ∈ Θ.carrier, |V j z| ≤ M := by
    have hneg : ∀ x : Θ.carrier, ((-V j x.val : ℝ) : EReal) =
        essLiminf Θ.carrier (fun y => -v j y) x := by
      intro x
      rw [EReal.coe_neg, hVu j x, neg_neg]
    have hb : ∀ᵐ z ∂volume.restrict Θ.carrier, |-v j z| ≤ M :=
      (hv j).2.1.mono fun _ hz => by simpa only [abs_neg] using hz
    simpa only [abs_neg] using perron_canonical_abs_le Θ.carrier Θ.isOpen (U := fun z => -V j z) hb hneg
  have hFat (ζ : frontier Θ.carrier) : ContinuousAt F ζ.val := by
    obtain ⟨N, hN, hsub, hcont⟩ := hFc
    exact hcont.continuousAt (hN.mem_nhds (hsub (subset_closure (hΘ
      (frontier_subset_closure ζ.property)))))
  have hclasses (i : ℕ) := canonical_mem_perron_classes hn p ν Λ A Θ f F htrace hFat
    (u i) (v i) (U i) (V i) M (hUbound i) (hVbound i) (hUl i) (hVu i)
    (hUs i) (hVs i) (hu i).2.2 (hv i).2.2
  -- Extract once more along the positive background indices for the lower family.
  obtain ⟨κ, hκ, hlim⟩ := exists_common_ae_canonical_competitor_limit hn p D₀ b T hD₀ hT Θ hΘ
    F H w (Hj ∘ ρ) wm (wt ∘ ρ) U (V ∘ ρ)
    (hHlim.mono fun _ hz => hz.comp hρ.tendsto_atTop) hwAE hw2.1
    (fun j => hwtLp (ρ j)) hwtL2 hUae (fun j => hVae (ρ j))
  let σ := ρ ∘ κ
  have hσ := hρ.comp hκ
  have heq := eventually_homogeneous_signed_competitors hn p ν Λ A D₀ b T hD₀ hT Θ hΘ O hO
    F H aF GH S h q hF hFc rfl (fun _ => rfl) Hj wm wt Gj Jm Jt hHeq hHbΘ hHj hwm hwtData hmono hex
  obtain ⟨_, L, hLc, _, hUL, hVL⟩ := eventually_homogeneous_canonical_common_limit hn p ν Λ A Θ
    (fun z => F z + H z + w z) U (V ∘ σ)
    (fun m x => (hUl m x).trans
      (Analysis.LocalEnergy.Singular.Lower.essLiminf_congr_ae Θ.carrier (hUae m).symm x))
    (fun j x => (hVu (σ j) x).trans (congrArg Neg.neg
      (Analysis.LocalEnergy.Singular.Lower.essLiminf_congr_ae Θ.carrier
        ((hVae (σ j)).symm.mono fun _ hz => congrArg Neg.neg hz) x)))
    M (fun i z hz => ⟨hUbound i z hz, hVbound (σ i) z hz⟩) hlim (by
      intro K hK hKΘ
      obtain ⟨N, hN, hKN, hNc, hNΘ, hNu, hNv⟩ := heq K hK hKΘ
      have hsub := subset_closure.trans hNΘ
      exact ⟨N, hN, hKN, hNc, hNΘ,
        hNu.mono fun m hm => perron_weak_solution_of_ae_eq p ν Λ A hm
          (ae_restrict_of_ae_restrict_of_subset hsub (hUae m).symm),
        (hσ.tendsto_atTop.eventually hNv).mono fun j hj => perron_weak_solution_of_ae_eq p ν Λ A hj
          (ae_restrict_of_ae_restrict_of_subset hsub (hVae (σ j)).symm)⟩)
  have horder := perron_order_of_canonical_competitors hn p ν Λ A Θ f
    (fun m z => (U m z : EReal)) (fun j z => (V (σ j) z : EReal))
    (fun m => (hclasses m).1) (fun j => (hclasses (σ j)).2)
  exact fun z => (perron_pointwise_squeeze hn p ν Λ A Θ f U (V ∘ σ) L hLc horder hUL hVL z).1

/-- Uniform density of the resolutive bounded-source traces gives resolutivity for every
continuous full-frontier datum. -/
theorem isResolutive_of_bounded_source_density {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D₀ : Set (Space n)) (b T : ℝ) (hD₀ : ∃ r : ℝ, 0 < r ∧ D₀ = euclideanBall r) (hT : 0 < T)
    (Θ : PerronDomain n) (hΘ : closure Θ.carrier ⊆ (spaceTimeCylinder D₀ b (b + T)))
    (f : C(frontier Θ.carrier, ℝ)) : PParabolic.Coefficient.IsResolutive p A Θ f := by
  let G : Set (C(frontier Θ.carrier, ℝ)) := {g |
    ∃ (F : Space n × ℝ → ℝ) (J : Space n × ℝ → HilbertVec n) (S : Space n × ℝ → ℝ),
      (∃ V : Set (Space n × ℝ), IsOpen V ∧ closure (spaceTimeCylinder D₀ b (b + T)) ⊆ V ∧
        ContinuousOn F V) ∧
      MemLp J p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ∧
      Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D₀ b (b + T)) F J S ∧
      ∀ ζ : frontier Θ.carrier, g ζ = F ζ.val}
  refine Internal.perron_uniform_density_transfer p ν Λ A Θ G ?_ ?_ f
  · intro g ε hε
    obtain ⟨F, J, S, hFc, hJ, hF, herr⟩ :=
      exists_resolutivity_bounded_source_data hn p ν Λ A D₀ b T hD₀ hT Θ hΘ g (ε / 2) (half_pos hε)
    obtain ⟨V, hVo, hV, hcont⟩ := hFc
    let g₀ : C(frontier Θ.carrier, ℝ) := ⟨fun ζ => F ζ.val,
      hcont.comp_continuous continuous_subtype_val (fun ζ =>
        hV (subset_closure (hΘ (frontier_subset_closure ζ.property))))⟩
    refine ⟨g₀, ⟨F, J, S, ⟨V, hVo, hV, hcont⟩, hJ, hF, fun _ => rfl⟩, ?_⟩
    apply lt_of_le_of_lt (Real.sSup_le ?_ (half_pos hε).le) (half_lt_self hε)
    rintro - ⟨ζ, rfl⟩
    exact (abs_sub_comm (g ζ) (F ζ.val)).trans_le (herr ζ).le
  · rintro g ⟨F, J, S, hFc, hJ, hF, htrace⟩
    exact perron_resolutive_of_source_trace hn p ν Λ A D₀ b T hD₀ hT Θ hΘ F J S hFc hJ hF g htrace

end PParabolic.Coefficient.Internal
