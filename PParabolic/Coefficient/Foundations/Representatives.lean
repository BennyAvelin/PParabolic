/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Foundations.Geometry
import all PParabolic.Equation.Weak.TruncatedEnergy
import all PParabolic.Supersolutions.LocalEnergy.Weak.CanonicalSource
import PParabolic.Equation.Weak.AveragedResidual.ForwardResidual
import all PParabolic.Regularity.LocalEnergy.Weak.CanonicalRepresentativeIdentification
import PParabolic.Regularity.Continuity.ParabolicSobolevAllDimensions
import all PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.InteriorCutoffs

/-! Essential lower representatives, structural weak box comparison, and the behavior under
constant shifts and reflection in `def:superparabolic`. -/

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
open Coefficient.Internal (locallyBoundedValues)
open Wiener.LocalEnergy.Weak (canonical_discrepancy_cutoff canonical_discrepancy_bottom_gap
  ae_nonpos_of_time_distribution_bottom_zero_ae)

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
    (k M : ℝ) (hM : 0 < M) (η : Space n × ℝ → ℝ) (hη : ContDiff ℝ 1 η)
    (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ spaceTimeCylinder D a d)
    (hη01 : ∀ z, 0 ≤ η z ∧ η z ≤ 1) :
    let V := fun y => cappedPositivePart M (k - w y)
    let H := fun y => if k - M < w y ∧ w y < k then -G y else 0
    Integrable (fun y => cappedPositiveEnergy M (k - w y) * testTimeDerivative η y)
      (cylinderMeasure D a b) ∧
    -(∫ y, cappedPositiveEnergy M (k - w y) * testTimeDerivative η y ∂cylinderMeasure D a b) +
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
  let V (y : Space n × ℝ) := cappedPositivePart M (k - w y)
  let H (y : Space n × ℝ) := if k - M < w y ∧ w y < k then -G y else 0
  let g (y : Space n × ℝ) := η y • H y + V y • testSpatialGradient η y
  let W (j : ℕ) := averagedValue (s j) a b w
  let Vj (j : ℕ) (y : Space n × ℝ) := cappedPositivePart M (k - W j y)
  let Hj (j : ℕ) (y : Space n × ℝ) := if k - M < W j y ∧ W j y < k then
    -averagedGradient (s j) a b G y else 0
  let gj (j : ℕ) (y : Space n × ℝ) := η y • Hj j y + Vj j y • testSpatialGradient η y
  let F₀ (i : Fin n) := sourceTimeExtension a b (fun y => F y i)
  let Fj (j : ℕ) (i : Fin n) (y : Space n × ℝ) :=
    movingTimeAverage (s j) (fun t => F₀ i (y.1,t)) y.2
  obtain ⟨hgm, hgjm, hgt⟩ :=
    HasEnergyOn.Internal.capped_test_gradient_tendsto (hE := hw) hD hDb k M hM η hη hcη hs hst
  obtain ⟨hti, hEi, htt⟩ :=
    capped_difference_time_limit hDb hab hw k M hM.le η hη hcη hsηb s hs hst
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
  have hcap := HasEnergyOn.Internal.capped_lower (h := havg) hD hDb k M hM
  have hbV : ∀ y, ‖Vj j y‖ ≤ M := by
    intro y
    exact (Real.norm_of_nonneg (le_min hM.le (le_max_right _ _))).trans_le (min_le_left _ _)
  have hid (r : ℝ) : |deriv (id : ℝ → ℝ) r| ≤ 1 := by simp
  have hfE := nonlinearTest_memLp hD hDb hcap M (Eventually.of_forall hbV)
    η hη hcη hsηj id contDiff_id hid
  have hfG := nonlinearTest_spatialDistribution hD hDb hcap M (Eventually.of_forall hbV)
    η hη hcη hsηj id contDiff_id hid
  let f := nonlinearValue η id (Vj j)
  have hf0 (y : Space n × ℝ) : 0 ≤ f y :=
    mul_nonneg (hη01 y).1 (le_min hM.le (le_max_right _ _))
  have hf1 (y : Space n × ℝ) : ‖f y‖ ≤ M := by
    rw [Real.norm_of_nonneg (hf0 y)]
    exact (mul_le_of_le_one_left (le_min hM.le (le_max_right _ _)) (hη01 y).2).trans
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
    hfE.1.aestronglyMeasurable M hf1 hf0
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
    (hu : _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A (spaceTimeCylinder D a b) u Gu)
    (hv : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a b) v Gv)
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
    have hus : 0 ≤ ∫ z in spaceTimeCylinder V α β, weakIntegrand A u Gu φ z := by
      simpa only [Pi.zero_apply, zero_mul, integral_zero] using huV.2 φ hφ
    have hvs : (∫ z in spaceTimeCylinder V α β, weakIntegrand A v Gv φ z) = 0 := by
      simpa only [Pi.zero_apply, zero_mul, integral_zero] using hvV.2 φ
    rw [hμ, ← integral_congr_ae (Eventually.of_forall (fun z => show
      weakIntegrand A v Gv φ z - weakIntegrand A u Gu φ z =
      (u z - v z) * testTimeDerivative φ.val z + inner ℝ (F z) (testSpatialGradient φ.val z) by
        dsimp only [weakIntegrand, F]
        rw [inner_sub_left]
        ring)), integral_sub (hvV.1.integrableTests φ) (huV.1.integrableTests φ), hvs, zero_sub]
    exact neg_nonpos.mpr hus
  obtain ⟨hJi, hineq⟩ := capped_difference_distribution hV (hcV.isBounded.subset subset_closure)
    hαβ hcβ hw hF hres (-δ) 1 zero_lt_one η (hη.of_le (by simp)) hcη hsV hη01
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
/-- The locally bounded weak box comparison of `def:superparabolic` for the
same structural field, with the full essential lower envelope on the boundary. -/
theorem structuralWeakBoxComparison (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (U : Set (Space n × ℝ))
    (hU : IsOpen U) (u : (Space n × ℝ) → ℝ) (hb : locallyBoundedValues U u)
    (hu : Coefficient.IsWeakSupersolution p A U u) (lo hi : Space n) (b c : ℝ)
    (hlo : ∀ i, lo i < hi i) (hbc : b < c) (hQ : closure (comparisonBox lo hi b c) ⊆ U)
    (v : (Space n × ℝ) → ℝ) (hv : Coefficient.IsParabolic p A (comparisonBox lo hi b c) v)
    (hcont : ContinuousOn v (closure (comparisonBox lo hi b c)))
    (hbd : ∀ z ∈ comparisonBoundary lo hi b c, ∀ hz : z ∈ U,
      (v z : EReal) ≤ essLiminf U u ⟨z,hz⟩) :
    ∀ᵐ z ∂volume.restrict (comparisonBox lo hi b c), v z ≤ u z := by
  let D := spatialBox lo hi
  let Q := spaceTimeCylinder D b c
  let C := closure D ×ˢ Icc b c
  let μ := cylinderMeasure D b c
  have hD : IsOpen D := Equation.Internal.Comparison.spatialBox_isOpen lo hi
  have hcD : IsCompact (closure D) := Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi
  have hDb := hcD.isBounded.subset subset_closure
  have hCeq : closure (comparisonBox lo hi b c) = C :=
    Equation.Internal.Comparison.comparisonBox_closure lo hi hbc
  have hCU : C ⊆ U := hCeq ▸ hQ
  have hQC : Q ⊆ C := fun _ hz => ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
  have hQU := hQC.trans hCU
  have hQCopen : IsOpen Q := hD.prod isOpen_Ioo
  have hμ : μ = volume.restrict Q := Measure.prod_restrict D (Ioo b c)
  have hμU : μ ≤ volume.restrict U := hμ.symm ▸ Measure.restrict_mono hQU le_rfl
  let w := Function.extend (Subtype.val : U → Space n × ℝ) (essLiminf U u) (fun _ => 0)
  have hw (z : U) : w z.val = essLiminf U u z :=
    Subtype.val_injective.extend_apply _ _ z
  have hwC : LowerSemicontinuousOn w C :=
    (lowerSemicontinuous_restrict_iff.mp
      (show LowerSemicontinuous (fun z : U => w z.val) by
        rw [funext hw]
        exact full_lowerSemicontinuous U u)).mono hCU
  have hAE : ∀ᵐ y ∂μ, w y ≤ (u y : EReal) := by
    have hmem : ∀ᵐ y ∂μ, y ∈ Q := hμ.symm ▸ ae_restrict_mem hQCopen.measurableSet
    filter_upwards [ae_mono hμU (full_le_ae U u), hmem] with y hy hyQ
    rw [hw ⟨y, hQU hyQ⟩]
    exact hy (hQU hyQ)
  have hvC : ContinuousOn v C := hCeq ▸ hcont
  have hbdC : ∀ y ∈ (closure D ×ˢ {b}) ∪ (frontier D ×ˢ Icc b c), (v y : EReal) ≤ w y := by
    intro y hy
    have hyC : y ∈ C := by
      rcases hy with hy | hy
      · have ht : y.2 = b := hy.2
        exact ⟨hy.1, ht.symm ▸ left_mem_Icc.mpr hbc.le⟩
      · exact ⟨frontier_subset_closure hy.1, hy.2⟩
    rw [hw ⟨y, hCU hyC⟩]
    exact hbd y hy (hCU hyC)
  obtain ⟨Gu, hu⟩ := hu
  obtain ⟨Gv, hv⟩ := hv.2
  have huQ := hu.restrict hQCopen hQU
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b c)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ :=
    inferInstanceAs (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b c))))
  have huI : Integrable u μ :=
    (hu.1.rawEnergy.2.2 D hD hcD b c hbc hCU).value_memLp.integrable p.q_one_lt.le
  have hvI : Integrable v μ := by
    rw [hμ]
    exact (hvC.integrableOn_compact (hcD.prod isCompact_Icc)).mono_set hQC
  have horder (δ : ℝ) (hδ : 0 < δ) : ∀ᵐ y ∂μ, v y ≤ u y + δ := by
    obtain ⟨χ, hχ, hcχ, hsχ, hχ01, hχone⟩ :=
      canonical_discrepancy_cutoff D hD hDb b c v w hvC hwC hbdC δ hδ
    obtain ⟨s, hbs, _, hbottom⟩ :=
      canonical_discrepancy_bottom_gap D hD hDb b c hbc v w hvC hwC hbdC δ hδ
    have hmem : ∀ᵐ y ∂μ, y ∈ Q := hμ.symm ▸ ae_restrict_mem hQCopen.measurableSet
    have hone : ∀ᵐ y ∂μ, δ < v y - u y → χ =ᶠ[𝓝 y.1] (fun _ => 1) := by
      filter_upwards [hAE, hmem] with y hy hyQ hlt
      apply hχone y (hQC hyQ)
      exact ((EReal.coe_le_coe_iff.mpr hlt.le).trans_eq (EReal.coe_sub (v y) (u y))).trans
        (EReal.sub_le_sub le_rfl hy)
    let f (z : Space n × ℝ) := χ z.1 * cappedPositiveEnergy 1 (v z - u z - δ)
    let E (t : ℝ) := ∫ x, f (x,t) ∂volume.restrict D
    have hEi : Integrable (fun z => cappedPositiveEnergy 1 (v z - u z - δ)) μ := by
      convert integrable_cappedPositiveEnergy_of_integrable (huI.sub hvI) (-δ) 1 zero_le_one using 1
      funext z
      congr 1
      change v z - u z - δ = -δ - (u z - v z)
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
      filter_upwards [ht, ae_restrict_mem hD.measurableSet] with x hx hxD
      have hh := (EReal.sub_le_sub (y := (v (x,t) : EReal)) le_rfl hx).trans_lt
        (hbottom (x,t) ⟨subset_closure hxD, htI.1.le, hts.le⟩)
      rw [← EReal.coe_sub, EReal.coe_lt_coe_iff] at hh
      change f (x,t) = 0
      rw [show f (x,t) = χ x * cappedPositiveEnergy 1 (v (x,t) - u (x,t) - δ) from rfl,
        cappedPositiveEnergy_eq_zero_of_nonpos zero_le_one (sub_nonpos.mpr hh.le), mul_zero]
    have hdis (ρ : ℝ → ℝ) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hcρ : HasCompactSupport ρ)
        (hsρ : tsupport ρ ⊆ Ioo b c) (hρ01 : ∀ t, 0 ≤ ρ t ∧ ρ t ≤ 1) :
        -(∫ t in Ioo b c, E t * deriv ρ t) ≤ 0 := by
      obtain ⟨hri, hr⟩ := comparison_time_distribution p (ν := ν) (Λ := Λ) A
        hD hbc huQ hv δ χ hχ hcχ hsχ hχ01 hone ρ hρ hcρ hsρ hρ01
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
    filter_upwards [hzero, hone] with y hy hyχ
    by_contra! h
    have hpos : 0 < v y - u y - δ := by linarith only [h]
    have hχy : χ y.1 = 1 := (hyχ (by linarith only [h])).self_of_nhds
    dsimp only [f] at hy
    rw [hχy, one_mul] at hy
    exact (Supersolutions.Internal.Comparison.cappedPositiveEnergy_pos zero_lt_one hpos).ne' hy
  let δ (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hδ (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  change ∀ᵐ y ∂volume.restrict Q, v y ≤ u y
  rw [← hμ]
  filter_upwards [ae_all_iff.mpr (fun j => horder (δ j) (hδ j))] with y hy
  have huδ : Tendsto (fun j => u y + δ j) atTop (𝓝 (u y)) := by
    simpa only [add_zero] using tendsto_const_nhds.add ht
  exact ge_of_tendsto huδ (Eventually.of_forall hy)


/-! ## Lower truncation estimates for the representative theorems -/

open scoped ContDiff NNReal Convolution
open FunctionSpaces
open FunctionSpaces.Internal.LocalEnergy.Spatial
open Regularity.Internal.LocalEnergy.Degenerate
open Regularity.LocalEnergy.Degenerate (measureToPointCylinder)
open Equation.Internal.LocalEnergy.Degenerate (symmetricParabolicBox symmetricParabolicBox_eventually_subset
  symmetricParabolicBox_eq_ball_preimage parabolicHomeomorph ae_parabolic_lebesgue_point)

/-- Lower deficit at a fixed level in the proof of the representative theorems. -/
private def deficit_local (k : ℝ) (u : Space n × ℝ → ℝ) (z : Space n × ℝ) : ℝ := max (k - u z) 0

/-- Gradient of the lower deficit at a fixed level. -/
private def deficitGradient_local (k : ℝ) (u : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n) (z : Space n × ℝ) : HilbertVec n :=
  if u z < k then -G z else 0

/-- Structural Young absorption for the cutoff error (`lem:persistence`). -/
private theorem exists_structural_cutoff_young_constant (p : Exponent) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (F G d : HilbertVec n) (u η : ℝ),
      0 ≤ η → ‖F‖ ≤ Λ * ‖G‖ ^ (p.val - 1) →
      |(p.val * η ^ (p.val - 1) * u) * inner ℝ F d| ≤
        (ν / 2) * (η ^ p.val * ‖G‖ ^ p.val) + C * (|u| ^ p.val * ‖d‖ ^ p.val) := by
  let q := p.dual
  have hq : q.conjugate = p.val := (Real.HolderConjugate.conjExponent p.one_lt).symm.conjugate_eq.symm
  have hexp : (p.val - 1) * q.val = p.val :=
    (Real.HolderConjugate.conjExponent p.one_lt).sub_one_mul_conj
  obtain ⟨C, hC, hY⟩ := Existence.Internal.exists_scaled_young_constant q (p.val * Λ / ν)
    (div_nonneg (mul_nonneg p.pos.le hΛ.le) hν.le)
  refine ⟨ν * C, mul_nonneg hν.le hC, ?_⟩
  intro n F G d u η hη hF
  have h := hY (|u| * ‖d‖) ((η * ‖G‖) ^ (p.val - 1))
    (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (Real.rpow_nonneg (mul_nonneg hη (norm_nonneg _)) _)
  rw [hq, ← Real.rpow_mul (mul_nonneg hη (norm_nonneg _)), hexp,
    Real.mul_rpow hη (norm_nonneg _), Real.mul_rpow hη (norm_nonneg _),
    Real.mul_rpow (abs_nonneg _) (norm_nonneg _)] at h
  have hcomp := mul_le_mul_of_nonneg_left h hν.le
  have hi := (abs_real_inner_le_norm F d).trans (mul_le_mul_of_nonneg_right hF (norm_nonneg d))
  calc
    _ = (p.val * η ^ (p.val - 1) * |u|) * |inner ℝ F d| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos p.pos, abs_of_nonneg (Real.rpow_nonneg hη _)]
    _ ≤ (p.val * η ^ (p.val - 1) * |u|) * ((Λ * ‖G‖ ^ (p.val - 1)) * ‖d‖) :=
      mul_le_mul_of_nonneg_left hi (mul_nonneg (mul_nonneg p.pos.le (Real.rpow_nonneg hη _)) (abs_nonneg _))
    _ = ν * (|u| * ‖d‖ * (p.val * Λ / ν) * (η ^ (p.val - 1) * ‖G‖ ^ (p.val - 1))) := by
      field_simp
    _ ≤ _ := hcomp.trans_eq (by ring)

/-- Weighted slice moment (`lem:persistence`). -/
private def weightedSliceMoment_local {n : ℕ} (p : Exponent) (D : Set (Space n)) (η : Space n → ℝ)
    (u : Space n × ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in D, ‖u (x,t)‖ₑ ^ (2 : ℝ) * ‖η x‖ₑ ^ p.val

/-- Weighted gradient moment (`lem:persistence`). -/
private def weightedGradientMoment_local {n : ℕ} (p : Exponent) (D : Set (Space n)) (s c : ℝ)
    (η : Space n → ℝ) (G : Space n × ℝ → HilbertVec n) : ℝ≥0∞ :=
  ∫⁻ z in spaceTimeCylinder D s c, ‖η z.1‖ₑ ^ p.val * ‖G z‖ₑ ^ p.val

/-- Cutoff error (`lem:persistence`). -/
private def cutoffError_local {n : ℕ} (p : Exponent) (D : Set (Space n)) (s c : ℝ)
    (η : {η : Space n → ℝ // ContDiff ℝ ∞ η}) (u : Space n × ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ z in spaceTimeCylinder D s c, ‖u z‖ₑ ^ p.val * ‖smoothSpatialGradient η.val z.1‖ₑ ^ p.val

/-- Real cutoff powers in the energy and Sobolev tests of `lem:persistence`. -/
private theorem cutoff_rpow {η : Space n → ℝ} {a : ℝ} (ha : 1 ≤ a)
    (hη : ContDiff ℝ ∞ η) (hcη : HasCompactSupport η) :
    ContDiff ℝ 1 (fun x => η x ^ a) ∧ HasCompactSupport (fun x => η x ^ a) ∧
    tsupport (fun x => η x ^ a) ⊆ tsupport η ∧
    ∀ x, smoothSpatialGradient (fun x => η x ^ a) x =
      (a * η x ^ (a - 1)) • smoothSpatialGradient η x := by
  have hc : ContDiff ℝ 1 (fun x => η x ^ a) :=
    (Real.contDiff_rpow_const_of_le (n := 1) (by simpa using ha)).comp (hη.of_le (by simp))
  have hs : tsupport (fun x => η x ^ a) ⊆ tsupport η := by
    refine closure_minimal ?_ (isClosed_tsupport η)
    intro x hx
    by_contra h
    exact (Function.mem_support.mp hx) (by rw [image_eq_zero_of_notMem_tsupport h,
      Real.zero_rpow (by linarith : a ≠ 0)])
  refine ⟨hc, HasCompactSupport.of_support_subset_isCompact hcη.isCompact
    ((subset_tsupport _).trans hs), hs, fun x => ?_⟩
  have hd := ((hη.differentiable (by simp) x).hasFDerivAt.rpow_const (p := a) (Or.inr ha)).fderiv
  apply PiLp.ext
  intro i
  simp only [smoothSpatialGradient, hd, PiLp.smul_apply, HilbertVec.ofVec, PiLp.toLp_apply,
    smul_apply]

open Equation.Internal.LocalEnergy.Weak (cappedEnergyTimeWindow
  cappedEnergyTimeWindow_admissible cappedEnergyTimeWindow_contDiff) in
/-- The scalar distribution inequality in `eq:weak-harnack` gives the
energy comparison at every pair from one full-measure set of times. -/
private theorem exists_energy_endpoints_of_distribution {a c : ℝ} (hac : a < c)
    {E F : ℝ → ℝ} (hE : IntegrableOn E (Ioo a c)) (hF : IntegrableOn F (Ioo a c))
    (hweak : ∀ {θ : ℝ → ℝ}, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a c →
      (∀ r, 0 ≤ θ r ∧ θ r ≤ 1) → (∫ r in Ioo a c, F r * θ r) ≤ ∫ r in Ioo a c, E r * deriv θ r) :
    ∃ good : Set ℝ, (∀ᵐ r ∂volume.restrict (Ioo a c), r ∈ good) ∧
      ∀ s t, s ∈ good → t ∈ good → a < s → s < t → t < c →
        E t + (∫ r in Ioo s t, F r) ≤ E s := by
  let P := fun t => ∫ r in a..t, F r
  let W := fun t => E t + P t
  let Z := (Ioo a c).indicator W
  have hFi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hac.le).mpr hF
  have hPc : ContinuousOn P (Icc a c) := by
    simpa only [uIcc_of_le hac.le] using intervalIntegral.continuousOn_primitive_interval' hFi left_mem_uIcc
  have hPi : IntegrableOn P (Ioo a c) := hPc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hWi : IntegrableOn W (Ioo a c) := hE.add hPi
  have hZi : Integrable Z volume := (integrable_indicator_iff measurableSet_Ioo).mpr hWi
  have hgood := Regularity.Internal.LocalEnergy.Degenerate.ae_one_sided_averaged_norm_traces Z
    hZi.locallyIntegrable
  refine ⟨{r | _}, ae_restrict_of_ae hgood, ?_⟩
  intro s t hs ht has hst htc
  have hR : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ v in Ioo 0 h, ENNReal.ofReal |W (s+v)-W s|) (𝓝[>] 0) (𝓝 0) := by
    apply hs.1.congr'
    filter_upwards [(eventually_lt_nhds (sub_pos.mpr (hst.trans htc))).filter_mono nhdsWithin_le_nhds] with h hh
    congr 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 h) measurableSet_Ioo] with v hv
    have hsv : s + v ∈ Ioo a c := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    rw [show Z (s+v) = W (s+v) from indicator_of_mem hsv _,
      show Z s = W s from indicator_of_mem (show s ∈ Ioo a c from ⟨has, hst.trans htc⟩) _, Real.enorm_eq_ofReal_abs]
  have hL : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ v in Ioo 0 h, ENNReal.ofReal |W (t-v)-W t|) (𝓝[>] 0) (𝓝 0) := by
    apply ht.2.congr'
    filter_upwards [(eventually_lt_nhds (sub_pos.mpr (has.trans hst))).filter_mono nhdsWithin_le_nhds] with h hh
    congr 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 h) measurableSet_Ioo] with v hv
    have htv : t - v ∈ Ioo a c := ⟨by linarith [hv.2], by linarith [hv.1]⟩
    rw [show Z (t-v) = W (t-v) from indicator_of_mem htv _,
      show Z t = W t from indicator_of_mem (show t ∈ Ioo a c from ⟨has.trans hst, htc⟩) _, Real.enorm_eq_ofReal_abs]
  have hST : Ioo s t ⊆ Ioo a c := Ioo_subset_Ioo has.le htc.le
  have hmono := Regularity.Internal.LocalEnergy.Degenerate.endpoint_comparison_of_interior_windows
    (E := 0) hst W (hWi.mono_set hST) hR hL ?_
  · have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le has.le).mpr
        (hF.mono_set (Ioo_subset_Ioo_right (hst.trans htc).le)))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le).mpr (hF.mono_set hST))
    have hP : P s + (∫ r in Ioo s t, F r) = P t := by
      change (∫ r in a..s, F r) + (∫ r in Ioo s t, F r) = ∫ r in a..t, F r
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hst.le]
      exact hadd
    dsimp only [W] at hmono
    linarith only [hmono, hP]
  · intro ε hε hfit
    let θ := cappedEnergyTimeWindow s (t-2*ε) ε
    have hθ : ContDiff ℝ ∞ θ := cappedEnergyTimeWindow_contDiff _ _ _
    obtain ⟨_, hcθ, hsθ, hθb⟩ := cappedEnergyTimeWindow_admissible hε
      (show s+ε ≤ t-2*ε by linarith) (show t-2*ε+ε < t by linarith)
    have h := hweak hθ hcθ (hsθ.trans hST) hθb
    have hp := Regularity.Internal.LocalEnergy.Power.integral_primitive_mul_deriv
      hac hF hθ (hsθ.trans hST)
    have hdθ : MemLp (deriv θ) ⊤ (volume.restrict (Ioo a c)) :=
      (hθ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hcθ.deriv
    have heq : (∫ r in Ioo a c, W r * deriv θ r) =
        (∫ r in Ioo a c, E r * deriv θ r) + (∫ r in Ioo a c, P r * deriv θ r) := by
      simp only [W, add_mul]
      exact integral_add (hE.mul_of_top_left hdθ) (hPi.mul_of_top_left hdθ)
    rw [add_zero, Regularity.Internal.LocalEnergy.Degenerate.integral_time_derivative_localization
      W θ hsθ (hsθ.trans hST), heq, hp]
    linarith only [h]

/-- The locally bounded deficit has the energy of the lower cap with the same gradient. -/
private theorem deficit_has_energy {p : Exponent} {D : Set (Space n)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D) {a c k M : ℝ}
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hE : HasEnergyOn p D a c u G)
    (hfloor : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D a c), k - M ≤ u z)
    (hM : 0 ≤ M) : HasEnergyOn p D a c (deficit_local k u) (deficitGradient_local k u G) := by
  rw [← show cylinderMeasure D a c = volume.restrict (spaceTimeCylinder D a c)
    from Measure.prod_restrict _ _] at hfloor
  apply HasEnergyOn.Internal.congr_ae (HasEnergyOn.Internal.capped_lower hE hD hb k (M+1) (by linarith))
  · filter_upwards [hfloor] with z hz
    exact min_eq_right (max_le (by linarith) (by linarith))
  · filter_upwards [hfloor] with z hz
    simp only [deficitGradient_local, and_iff_right (show k - (M+1) < u z by linarith)]

/-- The capped test gives the quadratic endpoint estimate for the actual lower deficit. -/
private theorem exists_good_deficit_square_energy {p : Exponent}
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c : ℝ} (hac : a < c) {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {ν Λ : ℝ} {A : StructureOperator n} [hA : IsPStructure p ν Λ A]
    (hu : _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A (spaceTimeCylinder D a c) u G)
    (hE : HasEnergyOn p D a c u G)
    {k M : ℝ} (hfloor : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D a c), k - M ≤ u z)
    (hM : 0 ≤ M) (q : Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ D) (hq01 : ∀ x, 0 ≤ q x ∧ q x ≤ 1) :
    let w := deficit_local k u
    let H := deficitGradient_local k u G
    ∃ good : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo a c), t ∈ good) ∧
      ∀ s t, s ∈ good → t ∈ good → a < s → s < t → t < c →
      MemLp (fun x => w (x,s)) 2 (volume.restrict D) ∧
      MemLp (fun x => w (x,t)) 2 (volume.restrict D) ∧
      (∫ x in D, (1/2 : ℝ) * q x * (w (x,t))^2) +
        (∫ z, inner ℝ (A z (H z)) (q z.1 • H z + w z • smoothSpatialGradient q z.1)
          ∂cylinderMeasure D s t) ≤
      ∫ x in D, (1/2 : ℝ) * q x * (w (x,s))^2 := by
  intro w H
  let μx := spatialMeasure D
  let μt := volume.restrict (Ioo a c)
  let μ := cylinderMeasure D a c
  have hμ : μ = volume.restrict (spaceTimeCylinder D a c) := Measure.prod_restrict _ _
  have hμvol : μ ≤ volume := hμ.symm ▸ Measure.restrict_le_self
  let E := fun z : Space n × ℝ => (1/2 : ℝ) * q z.1 * (w z)^2
  let F := fun z : Space n × ℝ =>
    inner ℝ (A z (H z)) (q z.1 • H z + w z • smoothSpatialGradient q z.1)
  let E₁ := fun t => ∫ x, E (x,t) ∂μx
  let F₁ := fun t => ∫ x, F (x,t) ∂μx
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (μx.prod μt))
  have hwE : HasEnergyOn p D a c w H := deficit_has_energy ho hb hE hfloor hM
  have hfloor' : ∀ᵐ z ∂μ, k - M ≤ u z := hμ.symm ▸ hfloor
  have hw2 : MemLp w 2 μ := by
    apply MemLp.of_bound hwE.value_memLp.aestronglyMeasurable M
    filter_upwards [hfloor'] with z hz
    rw [show w z = max (k-u z) 0 from rfl, Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith only [hz]) hM
  have hqtop : MemLp (fun z : Space n × ℝ => q z.1) ⊤ μ :=
    (hq.continuous.memLp_of_hasCompactSupport hcq : MemLp q ⊤ μx).comp_fst μt
  have hEi : Integrable E μ := by
    have hs : Integrable (fun z => w z * w z) μ := hw2.integrable_mul hw2
    exact ((hs.mul_of_top_left hqtop).const_mul (1/2)).congr
      (Eventually.of_forall fun z => by simp only [E, Pi.mul_apply]; ring)
  have hdqtop : MemLp (fun z : Space n × ℝ => smoothSpatialGradient q z.1) ⊤ μ :=
    ((continuous_spatialGradient hq).memLp_of_hasCompactSupport (hasCompactSupport_spatialGradient hcq)
      : MemLp (smoothSpatialGradient q) ⊤ μx).comp_fst μt
  have hFi : Integrable F μ := Analysis.Internal.integrable_dual_inner p
    (memLp_flux p (ν := ν) (Λ := Λ) A hμvol hwE.gradient_memLp)
    ((hqtop.smul hwE.gradient_memLp).add (hwE.value_memLp.smul hdqtop))
  have hres (φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D a c))
      (hφ0 : ∀ z, 0 ≤ φ.val z) :
      (∫ z, u z * testTimeDerivative φ.val z + inner ℝ (-A z (G z)) (testSpatialGradient φ.val z)
        ∂μ) ≤ 0 := by
    have h := hu.2 φ hφ0
    simp only [Pi.zero_apply, zero_mul, integral_zero] at h
    rw [hμ]
    have hn := neg_nonpos.mpr h
    rw [← integral_neg] at hn
    refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans_le hn
    simp only [weakIntegrand, inner_neg_left, neg_add_rev, neg_mul, neg_neg, add_comm]
  have hw {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hcθ : HasCompactSupport θ)
      (hsθ : tsupport θ ⊆ Ioo a c) (hθ01 : ∀ r, 0 ≤ θ r ∧ θ r ≤ 1) :
      (∫ r in Ioo a c, F₁ r * θ r) ≤ ∫ r in Ioo a c, E₁ r * deriv θ r := by
    have hθe : ∃ e ∈ Ioo a c, tsupport θ ⊆ Ioo a e := by
      by_cases h : (tsupport θ).Nonempty
      · obtain ⟨b, hb', hbmax⟩ := hcθ.isCompact.exists_isGreatest h
        have hbc := hsθ hb'
        refine ⟨(b+c)/2, ⟨by linarith [hbc.1, hbc.2], by linarith [hbc.2]⟩, ?_⟩
        intro r hr
        exact ⟨(hsθ hr).1, by linarith [hbmax hr, hbc.2]⟩
      · exact ⟨(a+c)/2, ⟨by linarith, by linarith⟩, by rw [Set.not_nonempty_iff_eq_empty.mp h]; exact empty_subset _⟩
    obtain ⟨e, he, hsθe⟩ := hθe
    let φ := Trace.productTest q θ
    have hθ₁ : ContDiff ℝ 1 θ := hθ.of_le (by simp)
    have hφ : ContDiff ℝ 1 φ := (hq.comp contDiff_fst).mul (hθ₁.comp contDiff_snd)
    have hcφ : HasCompactSupport φ := Trace.hasCompactSupport_productTest hcq hcθ
    have hsφ : tsupport φ ⊆ spaceTimeCylinder D a e :=
      Trace.tsupport_productTest.trans (Set.prod_mono hsq hsθe)
    have hφ01 (z : Space n × ℝ) : 0 ≤ φ z ∧ φ z ≤ 1 :=
      ⟨mul_nonneg (hq01 z.1).1 (hθ01 z.2).1, mul_le_one₀ (hq01 z.1).2 (hθ01 z.2).1 (hθ01 z.2).2⟩
    have hcM : 0 < M+1 := by linarith
    obtain ⟨_, hsign⟩ := capped_difference_distribution ho hb hac he.2 hE
      ((memLp_flux p (ν := ν) (Λ := Λ) A hμvol hE.gradient_memLp).neg) hres k (M+1) hcM
      φ hφ hcφ hsφ hφ01
    have htd (z : Space n × ℝ) : testTimeDerivative φ z = q z.1 * deriv θ z.2 := by
      have h := (hφ.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.2
        ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
      change HasDerivAt (fun t => q z.1 * θ t) _ _ at h
      exact h.unique (((hθ₁.differentiable (by simp) z.2).hasDerivAt).const_mul _)
    have hsd (z : Space n × ℝ) : testSpatialGradient φ z =
        θ z.2 • smoothSpatialGradient q z.1 := by
      apply PiLp.ext
      intro i
      rw [PiLp.smul_apply, smul_eq_mul]
      change fderiv ℝ φ z (FunctionSpaces.Internal.basisVec i, 0) =
        θ z.2 * fderiv ℝ q z.1 (FunctionSpaces.Internal.basisVec i)
      rw [← fderiv_spatial_section (hφ.differentiable (by simp)) z.1 z.2]
      rw [show (fun x => φ (x,z.2)) = fun x => θ z.2 * q x from
        funext fun x => mul_comm (q x) (θ z.2)]
      rw [((hq.differentiable (by simp) z.1).hasFDerivAt.const_mul _).fderiv]
      rfl
    have hTeq : (fun z => cappedPositiveEnergy (M+1) (k-u z) * testTimeDerivative φ z) =ᵐ[μ]
        fun z => E z * deriv θ z.2 := by
      filter_upwards [hfloor'] with z hz
      rw [cappedPositiveEnergy_eq_quadratic hcM.le (by linarith only [hz]), htd]
      change (w z)^2 / 2 * (q z.1 * deriv θ z.2) = E z * deriv θ z.2
      dsimp only [E]
      ring
    have hFeq : (fun z => inner ℝ (-A z (G z))
        (φ z • (if k-(M+1) < u z ∧ u z < k then -G z else 0) +
          cappedPositivePart (M+1) (k-u z) • testSpatialGradient φ z)) =ᵐ[μ]
        fun z => F z * θ z.2 := by
      filter_upwards [hfloor', ae_mono hμvol hA.odd] with z hz hodd
      have hcap : cappedPositivePart (M+1) (k-u z) = w z :=
        min_eq_right (max_le (by linarith only [hz]) hcM.le)
      have hH : (if k-(M+1) < u z ∧ u z < k then -G z else 0) = H z := by
        simp only [H, deficitGradient_local, and_iff_right (show k-(M+1) < u z by linarith only [hz])]
      rw [hcap, hH, hsd]
      have heq : φ z • H z + w z • (θ z.2 • smoothSpatialGradient q z.1) =
          θ z.2 • (q z.1 • H z + w z • smoothSpatialGradient q z.1) := by
        dsimp only [φ, Trace.productTest]
        simp only [smul_add, smul_smul, mul_comm]
      rw [heq, real_inner_smul_right, mul_comm]
      dsimp only [F]
      by_cases h : u z < k
      · rw [show H z = -G z from if_pos h, hodd]
      · have hz' : w z = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_gt h))
        simp only [show H z = 0 from if_neg h, hz', smul_zero, zero_smul, add_zero,
          inner_zero_right, zero_mul]
    change -(∫ z, _ ∂μ) + (∫ z, _ ∂μ) ≤ 0 at hsign
    dsimp only [Pi.neg_apply] at hsign
    rw [integral_congr_ae hTeq, integral_congr_ae hFeq] at hsign
    have hθm : MemLp (fun z : Space n × ℝ => θ z.2) ⊤ μ :=
      (hθ.continuous.memLp_of_hasCompactSupport hcθ : MemLp θ ⊤ μt).comp_snd μx
    have hdθm : MemLp (fun z : Space n × ℝ => deriv θ z.2) ⊤ μ :=
      ((hθ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hcθ.deriv : MemLp (deriv θ) ⊤ μt).comp_snd μx
    have hθi : Integrable (fun z => F z * θ z.2) (μx.prod μt) := hFi.mul_of_top_left hθm
    have hdθi : Integrable (fun z => E z * deriv θ z.2) (μx.prod μt) := hEi.mul_of_top_left hdθm
    change -(∫ z, E z * deriv θ z.2 ∂μx.prod μt) +
      (∫ z, F z * θ z.2 ∂μx.prod μt) ≤ 0 at hsign
    rw [integral_prod_symm _ hdθi, integral_prod_symm _ hθi] at hsign
    simp_rw [integral_mul_const] at hsign
    exact le_of_sub_nonpos (by simpa only [sub_eq_add_neg, add_comm] using hsign)
  obtain ⟨good, hgood, hbound⟩ := exists_energy_endpoints_of_distribution hac
    hEi.integral_prod_right hFi.integral_prod_right hw
  refine ⟨{t | t ∈ good ∧ MemLp (fun x => w (x,t)) 2 μx}, ?_, ?_⟩
  · let two : Exponent := ⟨2, by norm_num⟩
    have htwo : two.q = 2 := by norm_num [two, Exponent.q]
    have hsub : MemLp w two.q (μx.prod μt) := htwo ▸ hw2
    simpa only [mem_ofPred_eq, htwo] using hgood.and (Analysis.Internal.ae_memLp_sections two hsub)
  · intro s t hs ht has hst htc
    refine ⟨hs.2, ht.2, ?_⟩
    have hsub : cylinderMeasure D s t ≤ μ :=
      Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo has.le htc.le) le_rfl)
    change E₁ t + (∫ z, F z ∂μx.prod (volume.restrict (Ioo s t))) ≤ E₁ s
    rw [integral_prod_symm _ (hFi.mono_measure hsub)]
    exact hbound s t hs.1 ht.1 has hst htc

/-- Young absorption in the interior square estimate of `lem:persistence`,
with the coercivity and growth constants fixed before the coefficient field. -/
private theorem exists_bounded_weighted_energy_absorption (p : Exponent) {ν Λ : ℝ}
    (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (A : StructureOperator n) [IsPStructure p ν Λ A]
      {D : Set (Space n)} {a t : ℝ} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
      {η : Space n → ℝ}, (hη : ContDiff ℝ ∞ η) → HasCompactSupport η →
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) → MemLp u p.q (cylinderMeasure D a t) →
      MemLp G p.q (cylinderMeasure D a t) →
      ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y →
      X/2 + (∫ z, inner ℝ (A z (G z)) (η z.1 ^ p.val • G z +
        u z • ((p.val * η z.1 ^ (p.val - 1)) • smoothSpatialGradient η z.1))
        ∂cylinderMeasure D a t) ≤ Y/2 →
      ENNReal.ofReal X + weightedGradientMoment_local p D a t η G ≤
        ENNReal.ofReal C * (ENNReal.ofReal Y + cutoffError_local p D a t ⟨η, hη⟩ u) := by
  obtain ⟨C₀, hC₀, hYoung⟩ := exists_structural_cutoff_young_constant p hν hΛ
  let L := max 1 ν⁻¹
  let C := L * max 1 (2 * C₀)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hC : 0 < C := mul_pos hL (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨C, hC, ?_⟩
  intro n A _ D a t u G η hη hcη hη01 hu hG X Y hX hY henergy
  let μ := cylinderMeasure D a t
  let q := fun x => η x ^ p.val
  let F := fun z => A z (G z)
  let dη := smoothSpatialGradient η
  let g := fun z : Space n × ℝ => q z.1 * ‖G z‖ ^ p.val
  let e := fun z : Space n × ℝ => ‖u z‖ ^ p.val * ‖dη z.1‖ ^ p.val
  let B := fun z : Space n × ℝ => q z.1 • G z + u z • smoothSpatialGradient q z.1
  obtain ⟨hq, hcq, _, hdq⟩ := cutoff_rpow p.one_lt.le hη hcη
  let : IsFiniteMeasure (volume.restrict (Ioo a t)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hqtop : MemLp (fun z : Space n × ℝ => q z.1) ⊤ μ :=
    (hq.continuous.memLp_of_hasCompactSupport hcq : MemLp q ⊤ (volume.restrict D)).comp_fst _
  have htop : MemLp (fun z : Space n × ℝ => smoothSpatialGradient q z.1) ⊤ μ :=
    ((continuous_spatialGradient hq).memLp_of_hasCompactSupport (hasCompactSupport_spatialGradient hcq)
      : MemLp (smoothSpatialGradient q) ⊤ (volume.restrict D)).comp_fst _
  have hF : MemLp F p.dual.q μ := memLp_flux p (ν := ν) (Λ := Λ) A
    (by rw [show μ = volume.restrict (spaceTimeCylinder D a t)
      from Measure.prod_restrict D (Ioo a t)]; exact Measure.restrict_le_self) hG
  have hBi : MemLp B p.q μ :=
    (hqtop.smul hG).add (hu.smul htop)
  have hpair := Analysis.Internal.integrable_dual_inner p hF hBi
  have hg0 : ∀ z, 0 ≤ g z := fun z => mul_nonneg (Real.rpow_nonneg (hη01 z.1).1 _) (by positivity)
  have he0 : ∀ z, 0 ≤ e z := fun _ => by dsimp [e]; positivity
  have hiG : Integrable (fun z => ‖G z‖ ^ p.val) μ := by
    simpa [p.q_toReal, ENNReal.div_self p.q_ne_zero ENNReal.ofReal_ne_top,
      memLp_one_iff_integrable] using hG.norm_rpow p.q_ne_zero ENNReal.ofReal_ne_top
  have hiU : Integrable (fun z => ‖u z‖ ^ p.val) μ := by
    simpa [p.q_toReal, ENNReal.div_self p.q_ne_zero ENNReal.ofReal_ne_top,
      memLp_one_iff_integrable] using hu.norm_rpow p.q_ne_zero ENNReal.ofReal_ne_top
  have hgi : Integrable g μ := hiG.mul_of_top_right hqtop
  have hdηc := continuous_spatialGradient (hη.of_le (by simp))
  have hdηk := hasCompactSupport_spatialGradient hcη
  have hdηtop : MemLp (fun z : Space n × ℝ => ‖dη z.1‖ ^ p.val) ⊤ μ := by
    have hc : Continuous (fun x => ‖dη x‖ ^ p.val) :=
      (Real.continuous_rpow_const p.pos.le).comp hdηc.norm
    have hk : HasCompactSupport (fun x => ‖dη x‖ ^ p.val) := by
      apply hdηk.mono
      intro x hx
      by_contra h
      exact (Function.mem_support.mp hx) (by rw [show dη x = 0 from Function.notMem_support.mp h, norm_zero,
        Real.zero_rpow p.pos.ne'])
    exact (hc.memLp_of_hasCompactSupport hk : MemLp _ ⊤ (volume.restrict D)).comp_fst _
  have hei : Integrable e μ := hiU.mul_of_top_left hdηtop
  have hstruct : ∀ᵐ z ∂μ, ∀ ξ : HilbertVec n,
      ν * ‖ξ‖ ^ p.val ≤ inner ℝ (A z ξ) ξ ∧ ‖A z ξ‖ ≤ Λ * ‖ξ‖ ^ (p.val - 1) := by
    have hμ : μ ≤ volume := by
      rw [show μ = volume.restrict (spaceTimeCylinder D a t)
        from Measure.prod_restrict D (Ioo a t)]
      exact Measure.restrict_le_self
    filter_upwards [ae_mono hμ (IsPStructure.coercive (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)),
      ae_mono hμ (IsPStructure.growth (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))] with z hz hz' ξ
    exact ⟨hz ξ, hz' ξ⟩
  have hpoint : ∀ᵐ z ∂μ, (ν / 2) * g z - C₀ * e z ≤ inner ℝ (F z) (B z) := by
    filter_upwards [hstruct] with z hz
    have hmain := mul_le_mul_of_nonneg_left (hz (G z)).1
      (Real.rpow_nonneg (hη01 z.1).1 p.val)
    have herror := hYoung (F z) (G z) (dη z.1) (u z) (η z.1) (hη01 z.1).1 (hz (G z)).2
    have habs := (neg_abs_le ((p.val * η z.1 ^ (p.val - 1) * u z) * inner ℝ (F z) (dη z.1)))
    dsimp only [B, g, e, q, dη]
    rw [inner_add_right, inner_smul_right, hdq, smul_smul, inner_smul_right]
    simp only [Real.norm_eq_abs] at herror ⊢
    rw [mul_comm (u z) (p.val * η z.1 ^ (p.val - 1))]
    nlinarith only [hmain, herror, habs]
  have hpairLower := integral_mono_ae ((hgi.const_mul (ν / 2)).sub (hei.const_mul C₀))
    hpair hpoint
  have hsplit := integral_sub (hgi.const_mul (ν / 2)) (hei.const_mul C₀)
  change (∫ z, (ν / 2) * g z - C₀ * e z ∂μ) ≤ _ at hpairLower
  rw [hsplit, integral_const_mul, integral_const_mul] at hpairLower
  simp_rw [← hdq] at henergy
  have henergy' : X + ν * (∫ z, g z ∂μ) ≤ Y + 2 * C₀ * (∫ z, e z ∂μ) := by
    linarith only [henergy, hpairLower]
  have hG0 := integral_nonneg (f := g) hg0 (μ := μ)
  have hE0 := integral_nonneg (f := e) he0 (μ := μ)
  have hνL : 1 ≤ L * ν := by
    calc
      1 = ν⁻¹ * ν := (inv_mul_cancel₀ hν.ne').symm
      _ ≤ L * ν := mul_le_mul_of_nonneg_right (le_max_right _ _) hν.le
  have hscaled : X + (∫ z, g z ∂μ) ≤ C * (Y + (∫ z, e z ∂μ)) := by
    calc
      _ ≤ L * (X + ν * (∫ z, g z ∂μ)) := by
        rw [mul_add, ← mul_assoc]
        exact add_le_add (le_mul_of_one_le_left hX (le_max_left _ _))
          (le_mul_of_one_le_left hG0 hνL)
      _ ≤ L * (Y + 2 * C₀ * (∫ z, e z ∂μ)) := mul_le_mul_of_nonneg_left henergy' hL.le
      _ ≤ L * (max 1 (2 * C₀) * Y + max 1 (2 * C₀) * (∫ z, e z ∂μ)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (le_mul_of_one_le_left hY (le_max_left _ _))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hE0)) hL.le
      _ = _ := by dsimp only [C]; ring
  have hμ : μ = volume.restrict (spaceTimeCylinder D a t) := Measure.prod_restrict D (Ioo a t)
  have hgm : weightedGradientMoment_local p D a t η G = ENNReal.ofReal (∫ z, g z ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hg0)]
    unfold weightedGradientMoment_local
    rw [← hμ]
    apply lintegral_congr
    intro z
    change _ = ENNReal.ofReal (η z.1 ^ p.val * ‖G z‖ ^ p.val)
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hη01 z.1).1 _),
      ← ENNReal.ofReal_rpow_of_nonneg (hη01 z.1).1 p.pos.le, Real.enorm_eq_ofReal (hη01 z.1).1,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le, ofReal_norm]
  have hem : cutoffError_local p D a t ⟨η, hη⟩ u = ENNReal.ofReal (∫ z, e z ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hei (Eventually.of_forall he0)]
    unfold cutoffError_local
    rw [← hμ]
    apply lintegral_congr
    intro z
    change ‖u z‖ₑ ^ p.val * ‖dη z.1‖ₑ ^ p.val =
      ENNReal.ofReal (‖u z‖ ^ p.val * ‖dη z.1‖ ^ p.val)
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le, ofReal_norm, ofReal_norm]
  rw [hgm, hem, ← ENNReal.ofReal_add hX hG0, ← ENNReal.ofReal_add hY hE0,
    ← ENNReal.ofReal_mul hC.le]
  exact ENNReal.ofReal_le_ofReal hscaled

/-- Structural energy on one common set of admissible slices for the
lower deficit in `eq:weak-harnack`. The two terms use the actual cutoff
and the same masked gradient as the weak sign. -/
private theorem exists_deficit_energy (n : ℕ) (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (D : Set (Space n)) (s t k M : ℝ) (u : Space n × ℝ → ℝ)
      (G : Space n × ℝ → HilbertVec n) (η : Space n → ℝ),
      IsOpen D → Bornology.IsBounded D → s < t →
      _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A (spaceTimeCylinder D s t) u G →
      HasEnergyOn p D s t u G →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s t), k - M ≤ u z) →
      (hη : ContDiff ℝ ∞ η) → HasCompactSupport η → tsupport η ⊆ D →
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) → 0 ≤ M →
      ∃ good : Set ℝ, (∀ᵐ t' ∂volume.restrict (Ioo s t), t' ∈ good) ∧
        ∀ a' t', a' ∈ good → t' ∈ good → s < a' → a' < t' → t' < t →
          weightedSliceMoment_local p D η (deficit_local k u) t' +
            weightedGradientMoment_local p D a' t' η (deficitGradient_local k u G) ≤
          ENNReal.ofReal C * (weightedSliceMoment_local p D η (deficit_local k u) a' +
            cutoffError_local p D a' t' ⟨η, hη⟩ (deficit_local k u)) := by
  obtain ⟨C, hC, hAbsorb⟩ := exists_bounded_weighted_energy_absorption p hν hΛ
  refine ⟨C, hC, ?_⟩
  intro A _ D a c k M u G η ho hb hac hu hE hfloor hη hcη hsη hη01 hM
  let q := fun x => η x ^ p.val
  obtain ⟨hq, hcq, hqs, hdq⟩ := cutoff_rpow p.one_lt.le hη hcη
  have hq01 (x : Space n) : 0 ≤ q x ∧ q x ≤ 1 :=
    ⟨Real.rpow_nonneg (hη01 x).1 _, Real.rpow_le_one (hη01 x).1 (hη01 x).2 p.pos.le⟩
  let w := deficit_local k u
  let H := deficitGradient_local k u G
  have hwE : HasEnergyOn p D a c w H := deficit_has_energy ho hb hE hfloor hM
  obtain ⟨good, hgood, hest⟩ := exists_good_deficit_square_energy ho hb hac (ν := ν) (Λ := Λ)
    hu hE hfloor hM q hq hcq (hqs.trans hsη) hq01
  refine ⟨good, hgood, ?_⟩
  intro a' t ha' ht' ha hat ht
  obtain ⟨ha2, ht2, hab⟩ := hest a' t ha' ht' ha hat ht
  let X (t : ℝ) := ∫ x in D, q x * (w (x,t))^2
  have hX0 (t : ℝ) : 0 ≤ X t := integral_nonneg fun x => mul_nonneg (hq01 x).1 (sq_nonneg _)
  have heq (b : ℝ) (hb : MemLp (fun x => w (x,b)) 2 (volume.restrict D)) :
      weightedSliceMoment_local p D η w b = ENNReal.ofReal (X b) := by
    have hi : Integrable (fun x => q x * (w (x,b))^2) (volume.restrict D) := by
      have hi := FunctionSpaces.Internal.LocalEnergy.integrable_weighted_square q hq.continuous.measurable
        (fun x => (hq01 x).1) (fun x => (hq01 x).2) (hb.toLp _)
      apply hi.congr
      filter_upwards [hb.coeFn_toLp] with x hx
      rw [hx]
    dsimp only [X]
    rw [ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun x => mul_nonneg (hq01 x).1 (sq_nonneg _))]
    apply lintegral_congr
    intro x
    have hsquare : ‖w (x,b)‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((w (x,b))^2) := by
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
        Real.rpow_two, sq_abs]
    rw [hsquare, ENNReal.ofReal_mul (hq01 x).1, Real.enorm_eq_ofReal (hη01 x).1,
      ← ENNReal.ofReal_rpow_of_nonneg (hη01 x).1 p.pos.le, mul_comm]
  change weightedSliceMoment_local p D η w t + weightedGradientMoment_local p D a' t η H ≤
    ENNReal.ofReal C * (weightedSliceMoment_local p D η w a' + cutoffError_local p D a' t ⟨η, hη⟩ w)
  rw [heq a' ha2, heq t ht2]
  have hμ : cylinderMeasure D a' t ≤ cylinderMeasure D a c :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo ha.le ht.le) le_rfl)
  apply hAbsorb A hη hcη hη01 (hwE.value_memLp.mono_measure hμ)
    (hwE.gradient_memLp.mono_measure hμ) (X t) (X a') (hX0 _) (hX0 _)
  have hHalf (b : ℝ) : (∫ x in D, (1/2 : ℝ) * q x * (w (x,b))^2) = X b / 2 := by
    simp_rw [mul_assoc]
    rw [integral_const_mul]
    change (1/2 : ℝ) * X b = X b / 2
    ring
  rw [hHalf, hHalf] at hab
  dsimp only [q] at hab
  simp_rw [hdq] at hab
  exact hab


/-- Past time collar for the structural lower-truncation estimate of
`eq:weak-harnack`. Averaging over the admissible bottom times allows the
same spatial cutoff to be used on the entire later open window. -/
private theorem exists_deficit_energy_after_local (n : ℕ) (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (D : Set (Space n)) (s c t k M : ℝ) (u : Space n × ℝ → ℝ)
      (G : Space n × ℝ → HilbertVec n) (η : Space n → ℝ),
      IsOpen D → Bornology.IsBounded D → s < c → c < t →
      _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A (spaceTimeCylinder D s t) u G →
      HasEnergyOn p D s t u G →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s t), k - M ≤ u z) →
      (hη : ContDiff ℝ ∞ η) → HasCompactSupport η → tsupport η ⊆ D →
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) → 0 ≤ M →
      essSup (weightedSliceMoment_local p D η (deficit_local k u)) (volume.restrict (Ioo c t)) +
        weightedGradientMoment_local p D c t η (deficitGradient_local k u G) ≤
        ENNReal.ofReal C *
          ((ENNReal.ofReal (c-s))⁻¹ *
            (∫⁻ a in Ioo s c, weightedSliceMoment_local p D η (deficit_local k u) a) +
            cutoffError_local p D s t ⟨η, hη⟩ (deficit_local k u)) := by
  obtain ⟨C, hC, hEnergy⟩ := exists_deficit_energy n p hν hΛ
  refine ⟨2*C, mul_pos (by norm_num) hC, ?_⟩
  intro A _ D s c t k M u G η hD hb hsc hct hu hE hfloor hη hcη hsη hη01 hM
  obtain ⟨good, hg, hineq⟩ := hEnergy A D s t k M u G η hD hb
    (hsc.trans hct) hu hE hfloor hη hcη hsη hη01 hM
  let m := weightedSliceMoment_local p D η (deficit_local k u)
  let W := cutoffError_local p D s t ⟨η, hη⟩ (deficit_local k u)
  let H := ENNReal.ofReal (c-s)
  let b := H⁻¹ * (∫⁻ a in Ioo s c, m a) + W
  let L := ENNReal.ofReal C * b
  let g := fun z : Space n × ℝ => ‖η z.1‖ₑ ^ p.val * ‖deficitGradient_local k u G z‖ₑ ^ p.val
  let μx := spatialMeasure D
  let μa := volume.restrict (Ioo s c)
  have hH₁ : H ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hsc)).ne'
  have hH₂ : H ≠ ⊤ := ENNReal.ofReal_ne_top
  have hμa : μa univ = H := by simp only [μa, Measure.restrict_apply_univ, Real.volume_Ioo, H]
  have hm : AEMeasurable m μa := by
    have huM := hE.value_memLp.aestronglyMeasurable.mono_measure
      (show μx.prod μa ≤ cylinderMeasure D s t from
        Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_right hct.le) le_rfl))
    have hw : AEStronglyMeasurable (deficit_local k u) (μx.prod μa) :=
      ((continuous_const.sub continuous_id).max continuous_const :
        Continuous (fun x : ℝ => max (k-x) 0)).comp_aestronglyMeasurable huM
    have hm' : AEMeasurable
        (fun z : Space n × ℝ => ‖deficit_local k u z‖ₑ ^ (2 : ℝ) * ‖η z.1‖ₑ ^ p.val)
        (μx.prod μa) := (hw.enorm.pow_const _).mul
          ((hη.continuous.comp continuous_fst).aestronglyMeasurable.enorm.pow_const _)
    exact hm'.lintegral_prod_left'
  have hg₁ := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hct.le) hg
  have hg₂ := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hsc.le) hg
  have hlocal (τ : ℝ) (hτ : τ ∈ Ioo c t) (hτg : τ ∈ good) :
      m τ + (∫⁻ z in spaceTimeCylinder D c τ, g z) ≤ L := by
    let x := m τ + ∫⁻ z in spaceTimeCylinder D c τ, g z
    have hright : ∀ᵐ a ∂μa, x ≤ ENNReal.ofReal C * (m a + W) := by
      filter_upwards [hg₁, ae_restrict_mem (μ := volume) (s := Ioo s c) measurableSet_Ioo]
        with a ha ha'
      have h := hineq a τ ha hτg ha'.1 (ha'.2.trans hτ.1) hτ.2
      have h₁ : weightedGradientMoment_local p D c τ η (deficitGradient_local k u G) ≤
          weightedGradientMoment_local p D a τ η (deficitGradient_local k u G) :=
        lintegral_mono_set (Set.prod_mono subset_rfl (Ioo_subset_Ioo_left ha'.2.le))
      have h₂ : cutoffError_local p D a τ ⟨η, hη⟩ (deficit_local k u) ≤ W :=
        lintegral_mono_set (Set.prod_mono subset_rfl (Ioo_subset_Ioo ha'.1.le hτ.2.le))
      exact (add_le_add_right h₁ _).trans (h.trans (mul_le_mul' le_rfl (add_le_add_right h₂ _)))
    have hh := lintegral_mono_ae hright
    have hm' : AEMeasurable (fun a => m a + W) μa := hm.add aemeasurable_const
    rw [lintegral_const, hμa, lintegral_const_mul'' _ hm',
      lintegral_add_left' hm, lintegral_const, hμa] at hh
    calc
      x = H⁻¹ * (x * H) := by rw [mul_comm x H, ← mul_assoc, ENNReal.inv_mul_cancel hH₁ hH₂, one_mul]
      _ ≤ H⁻¹ * (ENNReal.ofReal C * ((∫⁻ a in Ioo s c, m a) + W * H)) :=
        mul_le_mul' le_rfl hh
      _ = L := by
        dsimp only [L, b, μa] at *
        rw [mul_left_comm, mul_add, mul_comm W H, ← mul_assoc,
          ENNReal.inv_mul_cancel hH₁ hH₂, one_mul]
  have hs : essSup m (volume.restrict (Ioo c t)) ≤ L := by
    apply essSup_le_of_ae_le L
    filter_upwards [hg₂, ae_restrict_mem (μ := volume) (s := Ioo c t) measurableSet_Ioo]
      with τ hτg hτ
    exact le_self_add.trans (hlocal τ hτ hτg)
  have hprefix (d : ℝ) (hd : d < t) : (∫⁻ z in spaceTimeCylinder D c d, g z) ≤ L := by
    have hpos : volume (Ioo (max c d) t) ≠ 0 := by
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (max_lt hct hd))).ne'
    have hgood := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left (le_max_left c d)) hg₂
    let : NeBot (ae (volume.restrict (Ioo (max c d) t))) :=
      ae_neBot.2 (by simpa [Measure.restrict_eq_zero] using hpos)
    obtain ⟨τ, hτg, hτ⟩ :=
      (hgood.and (ae_restrict_mem (μ := volume) (s := Ioo (max c d) t) measurableSet_Ioo)).exists
    exact (lintegral_mono_set (Set.prod_mono subset_rfl
      (Ioo_subset_Ioo_right ((le_max_right c d).trans hτ.1.le)))).trans
        (le_add_self.trans (hlocal τ ⟨(le_max_left c d).trans_lt hτ.1, hτ.2⟩ hτg))
  have hgrad : (∫⁻ z in spaceTimeCylinder D c t, g z) ≤ L := by
    let q (j : ℕ) := t - 1 / ((j : ℝ) + 1)
    have hq : Tendsto q atTop (𝓝 t) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hq' (j : ℕ) : q j < t := sub_lt_self _ (by positivity)
    have hmon : Monotone q := fun i j hij =>
      sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)) _
    have he : (⋃ j, spaceTimeCylinder D c (q j)) = spaceTimeCylinder D c t := by
      ext z
      constructor
      · intro hz
        obtain ⟨j, hj⟩ := mem_iUnion.mp hz
        exact ⟨hj.1, hj.2.1, hj.2.2.trans (hq' j)⟩
      · intro hz
        obtain ⟨j, hj⟩ := (hq.eventually (lt_mem_nhds hz.2.2)).exists
        exact mem_iUnion.mpr ⟨j, hz.1, hz.2.1, hj⟩
    have hdir : Directed (· ⊆ ·) (fun j => spaceTimeCylinder D c (q j)) :=
      fun i j => ⟨max i j,
        Set.prod_mono subset_rfl (Ioo_subset_Ioo_right (hmon (le_max_left i j))),
        Set.prod_mono subset_rfl (Ioo_subset_Ioo_right (hmon (le_max_right i j)))⟩
    rw [← he, setLIntegral_iUnion_of_directed g hdir]
    exact iSup_le (fun j => hprefix _ (hq' j))
  change essSup m (volume.restrict (Ioo c t)) + (∫⁻ z in spaceTimeCylinder D c t, g z) ≤
    ENNReal.ofReal (2*C) * b
  calc
    _ ≤ L + L := add_le_add hs hgrad
    _ = _ := by
      dsimp only [L]
      rw [← add_mul, ← ENNReal.ofReal_add hC.le hC.le, two_mul]

/-- The cutoff localization used with the structural energy of
`eq:weak-harnack` has the same value and gradient on each good slice. -/
private theorem ae_cutoff_deficit_zero_trace {n : ℕ} {p : Exponent}
    {D : Set (Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {c t : ℝ} {w : Space n × ℝ → ℝ} {H : Space n × ℝ → HilbertVec n}
    (hE : HasEnergyOn p D c t w H)
    {q : Space n → ℝ} (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ D) :
    ∀ᵐ τ ∂volume.restrict (Ioo c t), ∃ f : W10pFunction D p.q,
      (fun x => q x * w (x,τ)) =ᵐ[spatialMeasure D] f.toFun ∧
      (fun x => q x • H (x,τ) + w (x,τ) • smoothSpatialGradient q x)
        =ᵐ[spatialMeasure D] fun x => HilbertVec.ofVec (f.grad x) := by
  obtain ⟨z, _, hzs⟩ := HasEnergyOn.Internal.exists_profile (h := hE) hD hb
  filter_upwards [hzs] with τ hτ
  obtain ⟨f, hf, hfg⟩ := cutoffPair_mem_zeroTrace (z τ) q hq hcq hsq
  refine ⟨f, ?_, ?_⟩
  · apply EventuallyEq.trans _ hf
    filter_upwards [hτ.1, cutoffPair_value_ae (z τ) q hq hcq] with x hx hx'
    rw [hx', hx]
  · filter_upwards [hτ.1, hτ.2, cutoffPair_gradient_ae (z τ) q hq hcq, hfg] with x hx hxg hgrad hwx
    rw [← hx, ← hxg, ← hgrad]
    exact hwx

/-- The spatially localized deficit keeps the square weight and has
controlled product gradient in the Sobolev gain of `eq:weak-harnack`. -/
private theorem deficit_cutoff_gradient_bound (p : Exponent) {α : ℝ} (hα : 1 ≤ α)
    {n : ℕ} {e w : ℝ} (he : 0 ≤ e) (he₁ : e ≤ 1) (G Dη : HilbertVec n) :
    ‖e ^ (α) • G + (w * (α * e ^ (α - 1))) • Dη‖ₑ ^ p.val ≤
      ((2 : ℝ≥0∞) ^ (p.val - 1) * (1 + ENNReal.ofReal ((α) ^ p.val))) *
        (‖e‖ₑ ^ p.val * ‖G‖ₑ ^ p.val + ‖w‖ₑ ^ p.val * ‖Dη‖ₑ ^ p.val) := by
  let P := (2 : ℝ≥0∞) ^ (p.val - 1)
  let C := ENNReal.ofReal ((α) ^ p.val)
  have e₁ : ‖e‖ₑ ≤ 1 := by
    rw [Real.enorm_eq_ofReal he]
    simpa using ENNReal.ofReal_le_ofReal he₁
  have pow_eq (a : ℝ) (ha : 0 ≤ a) : ‖e ^ a‖ₑ = ‖e‖ₑ ^ a := by
    rw [Real.enorm_eq_ofReal (Real.rpow_nonneg he _), Real.enorm_eq_ofReal he,
      ENNReal.ofReal_rpow_of_nonneg he ha]
  have hmain : ‖e ^ (α) • G‖ₑ ^ p.val ≤ ‖e‖ₑ ^ p.val * ‖G‖ₑ ^ p.val := by
    rw [enorm_smul, pow_eq _ (by positivity), ENNReal.mul_rpow_of_nonneg _ _ p.pos.le,
      ← ENNReal.rpow_mul]
    exact mul_le_mul' (ENNReal.rpow_le_rpow_of_exponent_ge e₁
      (le_mul_of_one_le_left p.pos.le (by linarith))) le_rfl
  have herr : ‖(w * (α * e ^ (α - 1))) • Dη‖ₑ ^ p.val ≤
      C * (‖w‖ₑ ^ p.val * ‖Dη‖ₑ ^ p.val) := by
    have hcoeff : ‖α‖ₑ ^ p.val = C := by
      rw [Real.enorm_eq_ofReal (by positivity : 0 ≤ α)]
      exact ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ α) p.pos.le
    rw [enorm_smul, enorm_mul, enorm_mul, pow_eq _ (by linarith),
      ENNReal.mul_rpow_of_nonneg _ _ p.pos.le, ENNReal.mul_rpow_of_nonneg _ _ p.pos.le,
      ENNReal.mul_rpow_of_nonneg _ _ p.pos.le, hcoeff, ← ENNReal.rpow_mul]
    have hpow : ‖e‖ₑ ^ ((α - 1) * p.val) ≤ 1 := by
      rw [← ENNReal.one_rpow ((α - 1) * p.val)]
      exact ENNReal.rpow_le_rpow e₁ (mul_nonneg (by linarith) p.pos.le)
    calc
      _ ≤ ‖w‖ₑ ^ p.val * (C * 1) * ‖Dη‖ₑ ^ p.val :=
        mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' le_rfl hpow)) le_rfl
      _ = _ := by rw [mul_one]; ac_rfl
  calc
    _ ≤ (‖e ^ (α) • G‖ₑ + ‖(w * (α * e ^ (α - 1))) • Dη‖ₑ) ^ p.val :=
      ENNReal.rpow_le_rpow (enorm_add_le _ _) p.pos.le
    _ ≤ P * (‖e ^ (α) • G‖ₑ ^ p.val +
        ‖(w * (α * e ^ (α - 1))) • Dη‖ₑ ^ p.val) := by
      simpa only [P, mul_add] using ENNReal.rpow_add_le_mul_rpow_add_rpow
        ‖e ^ (α) • G‖ₑ ‖(w * (α * e ^ (α - 1))) • Dη‖ₑ p.one_lt.le
    _ ≤ P * (‖e‖ₑ ^ p.val * ‖G‖ₑ ^ p.val + C * (‖w‖ₑ ^ p.val * ‖Dη‖ₑ ^ p.val)) :=
      mul_le_mul' le_rfl (add_le_add hmain herr)
    _ ≤ _ := by
      change P * (_ + _) ≤ (P * (1 + C)) * (_ + _)
      rw [mul_assoc]
      apply mul_le_mul' le_rfl
      rw [mul_add]
      exact add_le_add (by exact le_mul_of_one_le_left' (le_self_add (a := 1)))
        (mul_le_mul' le_add_self le_rfl)

/-- One lower-iteration step of `eq:weak-harnack` with a quantified time
collar and cutoff gap. The next low set is estimated by a strictly
superlinear power of the preceding low-set measure. -/
private theorem exists_deficit_sublevel_step (n : ℕ) (hn : 1 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (x₀ : Space n) (R : ℝ) (D' : Set (Space n)) (s c t k M d B : ℝ) (u : Space n × ℝ → ℝ)
      (G : Space n × ℝ → HilbertVec n) (η : Space n → ℝ),
      let D := measureToPointBackwardCube x₀ R
      0 < R → MeasurableSet D' → D' ⊆ D →
      s < c → c < t → 0 < d → 0 ≤ M → 0 ≤ B →
      _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A (spaceTimeCylinder D s t) u G →
      HasEnergyOn p D s t u G →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D s t), k - M ≤ u z) →
      ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ D →
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) →
      (∀ x ∈ D', η x = 1) → (∀ x, ‖smoothSpatialGradient η x‖ ≤ B) →
      let q := p.val * (n+2)/(n:ℝ)
      let Y := volume {z ∈ spaceTimeCylinder D s t | u z < k}
      let Z := volume {z ∈ spaceTimeCylinder D' c t | u z < k-d}
      ENNReal.ofReal (d^q) * Z ≤ ENNReal.ofReal C *
        (ENNReal.ofReal (M^2/(c-s) + M^p.val*B^p.val)*Y)^(1+p.val/(n:ℝ)) := by
  obtain ⟨CE, hCE, hEnergy⟩ := exists_deficit_energy_after_local n p hν hΛ
  obtain ⟨CS, hCS, hSob⟩ := Regularity.Internal.Resolutivity.Regularity.exists_dr2_parabolic_sobolev n hn p
  let α := max (p.val/2) 1
  have hα : 1 ≤ α := le_max_right _ _
  have hαp : p.val/2 ≤ α := le_max_left _ _
  let K := (2 : ℝ)^(p.val-1)*(1 + (α)^p.val)
  let P := CE + K*(CE+1)
  have hK : 0 < K := by positivity
  have hP : 0 < P := by positivity
  have hp0 : 0 < p.val := p.pos
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine ⟨CS * P^(1+p.val/(n:ℝ)), by positivity, ?_⟩
  intro A _ x₀ R D' s c t k M d B u G η D hR hD' hDD hsc hct hd hM hB hu hE hfloor
    hη hcη hsη hη01 hone hgrad q Y Z
  obtain ⟨hD, hDc⟩ := measureToPointBackwardCube_open_compact x₀ hR
  have hb : Bornology.IsBounded D := hDc.isBounded.subset subset_closure
  let μx := spatialMeasure D
  let μt := volume.restrict (Ioo c t)
  let μ := cylinderMeasure D c t
  let μ₀ := cylinderMeasure D s t
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let w := deficit_local k u
  let H := deficitGradient_local k u G
  let X := ENNReal.ofReal (M^2/(c-s) + M^p.val*B^p.val)*Y
  let J := weightedGradientMoment_local p D c t η H
  let E := cutoffError_local p D s t ⟨η, hη⟩ w
  have hμ₀ : μ₀ = volume.restrict (spaceTimeCylinder D s t) := Measure.prod_restrict _ _
  have hμ : μ = volume.restrict (spaceTimeCylinder D c t) := Measure.prod_restrict _ _
  have hcut := hEnergy A D s c t k M u G η hD hb hsc hct hu hE hfloor hη hcη hsη hη01 hM
  have hwE : HasEnergyOn p D c t w H :=
    HasEnergyOn.Internal.restrict (deficit_has_energy hD hb hE hfloor hM)
      subset_rfl (Ioo_subset_Ioo_left hsc.le)
  have hw₀ : AEStronglyMeasurable w μ₀ :=
    ((continuous_const.sub continuous_id).max continuous_const :
      Continuous (fun x : ℝ => max (k-x) 0)).comp_aestronglyMeasurable hE.value_memLp.aestronglyMeasurable
  have hwB : ∀ᵐ z ∂μ₀, 0 ≤ w z ∧ w z ≤ M := by
    rw [← hμ₀] at hfloor
    filter_upwards [hfloor] with z hz
    exact ⟨le_max_right _ _, max_le (by linarith) hM⟩
  let low := {z | u z < k}
  have hmeas₀ : MeasurableSet (spaceTimeCylinder D s t) := hD.measurableSet.prod measurableSet_Ioo
  have hmeas : MeasurableSet (spaceTimeCylinder D c t) := hD.measurableSet.prod measurableSet_Ioo
  have hY : μ₀ low = Y := by rw [hμ₀, Measure.restrict_apply' hmeas₀, inter_comm]; rfl
  have hYf : Y ≠ ⊤ := by
    have hfin : volume (spaceTimeCylinder D s t) < ⊤ :=
      (hb.prod (Metric.isBounded_Ioo s t)).measure_lt_top
    exact ne_top_of_le_ne_top hfin.ne (measure_mono (fun _ hz => hz.1))
  have hlowm : NullMeasurableSet low μ₀ :=
    nullMeasurableSet_lt hE.value_memLp.aestronglyMeasurable.aemeasurable aemeasurable_const
  have hmoment (r : ℝ) (hr : 0 < r) :
      ∫⁻ z, ‖w z‖ₑ ^ r ∂μ₀ ≤ ENNReal.ofReal (M^r) * Y := by
    have hpoint : ∀ᵐ z ∂μ₀, ‖w z‖ₑ ^ r ≤ low.indicator (fun _ => ENNReal.ofReal (M^r)) z := by
      filter_upwards [hwB] with z hz
      by_cases h : z ∈ low
      · rw [indicator_of_mem h]
        calc
          ‖w z‖ₑ ^ r ≤ (ENNReal.ofReal M)^r := ENNReal.rpow_le_rpow
            ((Real.enorm_eq_ofReal hz.1).trans_le (ENNReal.ofReal_le_ofReal hz.2)) hr.le
          _ = ENNReal.ofReal (M^r) := ENNReal.ofReal_rpow_of_nonneg hM hr.le
      · have hz' : w z = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_gt h))
        rw [hz', enorm_zero, ENNReal.zero_rpow_of_pos hr, indicator_of_notMem h]
    exact (lintegral_mono_ae hpoint).trans_eq (by rw [lintegral_indicator_const₀ hlowm, hY])
  have hErr : E ≤ ENNReal.ofReal (M^p.val*B^p.val)*Y := by
    change (∫⁻ z in spaceTimeCylinder D s t, ‖w z‖ₑ ^ p.val *
      ‖smoothSpatialGradient η z.1‖ₑ ^ p.val) ≤ _
    rw [← hμ₀]
    calc
      _ ≤ ∫⁻ z, ENNReal.ofReal (B^p.val)*‖w z‖ₑ ^ p.val ∂μ₀ := by
        apply lintegral_mono
        intro z
        change ‖w z‖ₑ ^ p.val * ‖smoothSpatialGradient η z.1‖ₑ ^ p.val ≤
          ENNReal.ofReal (B^p.val) * ‖w z‖ₑ ^ p.val
        rw [mul_comm (ENNReal.ofReal (B^p.val)), ← ENNReal.ofReal_rpow_of_nonneg hB p.pos.le]
        exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow ((ofReal_norm _).symm.trans_le
          (ENNReal.ofReal_le_ofReal (hgrad z.1))) p.pos.le)
      _ ≤ _ := by
        rw [lintegral_const_mul'' _ (hw₀.enorm.pow_const _)]
        have h := mul_le_mul' (a := ENNReal.ofReal (B^p.val)) le_rfl (hmoment _ p.pos)
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hB _), mul_comm (B^p.val)] at h
        exact h
  have hA : (∫⁻ r in Ioo s c, weightedSliceMoment_local p D η w r) ≤ ENNReal.ofReal (M^2)*Y := by
    let μa := volume.restrict (Ioo s c)
    have hle : μx.prod μa ≤ μ₀ :=
      Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_right hct.le) le_rfl)
    calc
      _ ≤ ∫⁻ r, ∫⁻ x, ‖w (x,r)‖ₑ ^ (2 : ℝ) ∂μx ∂μa := by
        apply lintegral_mono
        intro r
        apply lintegral_mono
        intro x
        have hηx : ‖η x‖ₑ ≤ 1 := by
          rw [Real.enorm_eq_ofReal (hη01 x).1]
          exact ENNReal.ofReal_le_one.mpr (hη01 x).2
        exact mul_le_of_le_one_right' (ENNReal.rpow_le_one hηx p.pos.le)
      _ ≤ _ := by
        rw [← lintegral_prod_symm _ ((hw₀.mono_measure hle).enorm.pow_const _)]
        exact (lintegral_mono' hle le_rfl).trans (by simpa only [Real.rpow_two] using hmoment 2 (by norm_num))
  have hX : (ENNReal.ofReal (c-s))⁻¹ *
      (∫⁻ r in Ioo s c, weightedSliceMoment_local p D η w r) + E ≤ X := by
    refine (add_le_add (mul_le_mul' le_rfl hA) hErr).trans_eq ?_
    have heq : (c-s)⁻¹ * M^2 = M^2/(c-s) := by rw [div_eq_inv_mul]
    rw [← mul_assoc, ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hsc),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_nonneg.mpr hsc.le)), heq,
      ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hCe := hcut.trans (mul_le_mul' le_rfl hX)
  let U := ENNReal.ofReal P * X
  have hJ : J ≤ ENNReal.ofReal CE * X := le_add_self.trans hCe
  have hS : essSup (weightedSliceMoment_local p D η w) μt ≤ ENNReal.ofReal CE * X :=
    le_self_add.trans hCe
  have hEx : E ≤ X := hErr.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (le_add_of_nonneg_left (show 0 ≤ M^2/(c-s) by positivity))) le_rfl)
  let η₀ := fun x => η x^α
  obtain ⟨hη₀, hcη₀, hsη₀, hdη₀⟩ := cutoff_rpow hα hη hcη
  let V := fun z : Space n × ℝ => η₀ z.1 * w z
  let F := fun z : Space n × ℝ => η₀ z.1 • H z + w z • smoothSpatialGradient η₀ z.1
  have hVm : AEStronglyMeasurable V μ :=
    (hη₀.continuous.comp continuous_fst).aestronglyMeasurable.mul hwE.value_memLp.aestronglyMeasurable
  have hFm : AEStronglyMeasurable F μ :=
    ((hη₀.continuous.comp continuous_fst).aestronglyMeasurable.smul hwE.gradient_memLp.aestronglyMeasurable).add
      (hwE.value_memLp.aestronglyMeasurable.smul ((FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient
        hη₀).comp continuous_fst).aestronglyMeasurable)
  have hSm : (essSup (fun r => ∫⁻ x, ‖V (x,r)‖ₑ^(2 : ℝ) ∂μx) μt) ≤ U := by
    have he (r : ℝ) : (∫⁻ x, ‖V (x,r)‖ₑ^(2 : ℝ) ∂μx) ≤ weightedSliceMoment_local p D η w r := by
      apply lintegral_mono
      intro x
      dsimp only [V, η₀, weightedSliceMoment_local]
      rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
        Real.enorm_eq_ofReal (Real.rpow_nonneg (hη01 x).1 _),
        ← ENNReal.ofReal_rpow_of_nonneg (hη01 x).1 (by positivity), ← ENNReal.rpow_mul,
        Real.enorm_eq_ofReal (hη01 x).1, mul_comm]
      exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow_of_exponent_ge
        (ENNReal.ofReal_le_one.mpr (hη01 x).2) (by linarith))
    exact (essSup_mono_ae (Eventually.of_forall he)).trans (hS.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_right (show 0 ≤ K*(CE+1) by positivity))) le_rfl))
  have hGm : (∫⁻ z, ‖F z‖ₑ ^ p.val ∂μ) ≤ U := by
    let g := fun z : Space n × ℝ => ‖η z.1‖ₑ ^ p.val * ‖H z‖ₑ ^ p.val
    let e := fun z : Space n × ℝ => ‖w z‖ₑ ^ p.val * ‖smoothSpatialGradient η z.1‖ₑ ^ p.val
    have hg : AEMeasurable g μ := (((hη.continuous.comp continuous_fst).aestronglyMeasurable.enorm
      (μ := μ)).pow_const _).mul (hwE.gradient_memLp.aestronglyMeasurable.enorm.pow_const _)
    have he : AEMeasurable e μ := (hwE.value_memLp.aestronglyMeasurable.enorm.pow_const _).mul
      (((FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient
        (hη.of_le (by simp))).comp continuous_fst).aestronglyMeasurable.enorm.pow_const _)
    have hKeq : ENNReal.ofReal K =
      (2 : ℝ≥0∞) ^ (p.val - 1) * (1 + ENNReal.ofReal ((α) ^ p.val)) := by
      dsimp only [K]
      rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (by norm_num)
        (sub_nonneg.mpr p.one_lt.le), ENNReal.ofReal_ofNat, ENNReal.ofReal_add zero_le_one
        (by positivity), ENNReal.ofReal_one]
    have hpoint : ∀ z, ‖F z‖ₑ ^ p.val ≤ ENNReal.ofReal K * (g z + e z) := by
      intro z
      dsimp only [F, η₀, g, e]
      rw [hdη₀, smul_smul, hKeq]
      exact deficit_cutoff_gradient_bound p hα (hη01 z.1).1 (hη01 z.1).2 (H z) _
    have hi := lintegral_mono (μ := μ) hpoint
    have hm : AEMeasurable (fun z => g z + e z) μ := hg.add he
    rw [lintegral_const_mul'' _ hm, lintegral_add_left' hg] at hi
    have h₁ : (∫⁻ z, g z ∂μ) ≤ ENNReal.ofReal CE * X := hμ.symm ▸ hJ
    have h₂ : (∫⁻ z, e z ∂μ) ≤ X := by
      rw [hμ]
      exact (lintegral_mono_set (Set.prod_mono subset_rfl (Ioo_subset_Ioo_left hsc.le))).trans hEx
    apply hi.trans (mul_le_mul' le_rfl (add_le_add h₁ h₂)) |>.trans
    change ENNReal.ofReal K * (ENNReal.ofReal CE * X + X) ≤ ENNReal.ofReal P * X
    have heq : ENNReal.ofReal CE * X + X = ENNReal.ofReal (CE+1) * X := by
      rw [ENNReal.ofReal_add hCE.le zero_le_one, ENNReal.ofReal_one, add_mul, one_mul]
    rw [heq, ← mul_assoc, ← ENNReal.ofReal_mul hK.le]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hCE.le)) le_rfl
  have hUf : U ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hYf)
  have hFmem : MemLp F p.q μ := by
    apply (memLp_iff_eLpNorm_of_ne_zero p.q_ne_zero).2
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal p.q_ne_zero ENNReal.ofReal_ne_top hFm,
      p.q_toReal]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (hGm.trans_lt hUf.lt_top).ne
  have hSlices := ae_cutoff_deficit_zero_trace hD hb hwE hη₀ hcη₀ (hsη₀.trans hsη)
  have hSlice2 : ∀ᵐ r ∂μt, MemLp (fun x => V (x,r)) 2 μx := by
    have hV2 : MemLp V 2 μ := by
      let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (μx.prod μt))
      apply MemLp.of_bound hVm M
      have hwB' := ae_mono (Measure.prod_mono (μ := μx) le_rfl
        (Measure.restrict_mono (Ioo_subset_Ioo_left hsc.le) le_rfl)) hwB
      filter_upwards [hwB'] with z hz
      have hh : 0 ≤ η₀ z.1 := Real.rpow_nonneg (hη01 z.1).1 _
      rw [show V z = η₀ z.1 * w z from rfl, norm_mul, Real.norm_of_nonneg hh,
        Real.norm_of_nonneg hz.1]
      exact (mul_le_of_le_one_left hz.1 (Real.rpow_le_one (hη01 z.1).1 (hη01 z.1).2
        (by positivity))).trans hz.2
    let two : Exponent := ⟨2, by norm_num⟩
    have heq : two.q = 2 := by norm_num [two, Exponent.q]
    have hh : MemLp V two.q μ := heq ▸ hV2
    simpa only [heq] using Analysis.Internal.ae_memLp_sections two hh
  have hFin := hSob x₀ R hR c t hct V F hVm hFmem
    (hSlices.mp (hSlice2.mono fun _ hr ⟨v,hv,hg⟩ => ⟨v,hv,hg,hr⟩))
    (ne_top_of_le_ne_top hUf hSm)
  have hhigh : (∫⁻ z, ‖V z‖ₑ ^ q ∂μ) ≤ ENNReal.ofReal CS * U^(1+p.val/(n:ℝ)) := by
    apply hFin.trans
    have hexp : 0 ≤ p.val / (n : ℝ) := div_nonneg p.pos.le hnR.le
    rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hexp, ENNReal.rpow_one, mul_comm U, ← mul_assoc]
    exact mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hSm hexp)) hGm
  let I := {z ∈ spaceTimeCylinder D' c t | u z < k-d}
  have hZ : μ I = Z := by
    have hID : I ⊆ spaceTimeCylinder D c t := fun z hz => ⟨hDD hz.1.1, hz.1.2⟩
    rw [hμ, Measure.restrict_apply' hmeas, inter_eq_left.mpr hID]
  have hIm : NullMeasurableSet I μ := (hD'.prod measurableSet_Ioo).nullMeasurableSet.inter
    (nullMeasurableSet_lt (hE.value_memLp.aestronglyMeasurable.mono_measure
      (Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_left hsc.le) le_rfl))).aemeasurable
      aemeasurable_const)
  have hq₀ : 0 ≤ q := div_nonneg (mul_nonneg p.pos.le (by positivity)) hnR.le
  have hpoint : ∀ z, I.indicator (fun _ => ENNReal.ofReal (d^q)) z ≤ ‖V z‖ₑ ^ q := by
    intro z
    by_cases hz : z ∈ I
    · have hδ : d ≤ w z := le_trans (by linarith [hz.2]) (le_max_left _ _)
      have hV : V z = w z := by simp [V, η₀, hone z.1 hz.1.1]
      rw [indicator_of_mem hz, hV, ← ENNReal.ofReal_rpow_of_nonneg hd.le hq₀,
        Real.enorm_eq_ofReal (hd.le.trans hδ)]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hδ) hq₀
    · rw [indicator_of_notMem hz]
      exact bot_le
  have hlow : ENNReal.ofReal (d^q) * Z ≤ ∫⁻ z, ‖V z‖ₑ ^ q ∂μ := by
    have h := lintegral_mono (μ := μ) hpoint
    rw [lintegral_indicator_const₀ hIm, hZ] at h
    exact h
  refine hlow.trans (hhigh.trans_eq ?_)
  change ENNReal.ofReal CS * (ENNReal.ofReal P * X)^(1+p.val/(n:ℝ)) =
    ENNReal.ofReal (CS * P^(1+p.val/(n:ℝ))) * X^(1+p.val/(n:ℝ))
  have hq' : 0 ≤ 1+p.val/(n:ℝ) := by positivity
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq', ENNReal.ofReal_rpow_of_nonneg hP.le hq',
    ← mul_assoc, ← ENNReal.ofReal_mul hCS.le]

/-- A uniform structural threshold for nested lower sublevels in
`eq:weak-harnack`. Spatial gradients, time gaps and level gaps are controlled
geometrically. The threshold is chosen before the field and the weak state. -/
private theorem exists_deficit_sublevel_threshold (n : ℕ) (hn : 1 ≤ n) (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (M δ γ K : ℝ) (hM : 0 < M) (hδ : 0 < δ) (hγ : 0 < γ) (hK : 0 < K) :
    ∃ β : ℝ, 0 < β ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (x₀ : Space n) (ρ : ℕ → ℝ) (s k : ℕ → ℝ) (t R : ℝ)
      (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
      (η : ℕ → Space n → ℝ),
      let D (j : ℕ) := measureToPointBackwardCube x₀ (ρ j)
      0 < R →
      (∀ j, 0 < ρ j) →
      (∀ j, D (j+1) ⊆ D j) →
      (∀ j, s j < t) →
      (∀ j, γ * R^p.val / (2:ℝ)^j ≤ s (j+1) - s j) →
      (∀ j, δ / (2:ℝ)^j ≤ k j - k (j+1)) →
      (∀ j, _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A (spaceTimeCylinder (D j) (s j) t) u G) →
      (∀ j, HasEnergyOn p (D j) (s j) t u G) →
      (∀ j, ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (D j) (s j) t), k j - M ≤ u z) →
      (∀ j, ContDiff ℝ ∞ (η j) ∧ HasCompactSupport (η j) ∧ tsupport (η j) ⊆ D j ∧
        (∀ x, 0 ≤ η j x ∧ η j x ≤ 1) ∧ (∀ x ∈ D (j+1), η j x = 1) ∧
        (∀ x, ‖smoothSpatialGradient (η j) x‖ ≤ K * (2:ℝ)^j / R)) →
      (volume {z ∈ spaceTimeCylinder (D 0) (s 0) t | u z < k 0}).toReal / R^((n:ℝ)+p.val) ≤ β →
      ∀ (S : Set (Space n × ℝ)),
        (∀ j, S ⊆ {z ∈ spaceTimeCylinder (D j) (s j) t | u z < k j}) →
        volume S = 0 := by
  obtain ⟨C, hC, hstep⟩ := exists_deficit_sublevel_step n hn p hν hΛ
  let q := p.val*(n+2)/(n:ℝ)
  let b := 1+p.val/(n:ℝ)
  let N := (n:ℝ)/p.val
  let L := M^2/γ + M^p.val*K^p.val
  let C₀ := C*L^b/δ^q
  let B := (2:ℝ)^(p.val*b+q)
  have hp0 : 0 < p.val := p.pos
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hq : 0 < q := by positivity
  have hb : 0 < b := by positivity
  have hL : 0 < L := by positivity
  have hN : 0 < N := by positivity
  have hC₀ : 0 < C₀ := by positivity
  have hB : 1 < B := by
    simpa only [B, Real.one_rpow] using
      Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2)
        (show 0 < p.val*b+q by positivity)
  have hβ : 0 < C₀^(-N)*B^(-N^2) := by positivity
  refine ⟨_, hβ, ?_⟩
  intro A _ x₀ ρ s k t R u G η D hR hρ hDD hst htime hlevel hu hE hfloor hη hsmall S hS
  have hD (j : ℕ) : IsOpen (D j) ∧ Bornology.IsBounded (D j) := by
    obtain ⟨ho, hc⟩ := measureToPointBackwardCube_open_compact x₀ (hρ j)
    exact ⟨ho, hc.isBounded.subset subset_closure⟩
  let Q (j : ℕ) := spaceTimeCylinder (D j) (s j) t
  let Ys (j : ℕ) := {z ∈ Q j | u z < k j}
  let d := (n:ℝ)+p.val
  let V := R^d
  let Y (j : ℕ) := (volume (Ys j)).toReal / V
  have hRp : 0 < R^p.val := Real.rpow_pos_of_pos hR _
  have hV : 0 < V := Real.rpow_pos_of_pos hR _
  have hscl : (V / R^p.val)^b = V := by
    dsimp only [V]
    rw [← Real.rpow_sub hR, ← Real.rpow_mul hR.le]
    congr 1
    dsimp only [d, b]
    field_simp
    ring
  have hYf (j : ℕ) : volume (Ys j) ≠ ⊤ := by
    have hfin : volume (Q j) < ⊤ :=
      ((hD j).2.prod (Metric.isBounded_Ioo (s j) t)).measure_lt_top
    exact ne_top_of_le_ne_top hfin.ne (measure_mono (fun _ hz => hz.1))
  have hrecur (j : ℕ) : Y (j+1) ≤ C₀ * B^j * Y j^(1+1/N) := by
    let m := (2:ℝ)^j
    have hm : 0 < m := pow_pos (by norm_num) _
    have hm₁ : 1 ≤ m := one_le_pow₀ (by norm_num)
    have hgap : 0 < s (j+1) - s j := (div_pos (mul_pos hγ hRp) hm).trans_le (htime j)
    have hd : 0 < δ/m := div_pos hδ hm
    obtain ⟨hsη, hcη, hKη, hη01, hη1, hdη⟩ := hη j
    have h := hstep A x₀ (ρ j) (D (j+1)) (s j) (s (j+1)) t (k j) M (δ/m) (K*m/R)
      u G (η j) (hρ j) (hD (j+1)).1.measurableSet (hDD j)
      (sub_pos.mp hgap) (hst (j+1)) hd hM.le (by positivity)
      (hu j) (hE j) (hfloor j) hsη hcη hKη hη01 hη1 hdη
    let Z := {z ∈ Q (j+1) | u z < k j - δ/m}
    have hsub : Ys (j+1) ⊆ Z := fun z hz => ⟨hz.1, hz.2.trans_le (by linarith [hlevel j])⟩
    let L₁ := M^2/(s (j+1)-s j)+M^p.val*(K*m/R)^p.val
    have hbnd : L₁ ≤ L*m^p.val/R^p.val := by
      have ht₁ := div_le_div_of_nonneg_left (sq_nonneg M) (div_pos (mul_pos hγ hRp) hm) (htime j)
      have ht₂ : M^2/(γ*R^p.val/m) = (M^2/γ*m)/R^p.val := by field_simp
      rw [ht₂] at ht₁
      have hmP : m ≤ m^p.val := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hm₁ p.one_lt.le
      have ht₃ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmP (show 0 ≤ M^2/γ by positivity)) hRp.le
      dsimp only [L₁, L]
      rw [Real.div_rpow (mul_nonneg hK.le hm.le) hR.le, Real.mul_rpow hK.le hm.le,
        add_mul, add_div]
      exact add_le_add (ht₁.trans ht₃) (by ring_nf; exact le_rfl)
    have hYstep : ENNReal.ofReal ((δ/m)^q) * volume (Ys (j+1)) ≤
        ENNReal.ofReal C * (ENNReal.ofReal (L*m^p.val/R^p.val)*volume (Ys j))^b := by
      refine (mul_le_mul' le_rfl (measure_mono hsub)).trans (h.trans ?_)
      exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
        (mul_le_mul' (ENNReal.ofReal_le_ofReal hbnd) le_rfl) hb.le)
    have hf : ENNReal.ofReal C * (ENNReal.ofReal (L*m^p.val/R^p.val)*volume (Ys j))^b ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg hb.le (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hYf j)))
    have hr := ENNReal.toReal_mono hf hYstep
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hd.le _),
      ENNReal.toReal_ofReal hC.le, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (show 0 ≤ L*m^p.val/R^p.val by positivity)] at hr
    have hrr : (δ/m)^q * Y (j+1) ≤ C * (L*m^p.val*Y j)^b := by
      have he (j : ℕ) : (volume (Ys j)).toReal = Y j * V := (div_mul_cancel₀ _ hV.ne').symm
      rw [he (j+1), he j, ← mul_assoc,
        show L*m^p.val/R^p.val*(Y j*V) = (L*m^p.val*Y j)*(V/R^p.val) by ring,
        Real.mul_rpow (by positivity : 0 ≤ L*m^p.val*Y j) (by positivity), hscl] at hr
      rw [← mul_assoc] at hr
      exact le_of_mul_le_mul_right hr hV
    apply ((le_div_iff₀ (Real.rpow_pos_of_pos hd q)).mpr
      (show Y (j+1) * (δ/m)^q ≤ _ by simpa only [mul_comm] using hrr)).trans_eq
    have hbn : 1+1/N = b := by dsimp only [N, b]; field_simp
    have hmB : m^(p.val*b+q) = B^j := by
      dsimp only [m, B]
      rw [← Real.rpow_natCast (2:ℝ) j, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
        mul_comm (j:ℝ), Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
    have hY₀ : 0 ≤ Y j := div_nonneg ENNReal.toReal_nonneg hV.le
    rw [hbn, Real.mul_rpow (by positivity : 0 ≤ L*m^p.val) hY₀,
      Real.mul_rpow hL.le (Real.rpow_nonneg hm.le _), ← Real.rpow_mul hm.le,
      Real.div_rpow hδ.le hm.le, div_div_eq_mul_div]
    calc
      _ = C * L^b * (m^(p.val*b)*m^q) * Y j^b / δ^q := by dsimp only [Y]; ring
      _ = _ := by rw [← Real.rpow_add hm, hmB]; dsimp only [C₀]; ring
  have hLim := (Regularity.Internal.nonlinear_iteration_threshold N C₀ B hN hC₀ hB
    Y (fun _ => div_nonneg ENNReal.toReal_nonneg hV.le) hrecur hsmall).2
  have hZero : (volume S).toReal / V ≤ 0 := ge_of_tendsto hLim
    (Eventually.of_forall fun j => div_le_div_of_nonneg_right
      (ENNReal.toReal_mono (hYf j) (measure_mono (hS j))) hV.le)
  have hz : (volume S).toReal ≤ 0 := by simpa only [zero_mul] using (div_le_iff₀ hV).mp hZero
  exact ((ENNReal.toReal_eq_zero_iff (volume S)).mp (le_antisymm hz ENNReal.toReal_nonneg)).resolve_right
    (ne_top_of_le_ne_top (hYf 0) (measure_mono (hS 0)))

/-- Quantitative interior cutoffs with the constant fixed before the open set and width.
The convolution construction applies in dimension one as well. -/
private theorem exists_quantitative_interior_cutoff (n : ℕ) :
    ∃ Cn : ℝ, 0 < Cn ∧ ∀ D : Set (PParabolic.Space n), IsOpen D → Bornology.IsBounded D →
      ∀ ε : ℝ, 0 < ε → ∃ chi : PParabolic.Space n → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) chi ∧ HasCompactSupport chi ∧ tsupport chi ⊆ D ∧
        (∀ x, 0 ≤ chi x ∧ chi x ≤ 1) ∧
        (∀ x ∈ D, 3 * ε < Metric.infDist x Dᶜ → chi x = 1) ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient chi x‖ ≤ Cn / ε) ∧
        (∀ x, x ∉ D ∨ 3 * ε < Metric.infDist x Dᶜ → PParabolic.FunctionSpaces.smoothSpatialGradient chi x = 0) := by
  obtain ⟨Cn, hCn, hgrad⟩ := Wiener.BoundaryTrace.exists_kernel_gradient_integral_bound n
  refine ⟨Cn, hCn, fun D _hD hb ε hε => ?_⟩
  let r : PParabolic.Analysis.Internal.SpatialLpMollification.Radius := ⟨ε, hε⟩
  let E : Set (PParabolic.Space n) := {x | 2 * ε < Metric.infDist x Dᶜ}
  let f : PParabolic.Space n → ℝ := E.indicator (fun _ => 1)
  let k := PParabolic.Analysis.Internal.SpatialLpMollification.kernel n r
  let chi := f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] k
  have hd : Continuous (fun x : PParabolic.Space n => Metric.infDist x Dᶜ) :=
    (Metric.lipschitz_infDist_pt Dᶜ).continuous
  have hE : IsOpen E := isOpen_lt continuous_const hd
  have hposD {x : PParabolic.Space n} (hx : 0 < Metric.infDist x Dᶜ) : x ∈ D := by
    by_contra hxD
    have hz := Metric.infDist_zero_of_mem (show x ∈ Dᶜ from hxD)
    linarith
  have hED : E ⊆ D := fun x hx => hposD (lt_trans (by positivity) hx)
  have hEb : Bornology.IsBounded E := hb.subset hED
  have hf : Integrable f volume :=
    (integrableOn_const (C := (1 : ℝ)) hEb.measure_lt_top.ne).integrable_indicator hE.measurableSet
  have hf01 (x : PParabolic.Space n) : 0 ≤ f x ∧ f x ≤ 1 := by
    by_cases hx : x ∈ E <;> simp [f, hx]
  have hfc : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact hEb.isCompact_closure
    intro x hx
    apply subset_closure
    by_contra hxE
    exact hx (by simp [f, hxE])
  have hk : ContDiff ℝ (⊤ : ℕ∞) k := PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n r
  have hkc : HasCompactSupport k := PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n r
  have hch : ContDiff ℝ (⊤ : ℕ∞) chi :=
    hkc.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hf.locallyIntegrable hk
  have hcc : HasCompactSupport chi := hfc.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hkc
  have hki : Integrable k volume := hk.continuous.integrable_of_hasCompactSupport hkc
  have hchi01 (x : PParabolic.Space n) : 0 ≤ chi x ∧ chi x ≤ 1 := by
    change 0 ≤ ∫ y, f y * k (x-y) ∧ (∫ y, f y * k (x-y)) ≤ 1
    constructor
    · apply integral_nonneg
      intro y
      exact mul_nonneg (hf01 y).1 (PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg n r _)
    · calc
        _ ≤ ∫ y, k (x-y) := by
          apply integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun y => mul_nonneg (hf01 y).1 (PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg n r _))
            (hki.comp_sub_left x)
          exact Filter.Eventually.of_forall fun y =>
            mul_le_of_le_one_left (PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg n r _) (hf01 y).2
        _ = 1 := by rw [integral_sub_left_eq_self]; exact PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel n r
  have hnorm {z : PParabolic.Space n} (hz : k z ≠ 0) : ‖z‖ ≤ ε :=
    PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero r hz
  have hcs : tsupport chi ⊆ {x | ε ≤ Metric.infDist x Dᶜ} := by
    apply closure_minimal
    · intro x hx
      change ε ≤ Metric.infDist x Dᶜ
      by_contra hxdeep
      have hxlt : Metric.infDist x Dᶜ < ε := lt_of_not_ge hxdeep
      apply hx
      change (∫ y, f y * k (x-y)) = 0
      apply integral_eq_zero_of_ae
      apply Filter.Eventually.of_forall
      intro y
      by_cases hy : y ∈ E
      · have hky : k (x-y) = 0 := by
          by_contra hne
          have hb := Metric.infDist_le_infDist_add_dist (s := Dᶜ) (x := y) (y := x)
          rw [dist_eq_norm, norm_sub_rev] at hb
          have := hnorm hne
          change 2 * ε < Metric.infDist y Dᶜ at hy
          linarith
        simp only [hky, mul_zero, Pi.zero_apply]
      · simp [f, hy]
    · exact isClosed_le continuous_const hd
  have hsupport : tsupport chi ⊆ D := fun x hx => hposD (lt_of_lt_of_le hε (hcs hx))
  have hplateau (x : PParabolic.Space n) (hx : 3 * ε < Metric.infDist x Dᶜ) : chi x = 1 := by
    change (∫ y, f y * k (x-y)) = 1
    calc
      _ = ∫ y, k (x-y) := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro y
        by_cases hky : k (x-y) = 0
        · simp [hky]
        · have hb := Metric.infDist_le_infDist_add_dist (s := Dᶜ) (x := x) (y := y)
          rw [dist_eq_norm] at hb
          have hy : y ∈ E := by
            change 2 * ε < Metric.infDist y Dᶜ
            have := hnorm hky
            linarith
          simp [f, hy]
      _ = 1 := by rw [integral_sub_left_eq_self]; exact PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel n r
  refine ⟨chi, hch, hcc, hsupport, hchi01, fun x _ hx => hplateau x hx, ?_, ?_⟩
  · intro x
    exact (Wiener.BoundaryTrace.gradient_convolution_bound hf.locallyIntegrable hf01 hk hkc x).trans (hgrad r).2
  · intro x hx
    have hz : fderiv ℝ chi x = 0 := by
      rcases hx with hx | hx
      · have hxt : x ∉ tsupport chi := fun h => hx (hsupport h)
        by_contra hn
        exact hxt (support_fderiv_subset ℝ hn)
      · have he : chi =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
          filter_upwards [(isOpen_lt continuous_const hd).mem_nhds hx] with y hy
          exact hplateau y hy
        rw [he.fderiv_eq]
        exact (hasFDerivAt_const (1 : ℝ) x).fderiv
    apply PiLp.ext
    intro i
    simp [PParabolic.FunctionSpaces.smoothSpatialGradient, hz, PParabolic.HilbertVec.ofVec]

/-- Quantitative spatial cutoffs on the literal source cubes, with their
constant fixed before all centers and radii. -/
private theorem exists_measure_to_point_cube_cutoff (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : PParabolic.Space n) (ρ R : ℝ), 0 ≤ ρ → ρ < R →
      ∃ χ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
        tsupport χ ⊆ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ R ∧
        (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
        (∀ x ∈ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ ρ, χ x = 1) ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient χ x‖ ≤ C / (R-ρ)) := by
  obtain ⟨C, hC, hcut⟩ := exists_quantitative_interior_cutoff n
  refine ⟨4*C, by positivity, ?_⟩
  intro x₀ ρ R hρ hρR
  let D := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube x₀ R
  have hR : 0 < R := lt_of_le_of_lt hρ hρR
  have hD : IsOpen D := by
    dsimp only [D, PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCube]
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i : Fin n =>
      isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const
  have hbD : Bornology.IsBounded D := by
    apply (isBounded_iff_forall_norm_le).2
    refine ⟨R+‖x₀‖, ?_⟩
    intro x hx
    have hxnorm : ‖x-x₀‖ ≤ R := by
      apply (pi_norm_le_iff_of_nonneg hR.le).2
      intro i
      exact (hx i).le
    calc
      ‖x‖ = ‖(x-x₀)+x₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖x-x₀‖+‖x₀‖ := norm_add_le _ _
      _ ≤ R+‖x₀‖ := add_le_add hxnorm le_rfl
  let ε := (R-ρ)/4
  have hε : 0 < ε := div_pos (sub_pos.mpr hρR) (by norm_num)
  obtain ⟨χ, hχ, hcχ, hsχ, hχ01, hχone, hχgrad, _⟩ := hcut D hD hbD ε hε
  refine ⟨χ, hχ, hcχ, hsχ, hχ01, ?_, ?_⟩
  · intro x hx
    have hxD : x ∈ D := fun i => (hx i).trans hρR
    have hn0 : 0 < n := hn
    let i₀ : Fin n := ⟨0, hn0⟩
    have hnonempty : Dᶜ.Nonempty := by
      refine ⟨fun i => x₀ i+R, ?_⟩
      intro hz
      have hi := hz i₀
      simp only [add_sub_cancel_left, abs_of_pos hR] at hi
      exact (lt_irrefl R) hi
    have hdist : R-ρ ≤ Metric.infDist x Dᶜ := by
      apply (Metric.le_infDist hnonempty).2
      intro z hz
      have hz' : ¬ ∀ i, |z i-x₀ i| < R := hz
      push Not at hz'
      obtain ⟨i, hi⟩ := hz'
      have hd : |z i-x i| ≤ dist x z := by
        simpa only [Real.dist_eq, dist_comm z x] using dist_le_pi_dist z x i
      have htri : |z i-x₀ i| ≤ |z i-x i|+|x i-x₀ i| := by
        simpa only [sub_add_sub_cancel] using abs_add_le (z i-x i) (x i-x₀ i)
      have hh := (hi.trans htri).trans (add_le_add hd (hx i).le)
      linarith only [hh]
    apply hχone x hxD
    exact (show 3*ε < R-ρ by dsimp [ε]; linarith only [hρR]).trans_le hdist
  · intro x
    calc
      ‖PParabolic.FunctionSpaces.smoothSpatialGradient χ x‖ ≤ C/ε := hχgrad x
      _ = 4*C/(R-ρ) := by dsimp only [ε]; field_simp

/-- The spatial measure in dimension zero has one point of mass one. -/
private theorem volume_space_zero : (volume : Measure (Space 0)) = Measure.dirac 0 := by
  have huniv : (volume : Measure (Space 0)) univ = 1 := by
    rw [volume_pi, Measure.pi_univ, Finset.prod_of_isEmpty]
  ext s hs
  by_cases h : (0 : Space 0) ∈ s
  · have heq : s = univ := eq_univ_of_forall fun x => (Subsingleton.elim x 0) ▸ h
    rw [heq, huniv, Measure.dirac_apply' _ MeasurableSet.univ]
    simp
  · have heq : s = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
      h ((Subsingleton.elim x 0) ▸ hx)
    simp [heq]

/-- With no spatial variables, the weak time inequality makes the state monotone on good times. -/
private theorem zero_dimensional_good_times {p : Exponent} {A : StructureOperator 0}
    {a b : ℝ} (hab : a < b) {u : Space 0 × ℝ → ℝ} {G : Space 0 × ℝ → HilbertVec 0}
    (hu : _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A (spaceTimeCylinder univ a b) u G)
    (hE : HasEnergyOn p univ a b u G) :
    ∃ good : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioo a b), t ∈ good) ∧
      MonotoneOn (fun t => u (0,t)) (good ∩ Ioo a b) := by
  let E (t : ℝ) := -u (0,t)
  have hdirac : (volume.restrict (univ : Set (Space 0))) = Measure.dirac 0 := by
    rw [Measure.restrict_univ, volume_space_zero]
  let : IsFiniteMeasure (volume.restrict (univ : Set (Space 0))) :=
    hdirac.symm ▸ inferInstanceAs (IsFiniteMeasure (Measure.dirac (0 : Space 0)))
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure (univ : Set (Space 0)) a b) :=
    inferInstanceAs (IsFiniteMeasure ((volume.restrict (univ : Set (Space 0))).prod
      (volume.restrict (Ioo a b))))
  have hi := hE.value_memLp.integrable p.q_one_lt.le
  have hEi : IntegrableOn E (Ioo a b) := by
    have h := (hi.neg).integral_prod_right
    simpa only [IntegrableOn, E, hdirac, integral_dirac, Pi.neg_apply] using h
  have hweak {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hcθ : HasCompactSupport θ)
      (hsθ : tsupport θ ⊆ Ioo a b) (hθ01 : ∀ t, 0 ≤ θ t ∧ θ t ≤ 1) :
      (∫ t in Ioo a b, (0 : ℝ) * θ t) ≤ ∫ t in Ioo a b, E t * deriv θ t := by
    let q : Space 0 → ℝ := fun _ => 1
    have hq : ContDiff ℝ ∞ q := contDiff_const
    have hcq : HasCompactSupport q := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_singleton (x := (0 : Space 0))) ?_
      intro x _
      exact mem_singleton_iff.mpr (Subsingleton.elim x 0)
    let φ := Trace.productTest q θ
    have hφ : ContDiff ℝ ∞ φ := Trace.contDiff_productTest hq hθ
    have hsφ : tsupport φ ⊆ spaceTimeCylinder univ a b :=
      Trace.tsupport_productTest.trans (Set.prod_mono (subset_univ _) hsθ)
    let test : Analysis.smoothTestSubmodule (spaceTimeCylinder univ a b) :=
      ⟨φ, hφ, Trace.hasCompactSupport_productTest hcq hcθ, hsφ⟩
    have h := hu.2 test (fun z => by simpa [test, φ, Trace.productTest, q] using (hθ01 z.2).1)
    simp only [Pi.zero_apply, zero_mul, integral_zero] at h
    have heq (z : Space 0 × ℝ) : weakIntegrand A u G test z = -u z * deriv θ z.2 := by
      change weakIntegrand A u G φ z = _
      rw [weakIntegrand, Trace.productTest_timeDerivative hq hθ,
        Subsingleton.elim (testSpatialGradient φ z) 0, inner_zero_right]
      simp [q]
    rw [← show cylinderMeasure (univ : Set (Space 0)) a b =
      volume.restrict (spaceTimeCylinder univ a b) from Measure.prod_restrict _ _,
      integral_congr_ae (Eventually.of_forall heq)] at h
    have hθm : MemLp (deriv θ) ⊤ (volume.restrict (Ioo a b)) :=
      (hθ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hcθ.deriv
    have hInt : Integrable (fun z : Space 0 × ℝ => -u z * deriv θ z.2)
        ((volume.restrict univ).prod (volume.restrict (Ioo a b))) :=
      hi.neg.mul_of_top_left (hθm.comp_snd _)
    change 0 ≤ ∫ z, -u z * deriv θ z.2 ∂(volume.restrict univ).prod (volume.restrict (Ioo a b)) at h
    rw [integral_prod_symm _ hInt, hdirac] at h
    simpa only [integral_dirac, E, zero_mul, integral_zero] using h
  obtain ⟨good, hgood, hmono⟩ := exists_energy_endpoints_of_distribution hab hEi
    (integrable_zero _ _ _) hweak
  refine ⟨good, hgood, fun s hs t ht hst => ?_⟩
  rcases hst.eq_or_lt with rfl | hst
  · exact le_rfl
  · have h := hmono s t hs.1 ht.1 hs.2.1 hst ht.2.2
    simpa only [E, Pi.zero_apply, integral_zero, add_zero, neg_le_neg_iff] using h

/-- The backward lower estimate in dimension zero follows from scalar time monotonicity. -/
private theorem exists_backward_lower_iteration_zero (p : Exponent)
    {ν Λ : ℝ} (a M : ℝ) (ha1 : a < 1) (hM : 0 < M) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ ∀ (A : StructureOperator 0) [IsPStructure p ν Λ A]
      (U : Set (Space 0 × ℝ)), IsOpen U →
      ∀ (x₀ : Space 0) (t₀ r k : ℝ), 0 < r →
      closure (measureToPointBackwardCylinder x₀ t₀ r p) ⊆ U →
      ∀ (u : Space 0 × ℝ → ℝ) (G : Space 0 × ℝ → HilbertVec 0),
      _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G →
      (∀ᵐ z ∂volume.restrict (measureToPointBackwardCylinder x₀ t₀ r p), k ≤ u z) →
      volume (measureToPointBackwardLowSet x₀ t₀ r p u k M a 0) ≤
        ENNReal.ofReal β * volume (measureToPointBackwardNestedCylinder x₀ t₀ r p 0) →
      ∀ᵐ z ∂volume.restrict (measureToPointBackwardCylinder x₀ t₀ (3*r/4) p), k+a*M ≤ u z := by
  let γ := (3/4:ℝ)^p.val
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) p.pos
  let β := (1-γ)/2
  have hβ : 0 < β := by dsimp [β]; linarith
  refine ⟨β, hβ, by dsimp [β]; linarith, ?_⟩
  intro A _ U hU x₀ t₀ r k hr hQ u G hu _ hsmall
  let b := t₀-r^p.val
  let c := t₀-(3*r/4)^p.val
  have hp0 : 0 < r^p.val := Real.rpow_pos_of_pos hr _
  have hcp : (3*r/4)^p.val = γ * r^p.val := by
    rw [show 3*r/4 = (3/4)*r by ring, Real.mul_rpow (by norm_num) hr.le]
  have hct : c < t₀ := sub_lt_self _ (Real.rpow_pos_of_pos (by positivity) _)
  have hbc : b < c := by
    dsimp only [b, c]
    rw [hcp]
    exact sub_lt_sub_left (mul_lt_of_lt_one_left hp0 hγ1) _
  have hbt : b < t₀ := hbc.trans hct
  have hbase (R : ℝ) : measureToPointBackwardCube x₀ R = univ := by
    ext x
    exact ⟨fun _ => trivial, fun _ i => Fin.elim0 i⟩
  have hQeq : measureToPointBackwardCylinder x₀ t₀ r p = spaceTimeCylinder univ b t₀ := by
    rw [measureToPointBackwardCylinder, hbase]
    rfl
  have hfit : closure (univ : Set (Space 0)) ×ˢ Icc b t₀ ⊆ U := by
    rw [hQeq, spaceTimeCylinder, closure_prod_eq, closure_Ioo hbt.ne] at hQ
    exact hQ
  have huniv : IsCompact (closure (univ : Set (Space 0))) := by
    rw [closure_univ, show (univ : Set (Space 0)) = {0} from
      eq_univ_of_forall (fun x => mem_singleton_iff.mpr (Subsingleton.elim x 0)) |>.symm]
    exact isCompact_singleton
  have hE := hu.1.rawEnergy.2.2 univ isOpen_univ huniv b t₀ hbt hfit
  have hu' := hu.restrict (isOpen_univ.prod isOpen_Ioo) (fun z hz => hfit
    ⟨subset_closure hz.1, Ioo_subset_Icc_self hz.2⟩)
  obtain ⟨good, hgood, hmono⟩ := zero_dimensional_good_times hbt hu' hE
  have hvol : (volume : Measure (Space 0 × ℝ)) = Measure.map (Prod.mk 0) volume := by
    change (volume : Measure (Space 0)).prod volume = _
    rw [volume_space_zero, Measure.dirac_prod]
  have hvol_apply (s : Set (Space 0 × ℝ)) : volume s = volume ((Prod.mk 0) ⁻¹' s) := by
    rw [hvol, (measurableEmbedding_prodMk_left (0 : Space 0)).map_apply]
  have hR0 : measureToPointBackwardRadius 0 = 1 := by norm_num [measureToPointBackwardRadius]
  have hL0 : measureToPointBackwardLevel k M a 0 = k+M := by
    simp only [measureToPointBackwardLevel, pow_zero, div_one]
    ring
  have hnested : measureToPointBackwardNestedCylinder x₀ t₀ r p 0 = spaceTimeCylinder univ b t₀ := by
    rw [measureToPointBackwardNestedCylinder, hR0, mul_one, hbase]
    rfl
  have hsmall' : volume {t ∈ Ioo b t₀ | u (0,t) < k+M} ≤ ENNReal.ofReal (β*r^p.val) := by
    rw [measureToPointBackwardLowSet, hL0, hnested, hvol_apply, hvol_apply] at hsmall
    have hl : (Prod.mk (0 : Space 0)) ⁻¹' {z ∈ spaceTimeCylinder univ b t₀ | u z < k+M} =
        {t ∈ Ioo b t₀ | u (0,t) < k+M} := by ext t; simp [spaceTimeCylinder]
    have hb' : (Prod.mk (0 : Space 0)) ⁻¹' spaceTimeCylinder univ b t₀ = Ioo b t₀ := by
      ext t
      simp [spaceTimeCylinder]
    rw [hl, hb', Real.volume_Ioo, show t₀-b = r^p.val by dsimp only [b]; ring,
      ← ENNReal.ofReal_mul hβ.le] at hsmall
    exact hsmall
  have hgood' := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hct.le) hgood
  have hex : ∃ t ∈ good ∩ Ioo b c, k+M ≤ u (0,t) := by
    by_contra! h
    have hle : volume (Ioo b c) ≤ volume {t ∈ Ioo b t₀ | u (0,t) < k+M} := by
      apply measure_mono_ae
      change ∀ᵐ t ∂volume, t ∈ Ioo b c → t ∈ {t ∈ Ioo b t₀ | u (0,t) < k+M}
      rw [← ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hgood', ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht htI
      exact ⟨⟨htI.1, htI.2.trans hct⟩, h t ⟨ht, htI⟩⟩
    have hgap : c-b = (1-γ)*r^p.val := by dsimp only [b, c]; rw [hcp]; ring
    have hlt : β*r^p.val < c-b := by
      rw [hgap]
      exact mul_lt_mul_of_pos_right (by dsimp only [β]; linarith) hp0
    rw [Real.volume_Ioo] at hle
    exact (not_lt_of_ge (hle.trans hsmall')) ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt)
  obtain ⟨s, hs, hsu⟩ := hex
  have hgood'' := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hbc.le) hgood
  have htime : ∀ᵐ t ∂volume.restrict (Ioo c t₀), k+a*M ≤ u (0,t) := by
    filter_upwards [hgood'', ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht htI
    have hk : k+a*M ≤ k+M := by linarith only [mul_le_of_le_one_left hM.le ha1.le]
    exact hk.trans
      (hsu.trans (hmono ⟨hs.1, hs.2.1, hs.2.2.trans hct⟩
        ⟨ht, hbc.trans htI.1, htI.2⟩ (hs.2.2.trans htI.1).le))
  rw [ae_iff, measureToPointBackwardCylinder, hbase, Measure.restrict_apply'
    (MeasurableSet.univ.prod measurableSet_Ioo), hvol_apply]
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo] at htime
  convert htime using 2
  ext t
  simp [c, Real.rpow_eq_pow]

/-- Structural backward-cube iteration on the cylinders of
`eq:weak-harnack`. The time top and shrinking levels are those of the
centered measure-to-point proof. -/
private theorem exists_backward_lower_iteration_on_backward_local (n : ℕ) (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) (a M : ℝ) (_ha : 0 < a) (ha1 : a < 1) (hM : 0 < M) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (U : Set (Space n × ℝ)), IsOpen U →
      ∀ (x₀ : Space n) (t₀ r k : ℝ), 0 < r →
      closure (measureToPointBackwardCylinder x₀ t₀ r p) ⊆ U →
      ∀ (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G →
      (∀ᵐ z ∂volume.restrict (measureToPointBackwardCylinder x₀ t₀ r p), k ≤ u z) →
      volume (measureToPointBackwardLowSet x₀ t₀ r p u k M a 0) ≤
        ENNReal.ofReal β * volume (measureToPointBackwardNestedCylinder x₀ t₀ r p 0) →
      ∀ᵐ z ∂volume.restrict (measureToPointBackwardCylinder x₀ t₀ (3*r/4) p), k+a*M ≤ u z := by
  by_cases hn : 1 ≤ n
  swap
  · have he : n = 0 := by omega
    subst n
    exact exists_backward_lower_iteration_zero p a M ha1 hM
  obtain ⟨C, hC, hcut⟩ := exists_measure_to_point_cube_cutoff n hn
  let K := 8*C
  have hK : 0 < K := by positivity
  let δ := (1-a)*M/2
  let γ := (3/4:ℝ)^(p.val-1)/8
  obtain ⟨β, hβ, hThreshold⟩ := exists_deficit_sublevel_threshold n hn p hν hΛ
    M δ γ K hM (by dsimp only [δ]; positivity) (by positivity) hK
  let β₀ := min (1/2) (β / (2:ℝ)^n)
  have hβ₀ : 0 < β₀ := lt_min (by norm_num) (by positivity)
  have hβ₁ := (min_le_left (1/2 : ℝ) (β / (2:ℝ)^n)).trans_lt (by norm_num : (1/2:ℝ)<1)
  refine ⟨β₀, hβ₀, hβ₁, ?_⟩
  intro A _ U hU x₀ t₀ r k hr hQ u G hu hfloor hsmall
  let R := measureToPointBackwardRadius
  let D (j : ℕ) := measureToPointBackwardCube x₀ (r*R j)
  let s (j : ℕ) := t₀-(r*R j)^p.val
  let L := measureToPointBackwardLevel k M a
  have hR (j : ℕ) : 0 < R j := (by norm_num : (0:ℝ)<3/4).trans_le
    (measureToPointBackwardRadius_bounds j).1
  have hs (j : ℕ) : s j < t₀ := sub_lt_self _ (Real.rpow_pos_of_pos (mul_pos hr (hR j)) _)
  have hD (j : ℕ) : IsOpen (D j) ∧ IsCompact (closure (D j)) :=
    measureToPointBackwardCube_open_compact x₀ (mul_pos hr (hR j))
  have hb (j : ℕ) : Bornology.IsBounded (D j) := ((hD j).2.isBounded).subset subset_closure
  have hDsub (j : ℕ) : D (j+1) ⊆ D j := fun z hz i =>
    (hz i).trans_le (mul_le_mul_of_nonneg_left
      (measureToPointBackwardRadius_antitone (Nat.le_succ j)) hr.le)
  have hDlarge (j : ℕ) : D j ⊆ measureToPointBackwardCube x₀ r := fun x hx i =>
    (hx i).trans_le (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (measureToPointBackwardRadius_bounds j).2 hr.le)
  have htlarge (j : ℕ) : t₀-r^p.val ≤ s j := by
    apply sub_le_sub_left
    exact Real.rpow_le_rpow (mul_nonneg hr.le (hR j).le)
      (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (measureToPointBackwardRadius_bounds j).2 hr.le) p.pos.le
  have hclosed : closure (measureToPointBackwardCylinder x₀ t₀ r p) =
      closure (measureToPointBackwardCube x₀ r) ×ˢ Icc (t₀-r^p.val) t₀ := by
    rw [measureToPointBackwardCylinder, Real.rpow_eq_pow, closure_prod_eq, closure_Ioo
      (sub_lt_self t₀ (Real.rpow_pos_of_pos hr p.val)).ne]
  have hlocal (j : ℕ) : closure (D j) ×ˢ Icc (s j) t₀ ⊆ U := by
    rw [hclosed] at hQ
    exact (Set.prod_mono (closure_mono (hDlarge j)) (Icc_subset_Icc_left (htlarge j))).trans hQ
  have hE (j : ℕ) : HasEnergyOn p (D j) (s j) t₀ u G :=
    hu.1.rawEnergy.2.2 _ (hD j).1 (hD j).2 _ _ (hs j) (hlocal j)
  have hu' (j : ℕ) : _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A (spaceTimeCylinder (D j) (s j) t₀) u G :=
    hu.restrict ((hD j).1.prod isOpen_Ioo) (fun z hz =>
      hlocal j ⟨subset_closure hz.1, Ioo_subset_Icc_self hz.2⟩)
  have hkk (j : ℕ) : L j - M ≤ k := by
    have hh := div_le_self (mul_nonneg (sub_nonneg.mpr ha1.le) hM.le)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j))
    dsimp only [L, measureToPointBackwardLevel]
    linarith
  have hf (j : ℕ) : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder (D j) (s j) t₀), L j - M ≤ u z :=
    (hfloor.filter_mono (ae_mono (Measure.restrict_mono
      (Set.prod_mono (hDlarge j) (Ioo_subset_Ioo_left (htlarge j))) le_rfl))).mono
      (fun z hz => (hkk j).trans hz)
  have hlevel (j : ℕ) : δ/(2:ℝ)^j ≤ L j - L (j+1) := by
    apply le_of_eq
    dsimp only [L, δ, measureToPointBackwardLevel]
    rw [pow_succ]
    field_simp
    ring
  have htime (j : ℕ) : γ*r^p.val/(2:ℝ)^j ≤ s (j+1) - s j := by
    have hgap : R j - R (j+1) = (1/8)/(2:ℝ)^j := by
      rw [measureToPointBackwardRadius_gap, show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num,
        inv_pow]
      exact (div_eq_mul_inv _ _).symm
    have hmul {x : ℝ} (hx : 0 < x) : x^p.val = x*x^(p.val-1) := by
      calc
        x^p.val = x^(1+(p.val-1)) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add hx, Real.rpow_one]
    have hgap' : (3/4:ℝ)^(p.val-1)*(R j - R (j+1)) ≤ (R j)^p.val - (R (j+1))^p.val := by
      have hh := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 3/4)
        (measureToPointBackwardRadius_bounds (j+1)).1 (sub_nonneg.mpr p.one_lt.le)
      have hm := Real.rpow_le_rpow (hR (j+1)).le
        (measureToPointBackwardRadius_antitone (Nat.le_succ j)) (sub_nonneg.mpr p.one_lt.le)
      rw [hmul (hR j), hmul (hR (j+1))]
      calc
        _ ≤ (R (j+1))^(p.val-1)*(R j-R (j+1)) :=
          mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (measureToPointBackwardRadius_antitone (Nat.le_succ j)))
        _ ≤ _ := by
          have hm' := mul_le_mul_of_nonneg_left hm (hR j).le
          linarith only [hm']
    have hh := mul_le_mul_of_nonneg_left hgap' (Real.rpow_nonneg hr.le p.val)
    rw [hgap, mul_sub] at hh
    dsimp only [γ, s]
    rw [Real.mul_rpow hr.le (hR j).le, Real.mul_rpow hr.le (hR (j+1)).le]
    calc
      _ = r^p.val*((3/4:ℝ)^(p.val-1)*((1/8)/(2:ℝ)^j)) := by ring
      _ ≤ _ := hh.trans_eq (by ring)
  have hcut' (j : ℕ) := hcut x₀ (r*R (j+1)) (r*R j) (mul_nonneg hr.le (hR _).le)
    (mul_lt_mul_of_pos_left (sub_pos.mp (by rw [measureToPointBackwardRadius_gap]; positivity)) hr)
  choose η hη using hcut'
  have hη' (j : ℕ) : ContDiff ℝ ∞ (η j) ∧ HasCompactSupport (η j) ∧ tsupport (η j) ⊆ D j ∧
        (∀ x, 0 ≤ η j x ∧ η j x ≤ 1) ∧ (∀ x ∈ D (j+1), η j x = 1) ∧
        (∀ x, ‖smoothSpatialGradient (η j) x‖ ≤ K * (2:ℝ)^j / r) := by
    obtain ⟨hc, hcs, hs, h01, hone, hg⟩ := hη j
    refine ⟨hc, hcs, hs, h01, hone, fun x => (hg x).trans_eq ?_⟩
    rw [← mul_sub, measureToPointBackwardRadius_gap]
    simp only [K, show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num, inv_pow]
    field_simp
  have hfit : (volume (measureToPointBackwardLowSet x₀ t₀ r p u k M a 0)).toReal /
      r^((n:ℝ)+p.val) ≤ β := by
    have htop : volume (measureToPointBackwardNestedCylinder x₀ t₀ r p 0) ≠ ⊤ := by
      have hf : volume (spaceTimeCylinder (D 0) (s 0) t₀) < ⊤ :=
        ((hb 0).prod (Metric.isBounded_Ioo (s 0) t₀)).measure_lt_top
      exact hf.ne
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop) hsmall
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hβ₀.le] at h
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hr _)).mpr (h.trans ?_)
    apply (mul_le_mul_of_nonneg_left
      (Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_nested_volume_bounds p x₀ t₀ hr 0).2.2
        hβ₀.le).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp (min_le_right _ _)) (by positivity)
  let Q' := measureToPointBackwardCylinder x₀ t₀ (3*r/4) p
  let Bad := {z ∈ Q' | u z < k+a*M}
  have hnull : volume Bad = 0 := by
    apply hThreshold A x₀ (fun j => r * R j) s L t₀ r u G η hr
      (fun j => mul_pos hr (hR j)) hDsub hs htime hlevel hu' hE hf hη' hfit
    intro j z hz
    have hR' : (3/4 : ℝ) < R j :=
      lt_add_of_pos_right _ (pow_pos (by norm_num) _)
    have hwidth : 3*r/4 < r*R j := by linarith [mul_lt_mul_of_pos_left hR' hr]
    have hpow := Real.rpow_lt_rpow (by positivity : 0 ≤ 3*r/4) hwidth p.pos
    exact ⟨⟨fun i => (hz.1.1 i).trans hwidth, (sub_lt_sub_left hpow _).trans hz.1.2.1, hz.1.2.2⟩,
      hz.2.trans_le (le_add_of_nonneg_right (by positivity : 0 ≤ (1-a)*M/(2:ℝ)^j))⟩
  have hm : MeasurableSet Q' := (measureToPointBackwardCube_open_compact x₀ (by positivity : 0 < 3*r/4)).1.measurableSet.prod measurableSet_Ioo
  rw [ae_iff, Measure.restrict_apply' hm]
  have he : {z | ¬ k+a*M ≤ u z} ∩ Q' = Bad := by
    ext z
    simp only [Bad, mem_inter_iff, mem_ofPred_eq, not_le, and_comm]
  rw [he]
  exact hnull

/-- Structural backward-cube iteration on the cylinders of
`eq:weak-harnack`. The time top and shrinking levels are those of the
centered measure-to-point proof. -/
private theorem exists_backward_lower_iteration (n : ℕ) (p : Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) (a M : ℝ) (_ha : 0 < a) (ha1 : a < 1) (hM : 0 < M) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (U : Set (Space n × ℝ)), IsOpen U →
      ∀ (x₀ : Space n) (t₀ r k : ℝ), 0 < r →
      closure (measureToPointCylinder x₀ t₀ r p) ⊆ U →
      ∀ (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G →
      (∀ᵐ z ∂volume.restrict (measureToPointCylinder x₀ t₀ r p), k ≤ u z) →
      volume (measureToPointBackwardLowSet x₀ t₀ r p u k M a 0) ≤
        ENNReal.ofReal β * volume (measureToPointBackwardNestedCylinder x₀ t₀ r p 0) →
      ∀ᵐ z ∂volume.restrict (measureToPointBackwardCylinder x₀ t₀ (3*r/4) p), k+a*M ≤ u z := by
  obtain ⟨β, hβ, hβ1, htest⟩ :=
    exists_backward_lower_iteration_on_backward_local n p hν hΛ a M _ha ha1 hM
  refine ⟨β, hβ, hβ1, ?_⟩
  intro A _ U hU x₀ t₀ r k hr hQ u G hu hfloor hsmall
  have hsub : measureToPointBackwardCylinder x₀ t₀ r p ⊆ measureToPointCylinder x₀ t₀ r p :=
    Set.prod_mono subset_rfl (Ioo_subset_Ioo_right (le_add_of_nonneg_right (Real.rpow_nonneg hr.le _)))
  exact htest A U hU x₀ t₀ r k hr ((closure_mono hsub).trans hQ) u G hu
    (ae_mono (Measure.restrict_mono hsub le_rfl) hfloor) hsmall

/-- The structural centered lower bound in the prototype geometry of `eq:weak-harnack`. -/


private theorem exists_centered_lower_iteration (n : ℕ) (p : PParabolic.Exponent)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (a M : ℝ) (ha : 0 < a) (ha1 : a < 1) (hM : 0 < M) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      ∀ (A : StructureOperator n) [IsPStructure p ν Λ A] (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ (x₀ : PParabolic.Space n) (t₀ r μ : ℝ), 0 < r →
      closure (measureToPointCylinder x₀ t₀ r p) ⊆ U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G →
      (∀ᵐ y ∂volume.restrict (measureToPointCylinder x₀ t₀ r p), μ ≤ u y) →
      volume {y | y ∈ measureToPointCylinder x₀ t₀ r p ∧ u y ≤ μ+M} ≤
        ENNReal.ofReal β * volume (measureToPointCylinder x₀ t₀ r p) →
      ∀ᵐ y ∂volume.restrict
        (measureToPointCylinder x₀ t₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointCenteredFactor p*r) p), μ+a*M ≤ u y := by
  obtain ⟨νb,hνb,hνb1,hback⟩ := exists_backward_lower_iteration n p hν hΛ a M ha ha1 hM
  let ν := (1/2:ℝ)^((n:ℝ)+p.val)*νb/2
  have hd : 0 < (n:ℝ)+p.val := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) p.pos
  have hρ0 : 0 < (1/2:ℝ)^((n:ℝ)+p.val) := Real.rpow_pos_of_pos (by norm_num) _
  have hρ1 : (1/2:ℝ)^((n:ℝ)+p.val) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hd
  have hν : 0 < ν := div_pos (mul_pos hρ0 hνb) (by norm_num)
  have hν1 : ν < 1 := by
    have h := mul_le_of_le_one_left hνb.le hρ1.le
    dsimp only [ν]
    linarith only [h,hνb1]
  refine ⟨ν,hν,hν1,?_⟩
  intro A _ U hU x₀ t₀ r μ hr hQ u G hu hfloor hsmall
  let R := r/2
  let τ := t₀+Real.rpow (3*r/8) p.val/2
  have hR : 0 < R := div_pos hr (by norm_num)
  have houter : closure (measureToPointCylinder x₀ τ R p) ⊆ measureToPointCylinder x₀ t₀ r p :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_shifted_outer_closure_subset p x₀ t₀ hr
  have houter' : measureToPointCylinder x₀ τ R p ⊆ measureToPointCylinder x₀ t₀ r p :=
    subset_closure.trans houter
  have hQsmall : closure (measureToPointCylinder x₀ τ R p) ⊆ U :=
    houter.trans (subset_closure.trans hQ)
  have hfloorSmall : ∀ᵐ y ∂volume.restrict (measureToPointCylinder x₀ τ R p), μ ≤ u y :=
    (Measure.absolutelyContinuous_of_le (Measure.restrict_mono_set volume houter')).ae_le hfloor
  have hrad0 : measureToPointBackwardRadius 0 = 1 := by norm_num [measureToPointBackwardRadius]
  have hlevel0 : measureToPointBackwardLevel μ M a 0 = μ+M := by
    dsimp only [measureToPointBackwardLevel]
    simp only [pow_zero,div_one]
    ring
  have hQ0 : measureToPointBackwardNestedCylinder x₀ τ R p 0 =
      measureToPointBackwardCylinder x₀ τ R p := by
    simp only [measureToPointBackwardNestedCylinder,measureToPointBackwardCylinder,hrad0,mul_one]
  have hlow : measureToPointBackwardLowSet x₀ τ R p u μ M a 0 ⊆
      {y | y ∈ measureToPointCylinder x₀ t₀ r p ∧ u y ≤ μ+M} := by
    intro y hy
    have hyQ : y ∈ measureToPointBackwardCylinder x₀ τ R p := by rw [← hQ0]; exact hy.1
    have hyCentered : y ∈ measureToPointCylinder x₀ τ R p :=
      ⟨hyQ.1,hyQ.2.1,hyQ.2.2.trans (lt_add_of_pos_right _ (Real.rpow_pos_of_pos hR _))⟩
    have hlevel := hy.2
    rw [hlevel0] at hlevel
    exact ⟨houter' hyCentered,hlevel.le⟩
  have hratio : volume (measureToPointBackwardCylinder x₀ τ R p) =
      ENNReal.ofReal ((1/2:ℝ)^((n:ℝ)+p.val)/2) * volume (measureToPointCylinder x₀ t₀ r p) := by
    have h := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_backward_centered_volume_ratio p x₀ t₀ τ hr (by norm_num : (0:ℝ)<1/2)
    simpa only [show r*(1/2:ℝ) = r/2 by ring,Real.rpow_eq_pow] using h
  have hmass : ENNReal.ofReal ν*volume (measureToPointCylinder x₀ t₀ r p) =
      ENNReal.ofReal νb*volume (measureToPointBackwardNestedCylinder x₀ τ R p 0) := by
    rw [hQ0,hratio,← mul_assoc,← ENNReal.ofReal_mul hνb.le]
    congr 1
    congr 1
    dsimp only [ν]
    ring
  have hsmallBack : volume (measureToPointBackwardLowSet x₀ τ R p u μ M a 0) ≤
      ENNReal.ofReal νb*volume (measureToPointBackwardNestedCylinder x₀ τ R p 0) :=
    (measure_mono hlow).trans (hsmall.trans_eq hmass)
  have h := hback A U hU x₀ τ R μ hR hQsmall u G hu hfloorSmall hsmallBack
  have hwidth : 3*R/4 = 3*r/8 := by dsimp only [R]; ring
  rw [hwidth] at h
  exact (Measure.absolutelyContinuous_of_le (Measure.restrict_mono_set volume
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_centered_inner_subset p x₀ t₀ hr))).ae_le h


/-! ## Identification of the full and backward representatives -/

open Wiener.LocalEnergy.Weak (symmetricBox_eq_measureToPointCylinder symmetricBox_subset_of_radii)

/-- Parabolic differentiation makes the relative measure of a strict lower sublevel small. -/
private theorem small_low_set_radius {n : ℕ}
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    {A : StructureOperator n} (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hRaw : PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G) (z : U)
    (R μ M ν : ℝ)
    (hR : 0 < R)
    (hK : IsCompact (closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R)))
    (hRU : closure (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R) ⊆ U)
    (hν : 0 < ν) (hgap : μ + M < u z.val)
    (hLeb : PParabolic.Regularity.Internal.LocalEnergy.Weak.IsParabolicLebesguePoint p u z.val) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧
      volume {y | y ∈ PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r ∧ u y ≤ μ+M} <
        ENNReal.ofReal ν * volume (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r) := by
  let δ := u z.val - (μ+M)
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hε : 0 < ν*δ := mul_pos hν hδ
  change Tendsto (fun r : ℝ =>
    (volume (PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r)).toReal⁻¹ *
      ∫ y in PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r, |u y-u z.val|)
    (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) at hLeb
  have hsmallAvg := hLeb.eventually (Iio_mem_nhds hε)
  have hradius := Ioo_mem_nhdsGT hR
  obtain ⟨r, hrpair⟩ := (hsmallAvg.and hradius).exists
  have hr : 0 < r := by simpa using hrpair.2.1
  have hrR : r < R := hrpair.2.2
  have havgsmall := hrpair.1
  let Q := PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val r
  let A := {y | u y ≤ μ+M}
  let V := (volume Q).toReal
  have hQvol : volume Q =
      ENNReal.ofReal ((2*r)^n * (2*Real.rpow r p.val)) := by
    dsimp only [Q]
    rw [symmetricBox_eq_measureToPointCylinder p z.val r]
    exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointCylinder_volume p z.val.1 z.val.2 hr.le
  have hQvolfin : volume Q < ⊤ := by
    rw [hQvol]
    exact ENNReal.ofReal_lt_top
  have hQvolpos : 0 < volume Q := by
    rw [hQvol]
    apply ENNReal.ofReal_pos.mpr
    exact mul_pos (pow_pos (mul_pos (by norm_num) hr) n)
      (mul_pos (by norm_num) (Real.rpow_pos_of_pos hr p.val))
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hQvolfin.ne
  have hQR : Q ⊆ PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox p z.val R := by
    intro y hy
    rcases hy with ⟨hx, ht⟩
    refine ⟨fun i => lt_of_lt_of_le (hx i) (le_of_lt hrR), ?_⟩
    exact lt_of_lt_of_le ht (Real.rpow_le_rpow hr.le hrR.le p.pos.le)
  have hqu : Q ⊆ U := fun y hy => hRU (subset_closure (hQR hy))
  have hIntOuter := (hRaw.1.rawEnergy.integrableOn_compact hU hK hRU).1
  have hIntQ : Integrable u (volume.restrict Q) :=
    hIntOuter.mono_set (hQR.trans subset_closure)
  have hIntDiff : Integrable (fun y => u y-u z.val) (volume.restrict Q) :=
    hIntQ.sub (integrable_const (u z.val))
  have hIntAbs : Integrable (fun y => |u y-u z.val|) (volume.restrict Q) := by
    simpa only [Real.norm_eq_abs] using hIntDiff.norm
  have hQopen : IsOpen Q := by
    dsimp only [Q]
    rw [PParabolic.Equation.Internal.LocalEnergy.Degenerate.symmetricParabolicBox_eq_ball_preimage p z.val r hr]
    exact Metric.isOpen_ball.preimage (PParabolic.Equation.Internal.LocalEnergy.Degenerate.parabolicHomeomorph p).continuous
  have hAnull : NullMeasurableSet A (volume.restrict Q) := by
    dsimp only [A]
    exact nullMeasurableSet_le hIntQ.aestronglyMeasurable.aemeasurable aemeasurable_const
  have hAvol :
      volume {y | y ∈ Q ∧ u y ≤ μ+M} = (volume.restrict Q) A := by
    rw [Measure.restrict_apply' hQopen.measurableSet]
    congr 1
    ext y
    simp [A, and_comm]
  have hVpos : 0 < V := by
    dsimp only [V]
    exact ENNReal.toReal_pos (ne_of_gt hQvolpos) hQvolfin.ne
  have hVeq : V = (volume Q).toReal := rfl
  have hsetLower :
      δ * ((volume.restrict Q) A).toReal ≤
        ∫ y in A, |u y-u z.val| ∂(volume.restrict Q) := by
    calc
      δ * ((volume.restrict Q) A).toReal =
          ∫ y in A, δ ∂(volume.restrict Q) := by
            rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ]
            ring
      _ ≤ ∫ y in A, |u y-u z.val| ∂(volume.restrict Q) := by
        apply setIntegral_mono_on₀ (integrable_const _) hIntAbs.integrableOn hAnull
        intro y hy
        change u y ≤ μ+M at hy
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (le_trans hy hgap.le))]
        dsimp only [δ]
        linarith
  have hsetLe :
      (∫ y in A, |u y-u z.val| ∂(volume.restrict Q)) ≤
        ∫ y, |u y-u z.val| ∂(volume.restrict Q) :=
    setIntegral_le_integral hIntAbs (Eventually.of_forall (fun _ => abs_nonneg _))
  have hlowSubset : {y | y ∈ Q ∧ u y ≤ μ+M} ⊆ Q := fun _ hy => hy.1
  have hlowfin : volume {y | y ∈ Q ∧ u y ≤ μ+M} ≠ ⊤ :=
    ne_top_of_le_ne_top hQvolfin.ne (measure_mono hlowSubset)
  have hsmall :
      volume {y | y ∈ Q ∧ u y ≤ μ+M} < ENNReal.ofReal ν * volume Q := by
    by_contra hnot
    have hmass : ENNReal.ofReal ν * volume Q ≤ volume {y | y ∈ Q ∧ u y ≤ μ+M} :=
      le_of_not_gt hnot
    have hmassReal := ENNReal.toReal_mono hlowfin hmass
    have hratio : ν * V ≤ ((volume.restrict Q) A).toReal := by
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hν.le, hVeq, ← hAvol]
        using hmassReal
    have hI : δ*(ν*V) ≤ ∫ y, |u y-u z.val| ∂(volume.restrict Q) := by
      calc
        δ*(ν*V) ≤ δ*((volume.restrict Q) A).toReal :=
          mul_le_mul_of_nonneg_left hratio hδ.le
        _ ≤ ∫ y in A, |u y-u z.val| ∂(volume.restrict Q) := hsetLower
        _ ≤ ∫ y, |u y-u z.val| ∂(volume.restrict Q) := hsetLe
    have hI' : (ν*δ)*V ≤ ∫ y, |u y-u z.val| ∂(volume.restrict Q) := by
      nlinarith [hI]
    have havgLower : ν*δ ≤ V⁻¹ * ∫ y, |u y-u z.val| ∂(volume.restrict Q) := by
      calc
        ν*δ ≤ (∫ y, |u y-u z.val| ∂(volume.restrict Q)) / V :=
          (le_div_iff₀ hVpos).2 hI'
        _ = V⁻¹ * ∫ y, |u y-u z.val| ∂(volume.restrict Q) := by ring
    have havgsmall' :
        V⁻¹ * ∫ y, |u y-u z.val| ∂(volume.restrict Q) < ν*δ := by
      simpa only [V, Q] using havgsmall
    exact (not_lt_of_ge havgLower) havgsmall'
  refine ⟨r, hr, hrR, ?_⟩
  simpa only [Q] using hsmall

private theorem symmetric_box_open (p : Exponent) (z : Space n × ℝ) {r : ℝ} (hr : 0 < r) :
    IsOpen (symmetricParabolicBox p z r) := by
  rw [symmetricParabolicBox_eq_ball_preimage p z r hr]
  exact Metric.isOpen_ball.preimage (parabolicHomeomorph p).continuous

private theorem centered_compact (p : Exponent) (z : Space n × ℝ)
    (s : Set (Space n × ℝ)) (hs : s ∈ 𝓝 z) :
    ∃ r : ℝ, 0 < r ∧ IsCompact (closure (symmetricParabolicBox p z r)) ∧
      closure (symmetricParabolicBox p z r) ⊆ s := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨r, hrsub, hr⟩ := ((symmetricParabolicBox_eventually_subset p z
    (Metric.ball z (ε / 2)) (Metric.ball_mem_nhds z (half_pos hε))).and self_mem_nhdsWithin).exists
  have hc : closure (symmetricParabolicBox p z r) ⊆ Metric.closedBall z (ε / 2) :=
    closure_minimal (hrsub.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
  exact ⟨r, hr, (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hc,
    hc.trans ((Metric.closedBall_subset_ball (half_lt_self hε)).trans hball)⟩

private theorem coefficient_locally_integrable {p : Exponent} {A : StructureOperator n}
    {U : Set (Space n × ℝ)} (hU : IsOpen U) {u : Space n × ℝ → ℝ}
    (hu : _root_.PParabolic.Coefficient.IsWeakSupersolution p A U u) : LocallyIntegrableOn u U volume := by
  obtain ⟨G, hG⟩ := hu
  intro z hz
  obtain ⟨D, a, b, hD, hcD, hab, hfit, hzQ⟩ := exists_point_interior_cylinder hU ⟨z, hz⟩
  have hQ : IsOpen (spaceTimeCylinder D a b) := hD.prod isOpen_Ioo
  have hE := hG.1.rawEnergy.2.2 D hD hcD a b hab hfit
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr (hcD.isBounded.subset subset_closure).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
    inferInstanceAs (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  refine ⟨spaceTimeCylinder D a b, nhdsWithin_le_nhds (hQ.mem_nhds hzQ), ?_⟩
  rw [IntegrableOn, ← show Equation.LocalEnergy.Weak.cylinderMeasure D a b =
    volume.restrict (spaceTimeCylinder D a b) from Measure.prod_restrict _ _]
  exact hE.value_memLp.integrable p.q_one_lt.le

/-- At a parabolic Lebesgue point, the centered lower iteration rules out a strict drop
from the weak value to the full essential lower envelope. -/
private theorem full_via_iteration (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n)
    [hA : IsPStructure p ν Λ A] (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (u : Space n × ℝ → ℝ) (hu : _root_.PParabolic.Coefficient.IsWeakSupersolution p A U u)
    (hb : ∀ z ∈ U, ∃ (s : Set (Space n × ℝ)) (m : ℝ),
      s ∈ 𝓝 z ∧ ∀ᵐ y ∂volume.restrict (U ∩ s), m ≤ u y) :
    LowerSemicontinuous (essLiminf U u) ∧ ∀ᵐ z ∂volume.restrict U, ∀ hz : z ∈ U,
      essLiminf U u ⟨z,hz⟩ = (u z : EReal) := by
  have hLeb := ae_parabolic_lebesgue_point p U hU u (coefficient_locally_integrable hU hu)
  obtain ⟨G, hu⟩ := hu
  refine ⟨full_lowerSemicontinuous U u, ?_⟩
  filter_upwards [hLeb, full_le_ae U u] with z hLeb hz hzU
  refine le_antisymm (hz hzU) ?_
  by_contra! hstrict
  obtain ⟨k, hk, hku⟩ := EReal.exists_between_coe_real hstrict
  obtain ⟨s, m, hs, hfloor⟩ := hb z hzU
  let μ := min m (k - 1)
  have hμk : μ < k := (min_le_right _ _).trans_lt (sub_lt_self _ zero_lt_one)
  let M := k - μ
  have hM : 0 < M := sub_pos.mpr hμk
  obtain ⟨k', hk', hkk'⟩ := EReal.exists_between_coe_real hk
  let a := (max μ k' + k) / 2
  have haμ : μ < a := by
    have hh := max_lt hμk (EReal.coe_lt_coe_iff.mp hkk')
    dsimp only [a]
    linarith only [hh, le_max_left μ k']
  have hak : a < k := by
    have hh := max_lt hμk (EReal.coe_lt_coe_iff.mp hkk')
    dsimp only [a]
    linarith only [hh]
  have hka : k' < a := by
    have hh := max_lt hμk (EReal.coe_lt_coe_iff.mp hkk')
    dsimp only [a]
    linarith only [hh, le_max_right μ k']
  let θ := (a - μ) / M
  have hθ : 0 < θ := div_pos (sub_pos.mpr haμ) hM
  have hθ1 : θ < 1 := (div_lt_one hM).mpr (sub_lt_sub_right hak _)
  have hlev : μ + θ * M = a := by rw [div_mul_cancel₀ _ hM.ne']; ring
  obtain ⟨β, hβ, _, hiteration⟩ :=
    exists_centered_lower_iteration n p hA.ν_pos hA.Λ_pos θ M hθ hθ1 hM
  obtain ⟨R, hR, hcompact, hfit⟩ := centered_compact p z (U ∩ s)
    (inter_mem (hU.mem_nhds hzU) hs)
  have hgap : μ + M < u z := by
    have hh := EReal.coe_lt_coe_iff.mp hku
    dsimp only [M]
    linarith only [hh]
  obtain ⟨r, hr, hrR, hsmall⟩ := small_low_set_radius p U hU u G hu ⟨z,hzU⟩ R μ M β
    hR hcompact (hfit.trans inter_subset_left) hβ hgap hLeb
  have hbox := symmetricBox_eq_measureToPointCylinder p z r
  have hsub := symmetricBox_subset_of_radii p z hr.le hrR.le
  have hfit' : closure (measureToPointCylinder z.1 z.2 r p) ⊆ U := by
    rw [← hbox]
    exact (closure_mono hsub).trans (hfit.trans inter_subset_left)
  have hfloor' : ∀ᵐ y ∂volume.restrict (measureToPointCylinder z.1 z.2 r p), μ ≤ u y := by
    rw [← hbox]
    filter_upwards [ae_mono (Measure.restrict_mono
      (hsub.trans (subset_closure.trans hfit)) le_rfl) hfloor] with y hy
    exact (min_le_left _ _).trans hy
  have hpnt := hiteration A U hU z.1 z.2 r μ hr hfit' u G hu hfloor'
    (by simpa only [← hbox] using hsmall.le)
  let ρ := measureToPointCenteredFactor p * r
  have hρ : 0 < ρ := by
    exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)) hr
  have hρr : ρ ≤ r := by
    apply mul_le_of_le_one_left hr.le
    unfold measureToPointCenteredFactor
    exact (mul_le_of_le_one_right (by norm_num) (Real.rpow_le_one_of_one_le_of_nonpos
      (by norm_num) (div_nonpos_of_nonpos_of_nonneg (by norm_num) p.pos.le))).trans (by norm_num)
  let Q := symmetricParabolicBox p z ρ
  have hQopen : IsOpen Q := symmetric_box_open p z hρ
  have hzQ : z ∈ Q := by
    exact ⟨fun i => by simpa using hρ, by simpa using Real.rpow_pos_of_pos hρ p.val⟩
  have hQU : Q ⊆ U := (symmetricBox_subset_of_radii p z hρ.le hρr).trans
    (hsub.trans (subset_closure.trans (hfit.trans inter_subset_left)))
  rw [← symmetricBox_eq_measureToPointCylinder p z ρ, hlev] at hpnt
  have hcanon := Analysis.Internal.LocalEnergy.Singular.Lower.le_canonicalLower_of_ae_nhds
    U u ⟨z,hzU⟩ a Q (hQopen.mem_nhds hzQ)
    (by rwa [Measure.restrict_restrict hQopen.measurableSet, inter_eq_left.mpr hQU])
  exact (not_lt_of_ge hcanon) (hk'.trans (EReal.coe_lt_coe_iff.mpr hka))

open Regularity.Internal.LocalEnergy.Degenerate
  (measureToPointBackwardCube measureToPointBackwardCylinder measureToPointBackwardLowSet
    measureToPointBackwardNestedCylinder measureToPointBackwardRadius measureToPointBackwardLevel
    measureToPointBackwardCube_volume measureToPointBackwardCylinder_volume
    measureToPointBackwardCube_open_compact)

private theorem full_le_past (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ) (z : U) :
    essLiminf U u z ≤ pastEssLiminf U u z := by
  refine iSup_le fun s => iSup_le fun hs => ?_
  exact (essInf_antitone_measure
    (Measure.restrict_mono inter_subset_left le_rfl).absolutelyContinuous).trans
    (le_iSup_of_le s (le_iSup_of_le hs le_rfl))

/-- The past iteration with a slightly later time top gives the opposite inequality. -/
private theorem backward_via_iteration (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n)
    [hA : IsPStructure p ν Λ A] (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (u : Space n × ℝ → ℝ) (hu : _root_.PParabolic.Coefficient.IsWeakSupersolution p A U u)
    (hb : ∀ z ∈ U, ∃ (s : Set (Space n × ℝ)) (m : ℝ),
      s ∈ 𝓝 z ∧ ∀ᵐ y ∂volume.restrict (U ∩ s), m ≤ u y)
    (z : U) : essLiminf U u z = pastEssLiminf U u z := by
  refine le_antisymm (full_le_past U u z) (le_of_forall_lt fun b hb' => ?_)
  obtain ⟨k, hbk, hk⟩ := EReal.exists_between_coe_real hb'
  obtain ⟨k', hbk', hk'⟩ := EReal.exists_between_coe_real hbk
  obtain ⟨s, m, hs, hfloor⟩ := hb z z.property
  obtain ⟨S, hS⟩ := lt_iSup_iff.mp hk
  obtain ⟨hS, hess⟩ := lt_iSup_iff.mp hS
  let Past := {y : Space n × ℝ | y.2 < z.val.2}
  let μ := min m (k - 1)
  have hμk := (min_le_right m (k - 1)).trans_lt (sub_lt_self k zero_lt_one)
  let M := k - μ
  have hM : 0 < M := sub_pos.mpr hμk
  let a := (max μ k' + k) / 2
  have hmax : max μ k' < k := max_lt hμk (EReal.coe_lt_coe_iff.mp hk')
  have haμ : μ < a := by dsimp only [a]; linarith only [hmax, le_max_left μ k']
  have hak : a < k := by dsimp only [a]; linarith only [hmax]
  have hka : k' < a := by dsimp only [a]; linarith only [hmax, le_max_right μ k']
  let θ := (a - μ) / M
  have hθ : 0 < θ := div_pos (sub_pos.mpr haμ) hM
  have hθ1 : θ < 1 := (div_lt_one hM).mpr (sub_lt_sub_right hak _)
  have hlev : μ + θ * M = a := by rw [div_mul_cancel₀ _ hM.ne']; ring
  have hklev : measureToPointBackwardLevel μ M θ 0 = k := by
    dsimp only [measureToPointBackwardLevel, M]
    simp only [pow_zero, div_one]
    ring
  obtain ⟨β, hβ, _, hiteration⟩ :=
    exists_backward_lower_iteration n p hA.ν_pos hA.Λ_pos θ M hθ hθ1 hM
  let z₀ := z.val
  obtain ⟨R, hR, _, hfit⟩ := centered_compact p z₀ ((U ∩ s) ∩ S)
    (inter_mem (inter_mem (hU.mem_nhds z.property) hs) hS)
  let B := symmetricParabolicBox p z₀ R
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hrR : r < R := half_lt_self hR
  have hpow : r ^ p.val < R ^ p.val := Real.rpow_lt_rpow hr.le hrR p.pos
  have hrp : 0 < r ^ p.val := Real.rpow_pos_of_pos hr _
  have hsmallr : 0 < 3 * r / 4 := by positivity
  let τ := min ((R ^ p.val - r ^ p.val) / 2)
    (min ((3 * r / 4) ^ p.val / 2) (β * r ^ p.val / 2))
  have hτ : 0 < τ := lt_min (half_pos (sub_pos.mpr hpow))
    (lt_min (half_pos (Real.rpow_pos_of_pos hsmallr _)) (half_pos (mul_pos hβ hrp)))
  have hτouter : τ + r ^ p.val < R ^ p.val := by
    have hh : τ ≤ (R ^ p.val - r ^ p.val) / 2 := min_le_left _ _
    linarith only [hh, hpow]
  have hτinner : τ < (3 * r / 4) ^ p.val :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt
      (half_lt_self (Real.rpow_pos_of_pos hsmallr _))
  have hτmeasure : τ ≤ β * r ^ p.val :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (half_le_self (mul_nonneg hβ.le hrp.le))
  let t := z₀.2 + τ
  let Q := measureToPointCylinder z₀.1 t r p
  let I := measureToPointBackwardCylinder z₀.1 t r p
  have hIB : I ⊆ Q := Set.prod_mono subset_rfl
    (Ioo_subset_Ioo_right (le_add_of_nonneg_right hrp.le))
  have hQB : Q ⊆ B := by
    rintro y ⟨hyx, hyt⟩
    refine ⟨fun i => (hyx i).trans hrR, abs_lt.mpr ⟨?_, ?_⟩⟩
    · have h := hyt.1
      change z₀.2 + τ - r ^ p.val < y.2 at h
      linarith only [h, hpow, hτ]
    · have h := hyt.2
      change y.2 < z₀.2 + τ + r ^ p.val at h
      linarith only [h, hτouter]
  have hBsub : B ⊆ (U ∩ s) ∩ S := subset_closure.trans hfit
  have hBU : B ⊆ U := hBsub.trans (inter_subset_left.trans inter_subset_left)
  have hclosure : closure Q ⊆ U :=
    (closure_mono hQB).trans (hfit.trans (inter_subset_left.trans inter_subset_left))
  have hfloorQ : ∀ᵐ y ∂volume.restrict Q, μ ≤ u y := by
    filter_upwards [ae_mono (Measure.restrict_mono
      (hQB.trans (hBsub.trans inter_subset_left)) le_rfl) hfloor] with y hy
    exact (min_le_left _ _).trans hy
  have hBopen := symmetric_box_open p z₀ hR
  have hPastOpen : IsOpen Past := isOpen_lt continuous_snd continuous_const
  have hpass : ∀ᵐ y ∂volume.restrict (B ∩ Past), (k : EReal) < (u y : EReal) := by
    have hsub : B ∩ Past ⊆ S ∩ Past := fun y hy => ⟨(hBsub hy.1).2, hy.2⟩
    have hrestrict : (volume.restrict U).restrict (B ∩ Past) = volume.restrict (B ∩ Past) :=
      Measure.restrict_restrict_of_subset (inter_subset_left.trans hBU)
    rw [← hrestrict]
    exact ae_mono (Measure.restrict_mono hsub le_rfl) (ae_lt_of_lt_essInf hess)
  have hnull : volume ({y | u y < k} ∩ (B ∩ Past)) = 0 := by
    rw [← Measure.restrict_apply' (hBopen.inter hPastOpen).measurableSet]
    have hae : ∀ᵐ y ∂volume.restrict (B ∩ Past), k ≤ u y :=
      hpass.mono fun _ hy => (EReal.coe_lt_coe_iff.mp hy).le
    simpa only [not_le] using ae_iff.mp hae
  have hI0 : measureToPointBackwardNestedCylinder z₀.1 t r p 0 = I := by
    simp only [I, measureToPointBackwardNestedCylinder, measureToPointBackwardCylinder,
      show measureToPointBackwardRadius 0 = 1 by norm_num [measureToPointBackwardRadius], mul_one]
  let X := measureToPointBackwardCube z₀.1 r ×ˢ Ico z₀.2 t
  have hlow : {y | y ∈ I ∧ u y < k} ⊆ ({y | u y < k} ∩ (B ∩ Past)) ∪ X := by
    rintro y ⟨hy, hky⟩
    by_cases h : y ∈ Past
    · exact Or.inl ⟨hky, hQB (hIB hy), h⟩
    · exact Or.inr ⟨hy.1, le_of_not_gt h, hy.2.2⟩
  have hXvol : volume X = ENNReal.ofReal ((2 * r)^n * τ) := by
    change ((volume : Measure (Space n)).prod (volume : Measure ℝ))
      (measureToPointBackwardCube z₀.1 r ×ˢ Ico z₀.2 t) = _
    rw [Measure.prod_prod, measureToPointBackwardCube_volume _ hr.le, Real.volume_Ico,
      show t - z₀.2 = τ by dsimp only [t]; ring, ← ENNReal.ofReal_mul (by positivity)]
  have hsmall : volume (measureToPointBackwardLowSet z₀.1 t r p u μ M θ 0) ≤
      ENNReal.ofReal β * volume (measureToPointBackwardNestedCylinder z₀.1 t r p 0) := by
    unfold measureToPointBackwardLowSet
    rw [hI0, hklev]
    refine (measure_mono hlow).trans ((measure_union_le _ _).trans ?_)
    rw [hnull, zero_add, hXvol, measureToPointBackwardCylinder_volume p z₀.1 t hr.le,
      ← ENNReal.ofReal_mul hβ.le]
    apply ENNReal.ofReal_le_ofReal
    calc
      (2 * r)^n * τ ≤ (2 * r)^n * (β * r^p.val) :=
        mul_le_mul_of_nonneg_left hτmeasure (by positivity)
      _ = _ := by change (2*r)^n * (β * r^p.val) = β * ((2*r)^n * r^p.val); ring
  obtain ⟨G, hu⟩ := hu
  have hafter := hiteration A U hU z₀.1 t r μ hr hclosure u G hu hfloorQ hsmall
  rw [hlev] at hafter
  let W := measureToPointBackwardCylinder z₀.1 t (3*r/4) p
  have hWopen : IsOpen W := (measureToPointBackwardCube_open_compact z₀.1 hsmallr).1.prod isOpen_Ioo
  have hzW : z₀ ∈ W := by
    refine ⟨fun i => by simpa using hsmallr, ?_, ?_⟩
    · change z₀.2 + τ - (3*r/4)^p.val < z₀.2
      linarith only [hτinner]
    · change z₀.2 < z₀.2 + τ
      exact lt_add_of_pos_right _ hτ
  have hWsub : W ⊆ Q := by
    have hsr : 3*r/4 < r := by linarith only [hr]
    have hpow := Real.rpow_lt_rpow hsmallr.le hsr p.pos
    rintro y ⟨hyx, hyt⟩
    exact ⟨fun i => (hyx i).trans hsr, (sub_lt_sub_left hpow _).trans hyt.1,
      hyt.2.trans (lt_add_of_pos_right _ hrp)⟩
  have hcanon := Analysis.Internal.LocalEnergy.Singular.Lower.le_canonicalLower_of_ae_nhds
    U u z a W (hWopen.mem_nhds hzW)
    (by rwa [Measure.restrict_restrict hWopen.measurableSet,
      inter_eq_left.mpr (hWsub.trans (hQB.trans hBU))])
  exact (hbk'.trans (EReal.coe_lt_coe_iff.mpr hka)).trans_le hcanon

private theorem local_essential_floor {U : Set (Space n × ℝ)} (hU : IsOpen U)
    {u : Space n × ℝ → ℝ} (hb : locallyBoundedValues U u) :
    ∀ z ∈ U, ∃ (s : Set (Space n × ℝ)) (m : ℝ),
      s ∈ 𝓝 z ∧ ∀ᵐ y ∂volume.restrict (U ∩ s), m ≤ u y := by
  intro z hz
  obtain ⟨M, hM⟩ := hb z hz
  rw [hU.nhdsWithin_eq hz] at hM
  obtain ⟨s, hsM, hs, hzs⟩ := mem_nhds_iff.mp hM
  exact ⟨s, -M, hs.mem_nhds hzs,
    (ae_restrict_mem (hU.inter hs).measurableSet).mono fun _ hy => (abs_le.mp (hsM hy.2)).1⟩

-- The same iteration works under the local lower bound for all project exponents.
set_option linter.unusedVariables false in
/-- Kuusi's full essential lower representative with a local essential lower bound. -/
theorem kuusiCanonicalFull (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n)
    [IsPStructure p ν Λ A] (hp : 2 * (n : ℝ) / (n + 2) < p.val)
    (U : Set (Space n × ℝ)) (hU : IsOpen U) (u : Space n × ℝ → ℝ)
    (hu : Coefficient.IsWeakSupersolution p A U u)
    (hb : ∀ z ∈ U, ∃ (s : Set (Space n × ℝ)) (m : ℝ), s ∈ 𝓝 z ∧
      ∀ᵐ y ∂volume.restrict (U ∩ s), m ≤ u y) :
    LowerSemicontinuous (essLiminf U u) ∧ ∀ᵐ z ∂volume.restrict U, ∀ hz : z ∈ U,
      essLiminf U u ⟨z,hz⟩ = (u z : EReal) :=
  full_via_iteration p ν Λ A U hU u hu hb

/-- Liao's full essential lower representative for locally bounded supersolutions. -/
theorem liaoCanonicalFull (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n)
    [IsPStructure p ν Λ A] (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (u : Space n × ℝ → ℝ) (hb : locallyBoundedValues U u)
    (hu : Coefficient.IsWeakSupersolution p A U u) :
    LowerSemicontinuous (essLiminf U u) ∧ ∀ᵐ z ∂volume.restrict U, ∀ hz : z ∈ U,
      essLiminf U u ⟨z,hz⟩ = (u z : EReal) :=
  full_via_iteration p ν Λ A U hU u hu (local_essential_floor hU hb)

/-- Liao's backward identity for the essential lower representative. -/
theorem liaoCanonicalBackward (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n)
    [IsPStructure p ν Λ A] (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (u : Space n × ℝ → ℝ) (hb : locallyBoundedValues U u)
    (hu : Coefficient.IsWeakSupersolution p A U u) :
    ∀ z : U, essLiminf U u z = pastEssLiminf U u z :=
  backward_via_iteration p ν Λ A U hU u hu (local_essential_floor hU hb)

/-- The full essential lower representative of a locally bounded weak supersolution. -/
theorem canonicalFull (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n)
    [IsPStructure p ν Λ A] (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (u : Space n × ℝ → ℝ) (hb : locallyBoundedValues U u)
    (hu : Coefficient.IsWeakSupersolution p A U u) :
    LowerSemicontinuous (essLiminf U u) ∧ ∀ᵐ z ∂volume.restrict U, ∀ hz : z ∈ U,
      essLiminf U u ⟨z, hz⟩ = (u z : EReal) :=
  liaoCanonicalFull p ν Λ A U hU u hb hu

/-- The full essential lower representative in the Wiener range, by Kuusi's theorem. -/
theorem canonicalFullWiener (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (U : Set (Space n × ℝ))
    (hU : IsOpen U) (u : Space n × ℝ → ℝ) (hb : locallyBoundedValues U u)
    (hu : Coefficient.IsWeakSupersolution p A U u) :
    LowerSemicontinuous (essLiminf U u) ∧ ∀ᵐ z ∂volume.restrict U, ∀ hz : z ∈ U,
      essLiminf U u ⟨z, hz⟩ = (u z : EReal) :=
  kuusiCanonicalFull p ν Λ A (hp.isEnergyExponent hn p) U hU u hu (local_essential_floor hU hb)

private theorem weak_supersolution_to_comparison (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (U : Set (Space n × ℝ)) (hU : IsOpen U) (u : Space n × ℝ → ℝ)
    (hb : locallyBoundedValues U u) (hu : Coefficient.IsWeakSupersolution p A U u) :
    Coefficient.IsSuperparabolic p A U (fun z =>
      @dite EReal (z ∈ U) (Classical.propDecidable _)
        (fun hz => essLiminf U u ⟨z, hz⟩) (fun _ => 0)) := by
  let w : Space n × ℝ → EReal := fun z =>
    @dite EReal (z ∈ U) (Classical.propDecidable _)
      (fun hz => essLiminf U u ⟨z, hz⟩) (fun _ => 0)
  change Coefficient.IsSuperparabolic p A U w
  have hw (z : U) : w z.val = essLiminf U u z := dif_pos z.property
  obtain ⟨hlsc, hae⟩ := canonicalFullWiener hn p hp ν Λ ν₁ A U hU u hb hu
  refine ⟨hU, lowerSemicontinuous_restrict_iff.mp ?_, ?_, ?_, ?_⟩
  · change LowerSemicontinuous (fun z : U => w z.val)
    rw [funext hw]
    exact hlsc
  · intro z hz
    obtain ⟨s, m, hs, hm⟩ := local_essential_floor hU hb z hz
    have hlow := Analysis.Internal.LocalEnergy.Singular.Lower.le_canonicalLower_of_ae_nhds
      U u ⟨z, hz⟩ m s hs (by rwa [Measure.restrict_restrict' hU.measurableSet, inter_comm])
    rw [hw ⟨z, hz⟩]
    exact ne_of_gt ((EReal.bot_lt_coe m).trans_le hlow)
  · have hsupport : U ⊆ (volume.restrict U).support := by
      simpa only [hU.interior_eq, Measure.support_eq_univ, inter_univ] using
        (Measure.interior_inter_support (μ := (volume : Measure (Space n × ℝ))) (s := U))
    refine hsupport.trans (Measure.support_subset_of_isClosed isClosed_closure ?_)
    filter_upwards [hae, ae_restrict_mem hU.measurableSet] with z hz hzU
    apply subset_closure
    refine ⟨hzU, ?_⟩
    rw [hw ⟨z, hzU⟩, hz hzU]
    exact EReal.coe_ne_top _
  · intro a b s t hab hst hbox q hq hpar hbd z hz
    have horder := structuralWeakBoxComparison hn p hp ν Λ ν₁ A U hU u hb hu
      a b s t hab hst hbox q hpar hq (fun y hy hyU => by
        rw [← hw ⟨y, hyU⟩]
        exact hbd y hy)
    have hQopen : IsOpen (comparisonBox a b s t) :=
      (Equation.Internal.Comparison.spatialBox_isOpen a b).prod isOpen_Ioo
    have hQU : comparisonBox a b s t ⊆ U := subset_closure.trans hbox
    have hnhds := hQopen.mem_nhds hz
    have hqAt := (hq z (subset_closure hz)).continuousAt
      (mem_of_superset hnhds subset_closure)
    rw [hw ⟨z, hQU hz⟩]
    exact Analysis.LocalEnergy.Singular.Lower.continuous_lower_le_essLiminf U u q
      ⟨z, hQU hz⟩ (comparisonBox a b s t) hnhds hqAt
      (by rwa [Measure.restrict_restrict_of_subset hQU])

/-- The full essential lower and upper representatives satisfy same-field box comparison. -/
theorem weakToComparison (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (U : Set (Space n × ℝ))
    (hU : IsOpen U) (u : (Space n × ℝ) → ℝ) (hb : locallyBoundedValues U u) :
    (Coefficient.IsWeakSupersolution p A U u →
      Coefficient.IsSuperparabolic p A U (fun z =>
        @dite EReal (z ∈ U) (Classical.propDecidable _)
          (fun hz => essLiminf U u ⟨z, hz⟩) (fun _ => 0))) ∧
    (Coefficient.IsWeakSubsolution p A U u →
      Coefficient.IsSubparabolic p A U (fun z =>
        @dite EReal (z ∈ U) (Classical.propDecidable _)
          (fun hz => -essLiminf U (fun y => -u y) ⟨z, hz⟩) (fun _ => 0))) := by
  refine ⟨weak_supersolution_to_comparison hn p hp ν Λ ν₁ A U hU u hb, ?_⟩
  intro hu
  have hbNeg : locallyBoundedValues U (fun y => -u y) := fun z hz => by
    simpa only [abs_neg] using hb z hz
  have huNeg : Coefficient.IsWeakSupersolution p A U (fun y => -u y) := by
    simpa only [zero_sub, neg_zero] using hu.const_sub (ν := ν) (Λ := Λ) 0
  change Coefficient.IsSuperparabolic p A U (fun z => -(@dite EReal (z ∈ U)
    (Classical.propDecidable _) (fun hz => -essLiminf U (fun y => -u y) ⟨z, hz⟩) (fun _ => 0)))
  have hreflect (z : Space n × ℝ) :
      -(@dite EReal (z ∈ U) (Classical.propDecidable _)
        (fun hz => -essLiminf U (fun y => -u y) ⟨z, hz⟩) (fun _ => 0)) =
      @dite EReal (z ∈ U) (Classical.propDecidable _)
        (fun hz => essLiminf U (fun y => -u y) ⟨z, hz⟩) (fun _ => 0) := by
    by_cases hz : z ∈ U
    · rw [dif_pos hz, dif_pos hz, neg_neg]
    · rw [dif_neg hz, dif_neg hz, neg_zero]
  simpa only [hreflect] using
    weak_supersolution_to_comparison hn p hp ν Λ ν₁ A U hU _ hbNeg huNeg

private theorem superparabolic_add_const_local {p : Exponent} {A : StructureOperator n}
    {U : Set (Space n × ℝ)} {v : Space n × ℝ → EReal}
    (hv : Coefficient.IsSuperparabolic p A U v) (c : ℝ) :
    Coefficient.IsSuperparabolic p A U (fun z => v z + (c : EReal)) := by
  have hcBot := EReal.coe_ne_bot c
  have hcTop := EReal.coe_ne_top c
  refine ⟨hv.1, ?_, ?_, ?_, ?_⟩
  · exact hv.2.1.add' lowerSemicontinuousOn_const fun _ _ =>
      EReal.continuousAt_add (Or.inr hcBot) (Or.inr hcTop)
  · intro z hz
    exact EReal.add_ne_bot_iff.mpr ⟨hv.2.2.1 z hz, hcBot⟩
  · refine hv.2.2.2.1.trans (closure_mono ?_)
    rintro z ⟨hz, hfinite⟩
    refine ⟨hz, ?_⟩
    intro heq
    apply hfinite
    apply top_le_iff.mp
    have ht : (⊤ : EReal) + (c : EReal) ≤ v z + (c : EReal) :=
      le_of_eq ((EReal.top_add_coe c).trans heq.symm)
    exact (EReal.addLECancellable_coe c).add_le_add_iff_right.mp ht
  · intro a b s t hab hst hbox q hq hpar hbd z hz
    have hq' := hq.sub (continuousOn_const (c := c))
    have hpar' : Coefficient.IsParabolic p A (comparisonBox a b s t) (fun y => q y - c) :=
      ⟨hq'.mono subset_closure, by
        simpa only [sub_eq_add_neg] using hpar.2.add_const (-c)⟩
    have hle (y) : ((q y - c : ℝ) : EReal) ≤ v y ↔ (q y : EReal) ≤ v y + (c : EReal) := by
      rw [EReal.coe_sub]
      exact EReal.sub_le_iff_le_add (Or.inl hcBot) (Or.inl hcTop)
    exact (hle z).mp (hv.2.2.2.2 a b s t hab hst hbox _ hq' hpar'
      (fun y hy => (hle y).mpr (hbd y hy)) z hz)

/-- Adding a real constant preserves coefficient superparabolicity. -/
theorem _root_.PParabolic.Coefficient.Internal.superparabolic_add_const
    {p : Exponent} {A : StructureOperator n} {U : Set (Space n × ℝ)} {v : Space n × ℝ → EReal}
    (hv : Coefficient.IsSuperparabolic p A U v) (c : ℝ) :
    Coefficient.IsSuperparabolic p A U (fun z => v z + (c : EReal)) :=
  superparabolic_add_const_local hv c

private theorem superparabolic_add_const_iff {p : Exponent} {A : StructureOperator n}
    {U : Set (Space n × ℝ)} (v : Space n × ℝ → EReal) (c : ℝ) :
    Coefficient.IsSuperparabolic p A U v ↔
      Coefficient.IsSuperparabolic p A U (fun z => v z + (c : EReal)) := by
  refine ⟨fun h => superparabolic_add_const_local h c, fun h => ?_⟩
  simpa only [EReal.coe_neg, ← sub_eq_add_neg, EReal.add_sub_cancel_right] using
    superparabolic_add_const_local h (-c)

-- Openness is already carried by both the weak and comparison predicates.
set_option linter.unusedVariables false in
/-- Adding a real constant preserves the weak equation and the two comparison classes. -/
theorem constantShift (p : Exponent) (A : StructureOperator n) (U : Set (Space n × ℝ))
    (hU : IsOpen U) (u : Space n × ℝ → ℝ) (v : Space n × ℝ → EReal) (c : ℝ) :
    (Coefficient.IsWeakSupersolution p A U u ↔
      Coefficient.IsWeakSupersolution p A U (fun z => u z + c)) ∧
    (Coefficient.IsWeakSubsolution p A U u ↔
      Coefficient.IsWeakSubsolution p A U (fun z => u z + c)) ∧
    (Coefficient.IsWeakSolution p A U u ↔
      Coefficient.IsWeakSolution p A U (fun z => u z + c)) ∧
    (Coefficient.IsSuperparabolic p A U v ↔
      Coefficient.IsSuperparabolic p A U (fun z => v z + (c : EReal))) ∧
    (Coefficient.IsSubparabolic p A U v ↔
      Coefficient.IsSubparabolic p A U (fun z => v z + (c : EReal))) := by
  refine ⟨⟨fun h => h.add_const c, fun h => ?_⟩, ⟨fun h => h.add_const c, fun h => ?_⟩,
    ⟨fun h => h.add_const c, fun h => ?_⟩, superparabolic_add_const_iff v c, ?_⟩
  · simpa only [add_neg_cancel_right] using h.add_const (-c)
  · simpa only [add_neg_cancel_right] using h.add_const (-c)
  · simpa only [add_neg_cancel_right] using h.add_const (-c)
  · change Coefficient.IsSuperparabolic p A U (fun z => -v z) ↔
      Coefficient.IsSuperparabolic p A U (fun z => -(v z + (c : EReal)))
    have hneg (z : Space n × ℝ) : -(v z + (c : EReal)) = -v z + ((-c : ℝ) : EReal) := by
      rw [EReal.neg_add (Or.inr (EReal.coe_ne_top c)) (Or.inr (EReal.coe_ne_bot c)),
        sub_eq_add_neg, EReal.coe_neg]
    simpa only [hneg] using
      (superparabolic_add_const_iff (p := p) (A := A) (U := U) (fun z => -v z) (-c))

-- The test identity uses integrability, and the predicates already carry openness.
set_option linter.unusedVariables false in
/-- Height reflection negates signed weak tests and interchanges the comparison classes. -/
theorem constantReflection (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n)
    [IsPStructure p ν Λ A] (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (v : Space n × ℝ → EReal) (H : ℝ) :
    (HasIntegrableTests A U u G → ∀ φ : Analysis.smoothTestSubmodule U,
      (∫ z in U, weakIntegrand A (fun y => H - u y) (-G) φ z) =
        -(∫ z in U, weakIntegrand A u G φ z)) ∧
    (Coefficient.IsWeakSupersolution p A U u ↔
      Coefficient.IsWeakSubsolution p A U (fun z => H - u z)) ∧
    (Coefficient.IsWeakSolution p A U u ↔
      Coefficient.IsWeakSolution p A U (fun z => H - u z)) ∧
    (Coefficient.IsSuperparabolic p A U v ↔
      Coefficient.IsSubparabolic p A U (fun z => (H : EReal) - v z)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h φ
    have hneg (ψ : Analysis.smoothTestSubmodule U) :=
      weakIntegrand_neg (p := p) (ν := ν) (Λ := Λ) (A := A) (U := U) (u := u) (G := G) ψ.val
    have hi : HasIntegrableTests A U (-u) (-G) :=
      fun ψ => (h ψ).neg.congr (hneg ψ).symm
    calc
      (∫ z in U, weakIntegrand A (fun y => H - u y) (-G) φ z) =
          ∫ z in U, weakIntegrand A (-u) (-G) φ z := by
        simpa only [Pi.neg_apply, sub_eq_add_neg, add_comm H] using
          integral_weakIntegrand_add_const hi φ H
      _ = -(∫ z in U, weakIntegrand A u G φ z) := by
        rw [integral_congr_ae (hneg φ)]
        simp only [Pi.neg_apply, integral_neg]
  · constructor
    · intro h
      simpa only [neg_zero] using h.const_sub (ν := ν) (Λ := Λ) H
    · intro h
      simpa only [neg_zero, sub_sub_cancel] using h.const_sub (ν := ν) (Λ := Λ) H
  · constructor
    · intro h
      simpa only [neg_zero] using h.const_sub (ν := ν) (Λ := Λ) H
    · intro h
      simpa only [neg_zero, sub_sub_cancel] using h.const_sub (ν := ν) (Λ := Λ) H
  · change Coefficient.IsSuperparabolic p A U v ↔
      Coefficient.IsSuperparabolic p A U (fun z => -((H : EReal) - v z))
    have hreflect (z : Space n × ℝ) : -((H : EReal) - v z) = v z + ((-H : ℝ) : EReal) := by
      rw [EReal.neg_sub (Or.inl (EReal.coe_ne_bot H)) (Or.inl (EReal.coe_ne_top H)),
        EReal.coe_neg, add_comm]
    simpa only [hreflect] using
      (superparabolic_add_const_iff (p := p) (A := A) (U := U) v (-H))

/-- Real constants are parabolic and satisfy both comparison properties in the Wiener range. -/
theorem realConstants (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (U : Set (Space n × ℝ))
    (hU : IsOpen U) (c : ℝ) :
    Coefficient.IsParabolic p A U (fun _ => c) ∧
    Coefficient.IsSuperparabolic p A U (fun _ => (c : EReal)) ∧
    Coefficient.IsSubparabolic p A U (fun _ => (c : EReal)) := by
  have hzero : Coefficient.IsWeakSolutionWith p A U 0 0 := by
    apply (isWeakSolutionWith_iff_raw (ν := ν) (Λ := Λ) hU).mpr
    refine ⟨⟨aestronglyMeasurable_const, aestronglyMeasurable_const, ?_⟩, MemLp.zero, ?_⟩
    · intro E _ hE a t _ _
      exact Equation.Internal.Comparison.constant_energy p
        (hE.isBounded.subset subset_closure) a t 0
    · intro φ
      have hflux := ae_flux_zero p (ν := ν) (Λ := Λ) A
      have hintegrand : weakIntegrand A 0 0 φ =ᵐ[volume.restrict U] 0 := by
        filter_upwards [ae_mono (Measure.restrict_le_self (s := U)) hflux] with z hz
        simp [weakIntegrand, hz]
      change (∫ z in U, weakIntegrand A 0 0 φ z) = ∫ z in U, 0 * φ.val z
      rw [integral_congr_ae hintegrand]
      simp only [Pi.zero_apply, integral_zero, zero_mul]
  have hconstant (k : ℝ) : Coefficient.IsWeakSolutionWith p A U (fun _ => k) 0 := by
    simpa only [Pi.zero_apply, zero_add] using hzero.add_const k
  have hsuper (k : ℝ) : Coefficient.IsSuperparabolic p A U (fun _ => (k : EReal)) := by
    refine ⟨hU, lowerSemicontinuousOn_const, fun _ _ => EReal.coe_ne_bot k, ?_, ?_⟩
    · intro z hz
      exact subset_closure ⟨hz, EReal.coe_ne_top k⟩
    · intro a b s t hab hst hbox q hq hpar hbd z hz
      have hb : locallyBoundedValues U (fun _ => k) := fun _ _ => ⟨|k|, Eventually.of_forall
        fun _ => le_rfl⟩
      have hcan (y : U) : essLiminf U (fun _ => k) y = (k : EReal) :=
        Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt U hU _ y continuousAt_const
      have hae := structuralWeakBoxComparison hn p hp ν Λ ν₁ A U hU _ hb
        ⟨0, (hconstant k).to_super_and_sub.1⟩ a b s t hab hst hbox q hpar hq
        (fun y hy hyU => (hcan ⟨y, hyU⟩).symm ▸ hbd y hy)
      have heq : (fun y => min (q y) k) =ᵐ[volume.restrict (comparisonBox a b s t)] q :=
        hae.mono fun _ hy => min_eq_left hy
      have hQopen : IsOpen (comparisonBox a b s t) :=
        (Equation.Internal.Comparison.spatialBox_isOpen a b).prod isOpen_Ioo
      have hqQ := hq.mono subset_closure
      have hpoint := Measure.eqOn_open_of_ae_eq heq hQopen (hqQ.inf continuousOn_const) hqQ
      exact EReal.coe_le_coe_iff.mpr ((hpoint hz).symm.trans_le (min_le_right _ _))
  refine ⟨⟨continuousOn_const, ⟨0, hconstant c⟩⟩, hsuper c, ?_⟩
  change Coefficient.IsSuperparabolic p A U (fun _ => -(c : EReal))
  simpa only [EReal.coe_neg] using hsuper (-c)

end PParabolic.Coefficient.Internal
