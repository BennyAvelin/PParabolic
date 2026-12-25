/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Comparison.FittedGeometry
public import PParabolic.Coefficient.Equation.MixedSlab
public import PParabolic.Coefficient.Obstacle.BoundedLimit
import PParabolic.Coefficient.Comparison.StoppedCylinders
import PParabolic.Coefficient.Dirichlet.ContinuousData
import PParabolic.Equation.Weak.OpenDomain.Locality
import PParabolic.Analysis.Geometry.NestedSpaceTimeBoxes
import PParabolic.Analysis.Measure.CoordinateHyperplanes
import PParabolic.Analysis.FiniteGrid
import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.BoxFrame
import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.DyadicCells
import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.DyadicGridEquation
import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.DyadicEnergy
import PParabolic.FunctionSpaces.Sobolev.AffineCellPoincare

/-! Local order tests and box modifications for coefficient comparison. -/

public section

open Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace PParabolic.Coefficient.Internal

open Analysis.Comparison (comparisonBox comparisonBoundary spatialBox)
open Analysis.Internal (movingTimeAverage)
open Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure testTimeDerivative testSpatialGradient)
open Equation.Internal.LocalEnergy.Weak
  (cappedPositivePart cappedPositiveEnergy capped_difference_time_limit
    hasEnergyOn_sub memLp_joint_vector_average movingTimeAverage_hilbertVec_coord_ae
    tendsto_eLpNorm_joint_vector_average_sub)
open Equation.Internal.LocalEnergy.Weak.AveragedResidual
  (forwardDifferenceQuotient sourceTimeExtension)
open Equation.Internal.LocalEnergy.Weak.Renormalized
  (averagedValue averagedGradient averaged_hasEnergyOn nonlinearValue nonlinearGradient
    nonlinearValue_support nonlinearTest_memLp nonlinearTest_spatialDistribution)

private theorem cylinder_measure_eq {n : ℕ} (D : Set (Space n)) (b c : ℝ) :
    cylinderMeasure D b c = (volume : Measure (Space n × ℝ)).restrict
      (spaceTimeCylinder D b c) := by
  rw [cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
  rfl

/-- Test the negative residual of `-w` with a capped lower truncation of `w`.
The residual's flux can be a difference of two coefficient fluxes. -/
private theorem difference_cap_test {n : ℕ} {p : Exponent} {D : Set (Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a b : ℝ} (hab : a < b)
    {w : Space n × ℝ → ℝ} {G F : Space n × ℝ → HilbertVec n}
    (hw : HasEnergyOn p D a b w G) (hw₂ : MemLp (-w) 2 (cylinderMeasure D a b))
    (hF : MemLp F p.dual.q (cylinderMeasure D a b))
    (hres : ∀ φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D a b),
      (∀ y, 0 ≤ φ.val y) →
      (∫ y, w y * testTimeDerivative φ.val y + inner ℝ (F y) (testSpatialGradient φ.val y)
        ∂cylinderMeasure D a b) ≤ 0)
    (k M : ℝ) (hM : 0 < M) (d : ℝ) (hdb : d < b)
    (η : Space n × ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ spaceTimeCylinder D a d) (hηnonneg : ∀ y, 0 ≤ η y) :
    let g := fun y => η y • (if k - M < w y ∧ w y < k then -G y else 0) +
      cappedPositivePart M (k - w y) • testSpatialGradient η y
    Integrable (fun y => cappedPositiveEnergy M (k - w y) * testTimeDerivative η y)
      (cylinderMeasure D a b) ∧
    Integrable (fun y => inner ℝ (F y) (g y)) (cylinderMeasure D a b) ∧
    -(∫ y, cappedPositiveEnergy M (k - w y) * testTimeDerivative η y
      ∂cylinderMeasure D a b) +
      (∫ y, inner ℝ (F y) (g y) ∂cylinderMeasure D a b) ≤ 0 := by
  dsimp only
  let μ := cylinderMeasure D a b
  let μ₀ := (volume.restrict D).prod (volume : Measure ℝ)
  let s : ℕ → ℝ := fun j => (((j + 1 : ℕ) : ℝ))⁻¹
  have hs (j : ℕ) : 0 < s j := inv_pos.mpr (by positivity)
  have hst : Tendsto s atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hsηb := hsη.trans (Set.prod_mono subset_rfl (Ioo_subset_Ioo_right hdb.le))
  let f₀ := (univ ×ˢ Ioo a b).indicator F
  let f (j : ℕ) (y : Space n × ℝ) := movingTimeAverage (s j) (fun t => f₀ (y.1,t)) y.2
  let Q (j : ℕ) := forwardDifferenceQuotient (s j) (sourceTimeExtension a b w)
  let W (j : ℕ) (y : Space n × ℝ) := cappedPositivePart M (k - averagedValue (s j) a b w y)
  let H (j : ℕ) (y : Space n × ℝ) :=
    if k - M < averagedValue (s j) a b w y ∧ averagedValue (s j) a b w y < k
    then -averagedGradient (s j) a b G y else 0
  let gs (j : ℕ) (y : Space n × ℝ) := η y • H j y + W j y • testSpatialGradient η y
  have hμ : μ ≤ μ₀ := Measure.prod_mono le_rfl Measure.restrict_le_self
  have hf₀ : MemLp f₀ p.dual.q μ₀ := by
    rw [show f₀ = (univ ×ˢ Ioo a b).indicator F from rfl,
      memLp_indicator_iff_restrict (MeasurableSet.univ.prod measurableSet_Ioo).nullMeasurableSet,
      show μ₀ = (volume.restrict D).prod volume from rfl,
      ← Measure.prod_restrict, Measure.restrict_univ]
    exact hF
  have hf (j : ℕ) : MemLp (f j) p.dual.q μ₀ :=
    memLp_joint_vector_average (volume.restrict D) p.dual hf₀ (hs j)
  have hf₀eq : f₀ =ᵐ[μ] F := by
    rw [show μ = volume.restrict (spaceTimeCylinder D a b) from cylinder_measure_eq D a b]
    filter_upwards [ae_restrict_mem (hD.measurableSet.prod measurableSet_Ioo)] with y hy
    exact indicator_of_mem (show y ∈ univ ×ˢ Ioo a b from ⟨mem_univ _, hy.2⟩) F
  have hft : Tendsto (fun j => eLpNorm (fun y => f j y - F y) p.dual.q μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_eLpNorm_joint_vector_average_sub (volume.restrict D) p.dual hf₀ hs hst)
      (fun _ => bot_le)
    intro j
    change eLpNorm (fun y => f j y - F y) p.dual.q μ ≤
      eLpNorm (fun y => f j y - f₀ y) p.dual.q μ₀
    rw [← eLpNorm_congr_ae (hf₀eq.mono fun y hy => congrArg (f j y - ·) hy)]
    exact eLpNorm_mono_measure _ hμ
  obtain ⟨hgm, hgsm, hgt⟩ :=
    HasEnergyOn.Internal.capped_test_gradient_tendsto hw hD hDb k M hM η hη hcη hs hst
  have hpair := Regularity.Internal.LocalEnergy.Weak.tendsto_integral_inner_of_strong_pair p
    hF hgm (fun j => (hf j).mono_measure hμ) hgsm hft hgt
  obtain ⟨hTi, hEi, htime⟩ :=
    capped_difference_time_limit hDb hab hw k M hM.le η hη hcη hsηb s hs hst
  refine ⟨hEi, Analysis.Internal.integrable_dual_inner p hF hgm, ?_⟩
  apply le_of_tendsto (htime.neg.add hpair)
  filter_upwards [hst.eventually (gt_mem_nhds (sub_pos.mpr hdb))] with j hj
  have hsηj : tsupport η ⊆ spaceTimeCylinder D a (b - s j) := by
    intro y hy
    obtain ⟨hyD, hya, hyd⟩ := hsη hy
    exact ⟨hyD, hya, by linarith only [hyd, hj]⟩
  have hcap := HasEnergyOn.Internal.capped_lower
    (h := averaged_hasEnergyOn hDb hw (hs j) a (b - s j)) hD hDb k M hM
  have hBW : ∀ᵐ y ∂cylinderMeasure D a (b - s j), ‖W j y‖ ≤ M := by
    filter_upwards with y
    change ‖min M (max (k - averagedValue (s j) a b w y) 0)‖ ≤ M
    rw [Real.norm_of_nonneg (le_min hM.le (le_max_right _ _))]
    exact min_le_left _ _
  have hid (r : ℝ) : |deriv (id : ℝ → ℝ) r| ≤ 1 := by simp
  obtain ⟨hf₂, hgs⟩ :=
    nonlinearTest_memLp hD hDb hcap M hBW η hη hcη hsηj id contDiff_id hid
  have hweak :=
    nonlinearTest_spatialDistribution hD hDb hcap M hBW η hη hcη hsηj id contDiff_id hid
  have hnonneg : ∀ᵐ y ∂(volume : Measure (Space n × ℝ)), 0 ≤ nonlinearValue η id (W j) y :=
    Eventually.of_forall fun y => mul_nonneg (hηnonneg y) (le_min hM.le (le_max_right _ _))
  have hr (φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D a b))
      (hφ : ∀ y, 0 ≤ φ.val y) :
      (∫ y, -(-w) y * testTimeDerivative φ.val y +
        inner ℝ (F y) (testSpatialGradient φ.val y) ∂μ) ≤ 0 := by
    simpa only [Pi.neg_apply, neg_neg] using hres φ hφ
  obtain ⟨hQ, hFavg, hR⟩ :=
    Comparison.Internal.LocalEnergy.Weak.AveragedResidual.mixed_flux_averaged_residual
      hw.value_memLp.neg hw₂ hF hr (hs j)
  let Favg (y : Space n × ℝ) := HilbertVec.ofVec fun i =>
    movingTimeAverage (s j) (fun t => sourceTimeExtension a b (fun z => F z i) (y.1,t)) y.2
  have hFavgeq : Favg =ᵐ[μ₀] f j := by
    filter_upwards [movingTimeAverage_hilbertVec_coord_ae (volume.restrict D) p.dual hf₀ (s j)]
      with y hy
    apply PiLp.ext
    intro i
    change movingTimeAverage (s j)
      (fun t => sourceTimeExtension a b (fun z => F z i) (y.1,t)) y.2 = (f j y) i
    calc
      _ = movingTimeAverage (s j) (fun t => (f₀ (y.1,t)) i) y.2 := by
        apply congrArg (fun q : ℝ → ℝ => movingTimeAverage (s j) q y.2)
        funext t
        by_cases ht : t ∈ Ioo a b <;> simp [f₀, sourceTimeExtension, ht]
      _ = _ := (hy i).symm
  have hQneg : forwardDifferenceQuotient (s j) (sourceTimeExtension a b (-w)) = -(Q j) := by
    funext y
    simp only [Q, forwardDifferenceQuotient, Pi.neg_apply]
    have hneg (z : Space n × ℝ) :
        sourceTimeExtension a b (-w) z = -sourceTimeExtension a b w z := by
      by_cases hz : z ∈ (univ : Set (Space n)) ×ˢ Ioo a b <;>
        simp [sourceTimeExtension, hz]
    rw [hneg, hneg]
    ring
  obtain ⟨_, hFi, hsign⟩ :=
    Equation.Internal.LocalEnergy.Weak.Testing.mixed_residual_of_spatial_distribution p hD
      hQ hFavg hR (tsupport η) hcη hsηj _ _
      (nonlinearValue_support η id (W j)) hf₂ hgs hnonneg hweak
  simp only [hQneg, Pi.neg_apply, nonlinearValue, nonlinearGradient, id_eq, deriv_id,
    mul_one] at hsign hFi
  change Integrable (fun y => inner ℝ (Favg y) (gs j y)) μ₀ at hFi
  change (∫ y, -(Q j y) * (η y * W j y) + inner ℝ (Favg y) (gs j y) ∂μ₀) ≤ 0 at hsign
  change ∀ j, Integrable (fun y => Q j y * W j y * η y) μ₀ at hTi
  have hsign' : -(∫ y, Q j y * W j y * η y ∂μ₀) +
      (∫ y, inner ℝ (f j y) (gs j y) ∂μ₀) ≤ 0 := by
    have hTneg : Integrable (fun y => -(Q j y * W j y * η y)) μ₀ := (hTi j).neg
    have hFg : Integrable (fun y => inner ℝ (f j y) (gs j y)) μ₀ :=
      hFi.congr (hFavgeq.mono fun y hy => congrArg (inner ℝ · (gs j y)) hy)
    rw [← integral_neg, ← integral_add hTneg hFg]
    refine (integral_congr_ae (hFavgeq.mono fun y hy => ?_)).trans_le hsign
    rw [← hy]
    ring
  have hzero (y : Space n × ℝ) (hy : y ∉ univ ×ˢ Ioo a b) :
      inner ℝ (f j y) (gs j y) = 0 := by
    have hηy : y ∉ tsupport η := fun hys => hy ⟨mem_univ _, (hsηb hys).2⟩
    have hgrad : testSpatialGradient η y = 0 := by
      ext i
      change fderiv ℝ η y (FunctionSpaces.Internal.basisVec i, 0) = 0
      rw [fderiv_of_notMem_tsupport ℝ hηy]
      rfl
    simp [gs, image_eq_zero_of_notMem_tsupport hηy, hgrad]
  change -(∫ y, Q j y * W j y * η y ∂μ₀) +
    (∫ y, inner ℝ (f j y) (gs j y) ∂μ) ≤ 0
  rw [show μ = μ₀.restrict (univ ×ˢ Ioo a b) by
    change cylinderMeasure D a b =
      ((volume.restrict D).prod (volume : Measure ℝ)).restrict (univ ×ˢ Ioo a b)
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    rfl,
    setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  exact hsign'

open Equation.Internal.LocalEnergy.Weak.Trace
  (productTest contDiff_productTest hasCompactSupport_productTest tsupport_productTest
    productTest_timeDerivative productTest_spatialGradient)

private theorem paired_residual_nonpos {n : ℕ} {p : Exponent} {A : StructureOperator n}
    {D : Set (Space n)} {a b : ℝ} {u v : Space n × ℝ → ℝ}
    {Ju Jv : Space n × ℝ → HilbertVec n}
    (hu : PParabolic.Coefficient.IsWeakSupersolutionWith p A (spaceTimeCylinder D a b) u Ju)
    (hv : PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder D a b) v Jv)
    (φ : Analysis.smoothTestSubmodule (spaceTimeCylinder D a b))
    (hφ : ∀ y, 0 ≤ φ.val y) :
    (∫ y, (u y - v y) * testTimeDerivative φ.val y +
      inner ℝ (A y (Jv y) - A y (Ju y)) (testSpatialGradient φ.val y)
      ∂cylinderMeasure D a b) ≤ 0 := by
  have he (y : Space n × ℝ) :
      (u y - v y) * testTimeDerivative φ.val y +
        inner ℝ (A y (Jv y) - A y (Ju y)) (testSpatialGradient φ.val y) =
        weakIntegrand A v Jv φ y - weakIntegrand A u Ju φ y := by
    simp only [weakIntegrand, inner_sub_left]
    ring
  rw [cylinder_measure_eq, integral_congr_ae (Eventually.of_forall he),
    integral_sub (hv.1.integrableTests φ) (hu.1.integrableTests φ)]
  apply sub_nonpos.mpr
  exact (hv.2 φ hφ).trans (hu.2 φ hφ)

/-- A nonnegative primitive vanishing in the bottom collar has nonpositive terminal values. -/
private theorem ae_nonpos_of_time_test {a b s : ℝ} (has : a < s)
    {F : ℝ → ℝ} (hF : Integrable F (volume.restrict (Ioo a b)))
    (hzero : ∀ t ∈ Ioo a s, F t = 0)
    (hdis : ∀ ρ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ → HasCompactSupport ρ →
      tsupport ρ ⊆ Ioo a b → (∀ t, 0 ≤ ρ t ∧ ρ t ≤ 1) →
      -(∫ t in Ioo a b, F t * deriv ρ t) ≤ 0) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), F t ≤ 0 := by
  filter_upwards [Equation.Internal.LocalEnergy.Weak.ae_tendsto_cappedEnergyTimeKernel_upper hF,ae_restrict_mem measurableSet_Ioo] with τ hlim hτ
  apply le_of_tendsto hlim
  let k := min (τ-a) (min (b-τ) ((s-a)/2))
  have hk : 0 < k := lt_min (sub_pos.mpr hτ.1) (lt_min (sub_pos.mpr hτ.2) (half_pos (sub_pos.mpr has)))
  have hsmall : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < k :=
    (eventually_lt_nhds hk).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hsmall] with ε hε hεk
  have heτ : ε < τ-a := hεk.trans_le (min_le_left _ _)
  have heb : ε < b-τ := hεk.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hes : ε < (s-a)/2 := hεk.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hgap : a+ε ≤ τ := by linarith only [heτ]
  have hupper : τ+ε < b := by linarith only [heb]
  obtain ⟨_hρ,hcρ,hsρ,hρ01⟩ := Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_admissible hε hgap hupper
  have hd := hdis (Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow a τ ε) (Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_contDiff a τ ε) hcρ hsρ hρ01
  have hsplit := (Equation.Internal.LocalEnergy.Weak.integral_cappedEnergyTimeWindow_deriv (τ := τ) hε hF).2.2
  have hb0 : (∫ t in Ioo a b, F t*Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (a+ε-t)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    by_cases hK : Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel ε (a+ε-t) = 0
    · rw [hK,mul_zero]
      rfl
    · have hsupport := Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_support hε hK
      have hts : t < s := by linarith only [hsupport.1,hes]
      rw [hzero t ⟨ht.1,hts⟩,zero_mul]
      rfl
  rw [hb0] at hsplit
  linarith only [hd,hsplit]

/-- For a strict boundary gap, the capped energy has a nonpositive time derivative.
The spatial cutoff is constant on the active set, so its gradient pairing vanishes. -/
private theorem continuous_local_order {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    {A : StructureOperator n} [hA : IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b c : ℝ} (hbc : b < c) {u v : Space n × ℝ → ℝ}
    {Ju Jv : Space n × ℝ → HilbertVec n}
    (huc : ContinuousOn u (closure D ×ˢ Icc b c))
    (hvc : ContinuousOn v (closure D ×ˢ Icc b c))
    (hu : PParabolic.Coefficient.IsWeakSupersolutionWith p A (spaceTimeCylinder D b c) u Ju)
    (hv : PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder D b c) v Jv)
    (hord : ∀ z ∈ parabolicBoundary D b c, v z ≤ u z) :
    ∀ z ∈ spaceTimeCylinder D b c, v z ≤ u z := by
  intro z hz
  by_contra hn
  let δ := (v z - u z) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr (lt_of_not_ge hn))
  let C := closure D ×ˢ Icc b c
  obtain ⟨hK, hKD⟩ :=
    Supersolutions.Internal.Comparison.positive_discrepancy_compact D hD hDb b c
      v u hvc huc hord δ hδ
  obtain ⟨χ, hχ, hcχ, hsχ, hχ01, hχone⟩ :=
    Analysis.Internal.exists_smooth_compact_cutoff (hK.image continuous_fst) hD
      (by rintro x ⟨y, hy, rfl⟩; exact (hKD hy).1)
  have hone (y : Space n × ℝ) (hy : y ∈ C) (hygap : δ ≤ v y - u y) :
      χ =ᶠ[𝓝 y.1] (fun _ => 1) :=
    eventually_nhdsSet_iff_forall.mp hχone y.1 ⟨y, ⟨hy, hygap⟩, rfl⟩
  let e (y : Space n × ℝ) := cappedPositiveEnergy 1 (-δ - (u y - v y))
  let E (y : Space n × ℝ) := χ y.1 * e y
  let m (t : ℝ) := ∫ x in D, E (x,t)
  have hC : IsCompact C := hDb.isCompact_closure.prod isCompact_Icc
  have hEC : ContinuousOn E C := (hχ.continuous.comp continuous_fst).continuousOn.mul
    ((Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_contDiff 1).continuous.comp_continuousOn
      (continuousOn_const.sub (huc.sub hvc)))
  have hsubC : spaceTimeCylinder D b c ⊆ C := Set.prod_mono subset_closure Ioo_subset_Icc_self
  have hE : Integrable E (cylinderMeasure D b c) := by
    rw [cylinder_measure_eq]
    exact (hEC.integrableOn_compact hC).mono_set hsubC
  have hE0 (y : Space n × ℝ) : 0 ≤ E y :=
    mul_nonneg (hχ01 y.1).1
      (Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg zero_le_one _)
  have htest (ρ : ℝ → ℝ) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hcρ : HasCompactSupport ρ)
      (hsρ : tsupport ρ ⊆ Ioo b c) (hρ01 : ∀ t, 0 ≤ ρ t ∧ ρ t ≤ 1) :
      0 ≤ ∫ t in Ioo b c, m t * deriv ρ t := by
    let η := productTest χ ρ
    have hη : ContDiff ℝ 1 η := (contDiff_productTest hχ hρ).of_le (by simp)
    have hcη : HasCompactSupport η := hasCompactSupport_productTest hcχ hcρ
    have hsη : tsupport η ⊆ spaceTimeCylinder D b c := fun _ hy =>
      ⟨hsχ (tsupport_productTest hy).1, hsρ (tsupport_productTest hy).2⟩
    obtain ⟨V, hV, hcV, hVD, a, d, hba, had, hdc, hsV⟩ :=
      Equation.Internal.LocalEnergy.Weak.exists_enclosing_subcylinder hD hbc hcη hsη
    let T := (d + c) / 2
    have hdT : d < T := by dsimp [T]; linarith only [hdc]
    have hTc : T < c := by dsimp [T]; linarith only [hdc]
    have haT := had.trans hdT
    have hQ : closure V ×ˢ Icc a T ⊆ spaceTimeCylinder D b c := by
      rintro y ⟨hy, hyt⟩
      exact ⟨hVD hy, hba.trans_le hyt.1, hyt.2.trans_lt hTc⟩
    have hQ' : spaceTimeCylinder V a T ⊆ spaceTimeCylinder D b c :=
      (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hQ
    have huV := hu.restrict (hV.prod isOpen_Ioo) hQ'
    have hvV := hv.restrict (hV.prod isOpen_Ioo) hQ'
    let w := fun y => u y - v y
    let G := fun y => Ju y - Jv y
    let F := fun y => A y (Jv y) - A y (Ju y)
    let μ := cylinderMeasure V a T
    have hμ : μ ≤ volume := by
      rw [show μ = volume.restrict (spaceTimeCylinder V a T) from cylinder_measure_eq V a T]
      exact Measure.restrict_le_self
    have hVb := hcV.isBounded.subset subset_closure
    have huE := hu.1.rawEnergy.2.2 V hV hcV a T haT hQ
    have hvE := hv.1.rawEnergy.2.2 V hV hcV a T haT hQ
    have hw : HasEnergyOn p V a T w G := hasEnergyOn_sub hV hVb huE hvE
    let : IsFiniteMeasure (volume.restrict V) :=
      isFiniteMeasure_restrict.mpr hVb.measure_lt_top.ne
    let : IsFiniteMeasure (volume.restrict (Ioo a T)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    let : IsFiniteMeasure μ := inferInstanceAs
      (IsFiniteMeasure ((volume.restrict V).prod (volume.restrict (Ioo a T))))
    obtain ⟨B, hB⟩ := hC.bddAbove_image (huc.sub hvc).norm
    have hw₂ : MemLp (-w) 2 μ := by
      apply MemLp.of_bound hw.value_memLp.neg.aestronglyMeasurable B
      rw [cylinder_measure_eq]
      filter_upwards [ae_restrict_mem (hV.measurableSet.prod measurableSet_Ioo)] with y hy
      rw [Pi.neg_apply, norm_neg]
      exact hB ⟨y, hsubC (hQ' hy), rfl⟩
    have hF : MemLp F p.dual.q μ :=
      (PParabolic.Coefficient.memLp_flux p (ν := ν) (Λ := Λ) A hμ hvE.gradient_memLp).sub
        (PParabolic.Coefficient.memLp_flux p (ν := ν) (Λ := Λ) A hμ huE.gradient_memLp)
    obtain ⟨_, _, hcap⟩ := difference_cap_test hV hVb haT hw hw₂ hF
      (paired_residual_nonpos huV hvV) (-δ) 1 zero_lt_one d hdT η hη hcη hsV
      (fun y => mul_nonneg (hχ01 y.1).1 (hρ01 y.2).1)
    have hflux : 0 ≤ ∫ y, inner ℝ (F y)
        (η y • (if -δ - 1 < w y ∧ w y < -δ then -G y else 0) +
          cappedPositivePart 1 (-δ - w y) • testSpatialGradient η y) ∂μ := by
      apply integral_nonneg_of_ae
      have hmono := ae_mono hμ hA.strictMono
      rw [show μ = volume.restrict (spaceTimeCylinder V a T) from cylinder_measure_eq V a T]
        at hmono ⊢
      filter_upwards [ae_restrict_mem (hV.measurableSet.prod measurableSet_Ioo), hmono]
        with y hy hym
      have hcross : cappedPositivePart 1 (-δ - w y) • testSpatialGradient η y = 0 := by
        by_cases hhigh : δ ≤ v y - u y
        · have hzgrad : FunctionSpaces.smoothSpatialGradient χ y.1 = 0 := by
            apply PiLp.ext
            intro i
            change fderiv ℝ χ y.1 (FunctionSpaces.Internal.basisVec i) = 0
            rw [(hone y (hsubC (hQ' hy)) hhigh).fderiv_eq, fderiv_const_apply]
            rfl
          rw [productTest_spatialGradient hχ hρ, hzgrad, smul_zero, smul_zero]
        · have hsmall : -δ - w y ≤ 0 := by dsimp [w]; linarith only [lt_of_not_ge hhigh]
          rw [cappedPositivePart, max_eq_right hsmall, min_eq_right zero_le_one, zero_smul]
      rw [hcross, add_zero, real_inner_smul_right]
      apply mul_nonneg (mul_nonneg (hχ01 y.1).1 (hρ01 y.2).1)
      split_ifs
      · change 0 ≤ inner ℝ (A y (Jv y) - A y (Ju y)) (-(Ju y - Jv y))
        rw [neg_sub]
        by_cases he : Jv y = Ju y
        · simp [he]
        · exact (hym _ _ he).le
      · rw [inner_zero_right]
    change -(∫ y, e y * testTimeDerivative η y ∂μ) + _ ≤ 0 at hcap
    have hsign : 0 ≤ ∫ y, e y * testTimeDerivative η y ∂μ := by
      linarith only [hcap, hflux]
    have heq : (∫ y, e y * testTimeDerivative η y ∂μ) =
        ∫ y, E y * deriv ρ y.2 ∂cylinderMeasure D b c := by
      have hzero (y : Space n × ℝ) (hy : y ∉ tsupport η) :
          e y * testTimeDerivative η y = 0 := by
        simp [testTimeDerivative, fderiv_of_notMem_tsupport ℝ hy]
      have hηV : tsupport η ⊆ spaceTimeCylinder V a T :=
        hsV.trans (Set.prod_mono subset_rfl (Ioo_subset_Ioo_right hdT.le))
      rw [show μ = volume.restrict (spaceTimeCylinder V a T) from cylinder_measure_eq V a T,
        cylinder_measure_eq,
        ← integral_congr_ae (Eventually.of_forall fun y => show
          e y * testTimeDerivative η y = E y * deriv ρ y.2 by
          change e y * testTimeDerivative (productTest χ ρ) y = _
          rw [productTest_timeDerivative hχ hρ]
          dsimp only [E]
          ring),
        setIntegral_eq_integral_of_forall_compl_eq_zero (s := spaceTimeCylinder V a T)
          (fun y hy => hzero y (fun h => hy (hηV h))),
        setIntegral_eq_integral_of_forall_compl_eq_zero (s := spaceTimeCylinder D b c)
          (fun y hy => hzero y (fun h => hy (hsη h)))]
    obtain ⟨L, hL⟩ := hcρ.deriv.exists_bound_of_continuous (hρ.continuous_deriv (by simp))
    rw [heq, (Equation.Internal.LocalEnergy.Weak.integral_spatial_profile_mul D b c E hE
      (deriv ρ) (measurable_deriv ρ) L (by simpa only [Real.norm_eq_abs] using hL)).2.2] at hsign
    exact hsign
  obtain ⟨r, hbr, _, hr⟩ :=
    Supersolutions.Internal.Comparison.exists_positive_discrepancy_bottom_gap D hD hDb b c
      hbc v u hvc huc hord δ hδ
  have hm0 (t : ℝ) (ht : t ∈ Ioo b r) : m t = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    have hh := hr (x,t) ⟨subset_closure hx, ht.1.le, ht.2.le⟩
    simp only [E, e, Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_eq_zero_of_nonpos
      zero_le_one (show -δ - (u (x,t) - v (x,t)) ≤ 0 by linarith only [hh])]
    exact mul_zero _
  have hmle := ae_nonpos_of_time_test hbr hE.integral_prod_right hm0
    (fun ρ hρ hcρ hsρ hρ01 => neg_nonpos.mpr (htest ρ hρ hcρ hsρ hρ01))
  have hzero : (∫ y, E y ∂cylinderMeasure D b c) = 0 := by
    apply le_antisymm _ (integral_nonneg hE0)
    change (∫ y, E y ∂(volume.restrict D).prod (volume.restrict (Ioo b c))) ≤ 0
    rw [integral_prod_symm _ hE]
    exact integral_nonpos_of_ae hmle
  have hae := (integral_eq_zero_iff_of_nonneg hE0 hE).mp hzero
  rw [cylinder_measure_eq] at hae
  have hEz := Measure.eqOn_open_of_ae_eq hae (hD.prod isOpen_Ioo) (hEC.mono hsubC)
    continuousOn_const hz
  have hgap : δ ≤ v z - u z := by
    have hδeq : δ = (v z - u z) / 2 := rfl
    linarith only [hδeq, hδ]
  have hχz := (hone z (hsubC hz) hgap).self_of_nhds
  have hepos := Supersolutions.Internal.Comparison.cappedPositiveEnergy_pos zero_lt_one
    (show 0 < -δ - (u z - v z) from
      (show -δ - (u z - v z) = δ by dsimp only [δ]; ring).symm ▸ hδ)
  exact hepos.ne' (by simpa only [E, e, hχz, one_mul, Pi.zero_apply] using hEz)

open FunctionSpaces.Evolution (timeMeasure)

/-- The compact-slab positive-part test for coefficient comparison. The strict
collar argument gives pointwise order, so both terminal terms vanish. -/
theorem local_distributional_positive_part_order_test {n : ℕ} (_hn : 1 ≤ n)
    (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n)
    [IsResolutivityStructure p ν Λ A]
    (U : Set (Space n × ℝ)) (_hU : IsOpen U) (D : Set (Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (b c : ℝ) (hbc : b < c)
    (hsub : closure (spaceTimeCylinder D b c) ⊆ U)
    (u v : Space n × ℝ → ℝ) (Ju Jv : Space n × ℝ → HilbertVec n)
    (huc : ContinuousOn u U) (hvc : ContinuousOn v U)
    (hu : PParabolic.Coefficient.IsWeakSupersolutionWith p A U u Ju)
    (hv : PParabolic.Coefficient.IsWeakSubsolutionWith p A U v Jv)
    (δ : ℝ) (hδ : 0 < δ) (hord : ∀ z ∈ parabolicBoundary D b c, v z ≤ u z) :
    ∀ᵐ t ∂timeMeasure b c,
      (∫ x in D, positivePart (v (x,t.val) - u (x,t.val) - δ) ^ (2 : ℕ)) / 2 +
        (∫ z in (spaceTimeCylinder D b t.val) ∩ {z | u z + δ < v z},
          inner ℝ (A z (Jv z) - A z (Ju z)) (Jv z - Ju z)) ≤ 0 := by
  have hc : closure D ×ˢ Icc b c ⊆ U := by
    rwa [← closure_Ioo hbc.ne, ← closure_prod_eq]
  have hsub' := subset_closure.trans hsub
  have horder := continuous_local_order (ν := ν) (Λ := Λ) hD hDb hbc
    (huc.mono hc) (hvc.mono hc)
    (hu.restrict (hD.prod isOpen_Ioo) hsub') (hv.restrict (hD.prod isOpen_Ioo) hsub') hord
  filter_upwards with t
  have hslice : (∫ x in D, (max (v (x,t.val) - u (x,t.val) - δ) 0) ^ (2 : ℕ)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    have h := horder (x,t.val) ⟨hx, t.property⟩
    rw [max_eq_right (by linarith only [h, hδ]), zero_pow (by decide : (2 : ℕ) ≠ 0)]
    rfl
  have hempty : (spaceTimeCylinder D b t.val) ∩ {z | u z + δ < v z} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro z ⟨hz, hbad⟩
    have h := horder z ⟨hz.1, hz.2.1, hz.2.2.trans t.property.2⟩
    change u z + δ < v z at hbad
    linarith only [h, hbad, hδ]
  simp only [positivePart, hslice, hempty, setIntegral_empty, zero_div, add_zero, le_refl]


/-- A common-top homogeneous replacement of a continuous supersolution is
ordered below it, and joins continuously on the parent cylinder. -/
theorem ordered_parabolic_modification {n : ℕ} (_hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D : Set (Space n)) (_hD : IsOpen D) (b c : ℝ) (_hbc : b < c)
    (Q : CommonTopBox D b c) (u h : Space n × ℝ → ℝ)
    (hu : ContinuousOn u (spaceTimeCylinder D b c))
    (_hbu : ∃ M : ℝ, ∀ z ∈ spaceTimeCylinder D b c, |u z| ≤ M)
    (hs : PParabolic.Coefficient.IsWeakSupersolution p A (spaceTimeCylinder D b c) u)
    (hh : ContinuousOn h (closure (comparisonBox Q.lo Q.hi Q.bottom c)))
    (he : PParabolic.Coefficient.IsWeakSolution p A (comparisonBox Q.lo Q.hi Q.bottom c) h)
    (hb : EqOn h u (comparisonBoundary Q.lo Q.hi Q.bottom c ∩ spaceTimeCylinder D b c)) :
    ContinuousOn (parabolicModification (spatialBox Q.lo Q.hi ×ˢ Ioc Q.bottom c) u h)
      (spaceTimeCylinder D b c) ∧
    ∀ z ∈ spaceTimeCylinder D b c,
      parabolicModification (spatialBox Q.lo Q.hi ×ˢ Ioc Q.bottom c) u h z ≤ u z := by
  classical
  let S := spatialBox Q.lo Q.hi
  let U := spaceTimeCylinder D b c
  let P := S ×ˢ Ioc Q.bottom c
  have hS : IsOpen S := Equation.Internal.Comparison.spatialBox_isOpen Q.lo Q.hi
  have hSb : Bornology.IsBounded S :=
    (Equation.Internal.Comparison.spatialBox_closure_isCompact Q.lo Q.hi).isBounded.subset
      subset_closure
  have hclP : closure P = closure S ×ˢ Icc Q.bottom c := by
    rw [show P = S ×ˢ Ioc Q.bottom c from rfl, closure_prod_eq, closure_Ioc Q.bottom_mem.2.ne]
  have hintP : interior P = S ×ˢ Ioo Q.bottom c := by
    rw [show P = S ×ˢ Ioc Q.bottom c from rfl, interior_prod_eq, hS.interior_eq, interior_Ioc]
  have hhcl : ContinuousOn h (closure S ×ˢ Icc Q.bottom c) := by
    rwa [← Equation.Internal.Comparison.comparisonBox_closure Q.lo Q.hi Q.bottom_mem.2]
  have hboundary : U ∩ frontier P ⊆ comparisonBoundary Q.lo Q.hi Q.bottom c ∩ U := by
    rintro z ⟨hz, hzfront⟩
    have hzcl := frontier_subset_closure hzfront
    rw [hclP] at hzcl
    refine ⟨?_, hz⟩
    rw [comparisonBoundary_eq_parabolicBoundary]
    by_cases hbot : z.2 = Q.bottom
    · exact Or.inl ⟨hzcl.1, hbot⟩
    by_cases hx : z.1 ∈ S
    · have hzin : z ∈ interior P := by
        rw [hintP]
        exact ⟨hx, lt_of_le_of_ne hzcl.2.1 (Ne.symm hbot), hz.2.2⟩
      exact False.elim (hzfront.2 hzin)
    · exact Or.inr ⟨by rw [hS.frontier_eq]; exact ⟨hzcl.1, hx⟩, hzcl.2⟩
  constructor
  · change ContinuousOn (parabolicModification P u h) U
    let _ : ∀ z, Decidable (z ∈ P) := fun z => Classical.propDecidable (z ∈ P)
    unfold parabolicModification
    apply ContinuousOn.piecewise (fun z hz => hb (hboundary hz)) _ (hu.mono inter_subset_left)
    rw [hclP]
    exact hhcl.mono inter_subset_right
  intro z hz
  change parabolicModification P u h z ≤ u z
  by_cases hzP : z ∈ P
  · simp only [parabolicModification, Set.piecewise, if_pos hzP]
    have hzt : z.2 ∈ Ioo Q.bottom c := ⟨hzP.2.1, hz.2.2⟩
    let T := (z.2 + c) / 2
    have hzT : z.2 < T := by dsimp [T]; linarith only [hzt.2]
    have hTc : T < c := by dsimp [T]; linarith only [hzt.2]
    have hQT := hzt.1.trans hzT
    have hclU : closure S ×ˢ Icc Q.bottom T ⊆ U := by
      rintro y ⟨hy, hyt⟩
      exact ⟨Q.compactInside hy, Q.bottom_mem.1.trans_le hyt.1, hyt.2.trans_lt hTc⟩
    have hclQ : closure S ×ˢ Icc Q.bottom T ⊆ closure S ×ˢ Icc Q.bottom c :=
      Set.prod_mono subset_rfl (Icc_subset_Icc_right hTc.le)
    have hsub := Set.prod_mono (s₁ := S) subset_closure
      (Ioo_subset_Icc_self (a := Q.bottom) (b := T))
    obtain ⟨Ju, hJu⟩ := hs
    obtain ⟨Jh, hJh⟩ := he
    have hmain := continuous_local_order (ν := ν) (Λ := Λ) hS hSb hQT
      (hu.mono hclU) (hhcl.mono hclQ)
      (hJu.restrict (hS.prod isOpen_Ioo) (hsub.trans hclU))
      (hJh.to_super_and_sub.2.restrict (hS.prod isOpen_Ioo)
        (Set.prod_mono subset_rfl (Ioo_subset_Ioo_right hTc.le))) ?_
      z ⟨hzP.1, hzt.1, hzT⟩
    · exact hmain
    · rintro y (⟨hy, hyt⟩ | ⟨hy, hyt⟩)
      · have ht : y.2 = Q.bottom := hyt
        have hmem : y ∈ closure S ×ˢ Icc Q.bottom T :=
          ⟨hy, ht.symm ▸ left_mem_Icc.mpr hQT.le⟩
        exact (hb ⟨Or.inl ⟨hy, hyt⟩, hclU hmem⟩).le
      · have hmem : y ∈ closure S ×ˢ Icc Q.bottom T := ⟨frontier_subset_closure hy, hyt⟩
        exact (hb ⟨Or.inr ⟨hy, Icc_subset_Icc_right hTc.le hyt⟩, hclU hmem⟩).le
  · simp only [parabolicModification, Set.piecewise, if_neg hzP, le_refl]

open Equation.Internal.LocalEnergy.Weak.Raw (HasEnergyOnOpen)

/-- Pointwise minima preserve the same-field weak supersolution inequality. -/
private theorem weak_supersolution_min {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    {A : StructureOperator n} [IsPStructure p ν Λ A]
    {U : Set (BoundedLimitPoint n)} {u v : BoundedLimitPoint n → ℝ}
    (hu : PParabolic.Coefficient.IsWeakSupersolution p A U u)
    (hv : PParabolic.Coefficient.IsWeakSupersolution p A U v) :
    PParabolic.Coefficient.IsWeakSupersolution p A U (fun z => min (u z) (v z)) := by
  obtain ⟨Gu, hu⟩ := hu
  obtain ⟨Gv, hv⟩ := hv
  have hu' : PParabolic.Coefficient.IsWeakSubsolutionWith p A U (-u) (-Gu) := by
    simpa only [neg_zero] using hu.neg (ν := ν) (Λ := Λ)
  have hv' : PParabolic.Coefficient.IsWeakSubsolutionWith p A U (-v) (-Gv) := by
    simpa only [neg_zero] using hv.neg (ν := ν) (Λ := Λ)
  have h := (weakSubsolutionWith_max (ν := ν) (Λ := Λ) hu' hv').neg (ν := ν) (Λ := Λ)
  have heq : -(fun z => max ((-u) z) ((-v) z)) = fun z => min (u z) (v z) := by
    funext z
    change -max (-u z) (-v z) = min (u z) (v z)
    rcases le_total (u z) (v z) with huv | hvu
    · rw [max_eq_left (neg_le_neg huv), neg_neg, min_eq_left huv]
    · rw [max_eq_right (neg_le_neg hvu), neg_neg, min_eq_right hvu]
  rw [heq, neg_zero] at h
  exact ⟨_, h⟩

/-- LP Theorem 3.2 via downward-directed bounded majorants, using the
signed-band weak closure for the descending minimizing sequence. -/
theorem exists_least_weak_supersolution_above_obstacle {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (F : FittedBoxes n) (b c : ℝ) (hbc : b < c) (ψ : Space n × ℝ → ℝ)
    (hψ : ContinuousOn ψ (closure (spaceTimeCylinder F.base b c))) :
    ∃ u : Space n × ℝ → ℝ,
      PParabolic.Coefficient.IsWeakSupersolution p A (spaceTimeCylinder F.base b c) u ∧
      ψ ≤ᵐ[volume.restrict (spaceTimeCylinder F.base b c)] u ∧
      ∀ w : Space n × ℝ → ℝ,
        PParabolic.Coefficient.IsWeakSupersolution p A (spaceTimeCylinder F.base b c) w →
        ψ ≤ᵐ[volume.restrict (spaceTimeCylinder F.base b c)] w →
        u ≤ᵐ[volume.restrict (spaceTimeCylinder F.base b c)] w := by
  let U := spaceTimeCylinder F.base b c
  let μ := (volume : Measure (BoundedLimitPoint n)).restrict U
  have hU : IsOpen U :=
    (isOpen_iUnion fun i => Equation.Internal.Comparison.spatialBox_isOpen (F.lo i) (F.hi i)).prod
      isOpen_Ioo
  have hbase : IsCompact (closure F.base) := by
    rw [FittedBoxes.base, closure_iUnion_of_finite]
    exact isCompact_iUnion fun i =>
      Equation.Internal.Comparison.spatialBox_closure_isCompact (F.lo i) (F.hi i)
  have hC : IsCompact (closure U) := by
    change IsCompact (closure (F.base ×ˢ Ioo b c))
    rw [closure_prod_eq, closure_Ioo hbc.ne]
    exact hbase.prod isCompact_Icc
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    ((measure_mono subset_closure).trans_lt hC.measure_lt_top).ne
  obtain ⟨M, hM⟩ := hC.bddAbove_image hψ.norm
  let C := max M 0
  have hψC : ∀ᵐ z ∂μ, |ψ z| ≤ C := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    rw [← Real.norm_eq_abs]
    exact (hM ⟨z, subset_closure hz, rfl⟩).trans (le_max_left _ _)
  let good (w : BoundedLimitPoint n → ℝ) := PParabolic.Coefficient.IsWeakSupersolution p A U w ∧
    ψ ≤ᵐ[μ] w ∧ w ≤ᵐ[μ] (fun _ => C)
  have hcand : good (fun _ => C) :=
    ⟨PParabolic.Coefficient.Internal.weakSupersolution_const (ν := ν) (Λ := Λ) hU C,
      hψC.mono (fun _ hz => (le_abs_self _).trans hz), Eventually.of_forall fun _ => le_rfl⟩
  have hmin {w q : BoundedLimitPoint n → ℝ} (hw : good w) (hq : good q) :
      good (fun z => min (w z) (q z)) :=
    ⟨weak_supersolution_min (ν := ν) (Λ := Λ) hw.1 hq.1,
      (hw.2.1.and hq.2.1).mono (fun _ hz => le_min hz.1 hz.2),
      hw.2.2.mono (fun _ hz => (min_le_left _ _).trans hz)⟩
  have hbd {w : BoundedLimitPoint n → ℝ} (hw : good w) : ∀ᵐ z ∂μ, |w z| ≤ C := by
    filter_upwards [hψC, hw.2.1, hw.2.2] with z hz hlo hhi
    exact abs_le.mpr ⟨(abs_le.mp hz).1.trans hlo, hhi⟩
  have hm {w : BoundedLimitPoint n → ℝ} (hw : good w) : AEStronglyMeasurable w μ := by
    obtain ⟨G, hG⟩ := hw.1
    exact hG.1.rawEnergy.1
  have hi {w : BoundedLimitPoint n → ℝ} (hw : good w) : Integrable w μ :=
    (integrable_const C).mono' (hm hw)
      ((hbd hw).mono fun _ hz => (Real.norm_eq_abs _).trans_le hz)
  let mass (w : BoundedLimitPoint n → ℝ) := ∫ z, w z ∂μ
  let S := mass '' {w | good w}
  have hS : S.Nonempty := ⟨mass (fun _ => C), ⟨_, hcand, rfl⟩⟩
  have hSb : BddBelow S := by
    refine ⟨∫ z, (-C : ℝ) ∂μ, ?_⟩
    rintro r ⟨w, hw, rfl⟩
    exact integral_mono_ae (integrable_const _) (hi hw)
      ((hbd hw).mono fun _ hz => (abs_le.mp hz).1)
  let e (j : ℕ) : ℝ := ((j : ℝ) + 1)⁻¹
  have he (j : ℕ) : 0 < e j := inv_pos.mpr (by positivity)
  have helim : Tendsto e atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hex (j : ℕ) : ∃ w, good w ∧ mass w < sInf S + e j := by
    obtain ⟨_, ⟨w, hw, rfl⟩, h⟩ := exists_lt_of_csInf_lt hS (lt_add_of_pos_right _ (he j))
    exact ⟨w, hw, h⟩
  choose w hw hmass using hex
  let a : ℕ → BoundedLimitPoint n → ℝ := Nat.rec (w 0) (fun j q z => min (q z) (w (j + 1) z))
  have ha (j : ℕ) : good (a j) := by
    induction j with
    | zero => exact hw 0
    | succ j ih => exact hmin ih (hw (j + 1))
  have hanti (z : BoundedLimitPoint n) : Antitone (fun j => a j z) :=
    antitone_nat_of_succ_le fun _ => min_le_left _ _
  have haw (j : ℕ) (z : BoundedLimitPoint n) : a j z ≤ w j z := by
    cases j with
    | zero => exact le_rfl
    | succ j => exact min_le_right _ _
  let u := fun z => ⨅ j, a j z
  have hlim : ∀ᵐ z ∂μ, Tendsto (fun j => a j z) atTop (𝓝 (u z)) := by
    filter_upwards [ae_all_iff.mpr (fun j => (ha j).2.1)] with z hz
    exact tendsto_atTop_ciInf (hanti z) ⟨ψ z, by rintro _ ⟨j, rfl⟩; exact hz j⟩
  have hus : PParabolic.Coefficient.IsWeakSupersolution p A U u :=
    bounded_weak_supersolution_limit hn p ν Λ A U hU a u (fun j => (ha j).1)
      (fun K hKU _ => ⟨C, fun j => ae_mono (Measure.restrict_mono_set _ hKU) (hbd (ha j))⟩) hlim
  have hu : good u := by
    refine ⟨hus, ?_, ?_⟩
    · filter_upwards [hlim, ae_all_iff.mpr (fun j => (ha j).2.1)] with z hz hl
      exact ge_of_tendsto hz (Eventually.of_forall hl)
    · filter_upwards [hlim, ae_all_iff.mpr (fun j => (ha j).2.2)] with z hz hl
      exact le_of_tendsto hz (Eventually.of_forall hl)
  have hjlim : Tendsto (fun j => mass (a j)) atTop (𝓝 (mass u)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C) (fun j => hm (ha j))
      (integrable_const _) (fun j => (hbd (ha j)).mono fun _ hz =>
        (Real.norm_eq_abs _).trans_le hz) hlim
  have huinf : mass u = sInf S := by
    apply le_antisymm _ (csInf_le hSb ⟨u, hu, rfl⟩)
    have hlim' : Tendsto (fun j => sInf S + e j) atTop (𝓝 (sInf S)) := by
      simpa only [add_zero] using tendsto_const_nhds.add helim
    apply le_of_tendsto_of_tendsto' hjlim hlim'
    intro j
    exact (integral_mono (hi (ha j)) (hi (hw j)) (haw j)).trans (hmass j).le
  refine ⟨u, hus, hu.2.1, ?_⟩
  intro q hq hψq
  let q' : BoundedLimitPoint n → ℝ := fun z => min (q z) C
  have hq' : good q' :=
    ⟨weak_supersolution_min (ν := ν) (Λ := Λ) hq hcand.1,
      (hψq.and hcand.2.1).mono (fun _ hz => le_min hz.1 hz.2),
      Eventually.of_forall fun _ => min_le_right _ _⟩
  let m := fun z => min (u z) (q' z)
  have hmm : good m := hmin hu hq'
  have hmle : ∀ z, m z ≤ u z := fun _ => min_le_left _ _
  have hei : Integrable (u - m) μ := (hi hu).sub (hi hmm)
  have he0 : ∫ z, (u - m) z ∂μ = 0 := by
    simp only [Pi.sub_apply, integral_sub (hi hu) (hi hmm)]
    change mass u - mass m = 0
    have h₁ : sInf S ≤ mass m := csInf_le hSb ⟨m, hmm, rfl⟩
    have h₂ : mass m ≤ mass u := integral_mono (hi hmm) (hi hu) hmle
    linarith only [huinf, h₁, h₂]
  have heq := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun z => sub_nonneg.mpr (hmle z)) hei).mp he0
  filter_upwards [heq] with z hz
  have hz' : u z = m z := sub_eq_zero.mp hz
  exact hz'.le.trans ((min_le_right (u z) (q' z)).trans (min_le_left _ _))

open Equation.Internal.LocalEnergy.Weak (downwardStep)

/-- Adding a spatially constant upward step contributes a nonnegative time atom. -/
private theorem weak_supersolution_with_add_upward_step {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    {A : StructureOperator n} [IsPStructure p ν Λ A]
    {D : Set (Space n)} {b c : ℝ} {w : BoundedLimitPoint n → ℝ} {G : BoundedLimitVectorField n}
    (hw : PParabolic.Coefficient.IsWeakSupersolutionWith p A (spaceTimeCylinder D b c) w G)
    (s L : ℝ) (hL : 0 ≤ L) :
    PParabolic.Coefficient.IsWeakSupersolutionWith p A (spaceTimeCylinder D b c)
      (fun z => w z + downwardStep s 0 L z) G := by
  let V := spaceTimeCylinder D b c
  let r : BoundedLimitPoint n → ℝ := downwardStep s 0 L
  have hr := Equation.Internal.LocalEnergy.Weak.hasLocalEnergy_downwardStep (n := n) p D b c s 0 L
  have hrraw : HasEnergyOnOpen p V r 0 := by
    refine ⟨?_, aestronglyMeasurable_const, ?_⟩
    · rw [← cylinder_measure_eq]
      exact hr.value_aestronglyMeasurable
    · intro E hE hcE a d had hEV
      by_cases hne : E.Nonempty
      · obtain ⟨x, hx⟩ := hne
        have hleft : (x,a) ∈ closure E ×ˢ Icc a d := ⟨subset_closure hx, left_mem_Icc.mpr had.le⟩
        have hright : (x,d) ∈ closure E ×ˢ Icc a d := ⟨subset_closure hx, right_mem_Icc.mpr had.le⟩
        exact hr.localEnergy E hE hcE (fun y hy => by
          have hy' : (y,a) ∈ closure E ×ˢ Icc a d := ⟨hy, left_mem_Icc.mpr had.le⟩
          exact (hEV hy').1)
          a d (hEV hleft).2.1 had (hEV hright).2.2
      · have : E = ∅ := not_nonempty_iff_eq_empty.mp hne
        subst E
        refine ⟨?_, MemLp.zero, ?_⟩
        · simp only [cylinderMeasure, Measure.restrict_empty, Measure.zero_prod]
          exact memLp_measure_zero
        · filter_upwards with τ
          exact Equation.Internal.LocalEnergy.Weak.weakGradient_const ∅ (r (0,τ))
  have hsRaw : HasEnergyOnOpen p V (fun z => w z + r z) G := by
    refine ⟨hw.1.rawEnergy.1.add hrraw.1, hw.1.rawEnergy.2.1, ?_⟩
    intro E hE hcE a d had hEV
    simpa only [Pi.zero_apply, add_zero] using HasEnergyOn.Internal.add_raw hE
      (hcE.isBounded.subset subset_closure)
      (hw.1.rawEnergy.2.2 E hE hcE a d had hEV) (hrraw.2.2 E hE hcE a d had hEV)
  refine ⟨WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hw.1.isOpen hsRaw MemLp.zero, ?_⟩
  intro φ hφ
  let f := fun z => -r z * testTimeDerivative φ.val z
  have hfcont : Continuous (testTimeDerivative φ.val) :=
    ((φ.property.1.of_le (by simp) : ContDiff ℝ 1 φ.val).continuous_fderiv (by simp)).clm_apply
      continuous_const
  have hfcomp : HasCompactSupport (testTimeDerivative φ.val) :=
    φ.property.2.1.fderiv_apply ℝ (0, 1)
  have hrm : Measurable r :=
    measurable_const.add ((measurable_const.indicator measurableSet_Iic).comp measurable_snd)
  have hrB (z : BoundedLimitPoint n) : ‖r z‖ ≤ L := by
    by_cases hz : z.2 ≤ s
    · simp [r, downwardStep, hz, hL]
    · simp [r, downwardStep, hz, abs_of_nonneg hL]
  have hfi : Integrable f volume := by
    refine ((hfcont.integrable_of_hasCompactSupport hfcomp).norm.const_mul L).mono'
      (hrm.neg.aestronglyMeasurable.mul hfcont.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun z => by
      rw [show f z = -r z * testTimeDerivative φ.val z from rfl, norm_mul, norm_neg]
      exact mul_le_mul_of_nonneg_right (hrB z) (norm_nonneg _)
  have hoff (z : BoundedLimitPoint n) (hz : z ∉ V) : f z = 0 := by
    simp [f, testTimeDerivative, fderiv_of_notMem_tsupport ℝ (fun ht => hz (φ.property.2.2 ht))]
  have hfpos : 0 ≤ ∫ z in V, f z := by
    rw [Measure.volume_eq_prod] at hfi
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hoff, Measure.volume_eq_prod, integral_prod _ hfi]
    apply integral_nonneg
    intro x
    change 0 ≤ ∫ t, -downwardStep s 0 L (x,t) * testTimeDerivative φ.val (x,t)
    rw [Equation.Internal.LocalEnergy.Weak.integral_downwardStep_time_derivative φ.property.1 φ.property.2.1]
    simpa only [zero_sub, neg_neg] using mul_nonneg hL (hφ (x,s))
  have heq : weakIntegrand A (fun z => w z + r z) G φ = fun z =>
      weakIntegrand A w G φ z + f z := by
    funext z
    simp only [weakIntegrand, f]
    ring
  change (∫ z in V, (0 : ℝ) * φ.val z) ≤ ∫ z in V, weakIntegrand A (fun z => w z + r z) G φ z
  rw [heq, integral_add (hw.1.integrableTests φ) (hfi.mono_measure Measure.restrict_le_self)]
  simp only [zero_mul, integral_zero] at *
  exact add_nonneg (by simpa only [Pi.zero_apply, zero_mul, integral_zero] using hw.2 φ hφ) hfpos

/-- A compactly supported correction inside one cylinder extends with its
actual spatial gradient. Spatial zero extension is performed on each slice. -/
private theorem compact_correction_energy {n : ℕ} {p : Exponent}
    {E : Set (Space n)} (hE : IsOpen E) (hEb : Bornology.IsBounded E)
    {s t : ℝ} {K : Set (BoundedLimitPoint n)}
    (hK : IsCompact K) (hKQ : K ⊆ spaceTimeCylinder E s t)
    {f : BoundedLimitPoint n → ℝ} {G : BoundedLimitVectorField n}
    (hf : Function.support f ⊆ K) (hG : Function.support G ⊆ K)
    (h : HasEnergyOn p E s t f G) (U : Set (BoundedLimitPoint n)) :
    HasEnergyOnOpen p U f G := by
  classical
  let Q := spaceTimeCylinder E s t
  have hQ : MeasurableSet Q := hE.measurableSet.prod measurableSet_Ioo
  have hfm : MemLp f p.q volume := by
    have hl := h.value_memLp
    rw [cylinder_measure_eq, ← memLp_indicator_iff_restrict hQ.nullMeasurableSet] at hl
    rwa [indicator_eq_self.mpr (hf.trans hKQ)] at hl
  have hGm : MemLp G p.q volume := by
    have hl := h.gradient_memLp
    rw [cylinder_measure_eq, ← memLp_indicator_iff_restrict hQ.nullMeasurableSet] at hl
    rwa [indicator_eq_self.mpr (hG.trans hKQ)] at hl
  refine ⟨hfm.aestronglyMeasurable.mono_measure Measure.restrict_le_self, hGm.aestronglyMeasurable.mono_measure Measure.restrict_le_self, ?_⟩
  intro D hD hcD a b hab hDU
  have hm : cylinderMeasure D a b ≤ volume := by
    rw [cylinder_measure_eq]
    exact Measure.restrict_le_self
  refine ⟨hfm.mono_measure hm, hGm.mono_measure hm, ?_⟩
  let : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr hEb.measure_lt_top.ne
  have hae : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Ioo s t →
      FunctionSpaces.HasWeakGradientOn E (fun x => f (x,r)) (fun x i => G (x,r) i) ∧
        MemLp (fun x => f (x,r)) p.q (volume.restrict E) ∧
        MemLp (fun x => G (x,r)) p.q (volume.restrict E) :=
    (ae_restrict_iff' measurableSet_Ioo).mp
      (h.weakGradient.and ((Analysis.Internal.ae_memLp_sections p h.value_memLp).and
        (Analysis.Internal.ae_memLp_sections p h.gradient_memLp)))
  filter_upwards [ae_mono Measure.restrict_le_self hae] with r hr
  by_cases hrt : r ∈ Ioo s t
  · obtain ⟨hrw, hrf, hrG⟩ := hr hrt
    let W : FunctionSpaces.W1pFunction E p.q :=
      ⟨fun x => f (x,r), fun x i => G (x,r) i, hrf, fun i => hrG.eval_piLp i, hrw⟩
    let Z := Prod.fst '' K
    have hZE : Z ⊆ E := by rintro x ⟨z, hz, rfl⟩; exact (hKQ hz).1
    have hz := FunctionSpaces.Internal.CompactSobolev.weakGradient_zeroExtension p hE
      (hK.image continuous_fst) hZE W
      (Eventually.of_forall fun x hx => Function.notMem_support.mp (fun h => hx ⟨(x,r), hf h, rfl⟩))
    have hfv : E.indicator W.toFun = fun x => f (x,r) := by
      apply indicator_eq_self.mpr
      exact fun _ hx => (hKQ (hf hx)).1
    have hGv : (fun x i => E.indicator (fun y => W.grad y i) x) = fun x i => G (x,r) i := by
      funext x i
      by_cases hx : x ∈ E
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx, Function.notMem_support.mp (fun h => hx (hKQ (hG h)).1)]
        rfl
    rw [hfv, hGv] at hz
    exact FunctionSpaces.Internal.CompactSobolev.weakGradient_mono (subset_univ D) hz
  · have hfz : (fun x => f (x,r)) = fun _ => 0 := by
      funext x
      exact Function.notMem_support.mp (fun hz => hrt (hKQ (hf hz)).2)
    have hGz : (fun x i => G (x,r) i) = fun _ _ => 0 := by
      funext x i
      rw [Function.notMem_support.mp (fun hz => hrt (hKQ (hG hz)).2)]
      rfl
    rw [hfz, hGz]
    exact Equation.Internal.LocalEnergy.Weak.weakGradient_const D 0

/-- If the strict active set has compact closure in the box, the two open
weak signs paste by extending the supported spatial correction. -/
private theorem compact_replacement {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    {A : StructureOperator n} [IsPStructure p ν Λ A]
    {U : Set (BoundedLimitPoint n)} {D : Set (Space n)} (hD : IsOpen D) {b c : ℝ} (hbc : b < c)
    {u q : BoundedLimitPoint n → ℝ} {Ju Jq : BoundedLimitVectorField n}
    (hu : PParabolic.Coefficient.IsWeakSupersolutionWith p A U u Ju)
    (hq : PParabolic.Coefficient.IsWeakSupersolutionWith p A (spaceTimeCylinder D b c) q Jq)
    (hQU : spaceTimeCylinder D b c ⊆ U)
    {K : Set (BoundedLimitPoint n)} (hK : IsCompact K) (hKQ : K ⊆ spaceTimeCylinder D b c)
    (hactive : ∀ z ∈ spaceTimeCylinder D b c, q z < u z → z ∈ K) :
    PParabolic.Coefficient.IsWeakSupersolution p A U
      (parabolicModification (spaceTimeCylinder D b c) u (fun z => min (q z) (u z))) := by
  classical
  let Q := spaceTimeCylinder D b c
  have hQ : IsOpen Q := hD.prod isOpen_Ioo
  let v := -u
  let w := -q
  let Gv := -Ju
  let Gw := -Jq
  have hv : PParabolic.Coefficient.IsWeakSubsolutionWith p A U v Gv :=
    by simpa only [v, Gv, neg_zero] using hu.neg (ν := ν) (Λ := Λ)
  have hw : PParabolic.Coefficient.IsWeakSubsolutionWith p A Q w Gw :=
    by simpa only [w, Gw, neg_zero] using hq.neg (ν := ν) (Λ := Λ)
  let m := fun z => max (w z) (v z)
  let J := fun z => if v z < w z then Gw z else Gv z
  have hm : PParabolic.Coefficient.IsWeakSubsolutionWith p A Q m J :=
    weakSubsolutionWith_max (ν := ν) (Λ := Λ) hw (hv.restrict hQ hQU)
  let f := Q.indicator (fun z => m z - v z)
  let G := Q.indicator (fun z => J z - Gv z)
  have hf (z : BoundedLimitPoint n) (hz : z ∉ K) : f z = 0 := by
    by_cases hzQ : z ∈ Q
    · have h : w z ≤ v z := le_of_not_gt fun hh =>
        hz (hactive z hzQ (neg_lt_neg_iff.mp hh))
      simp [f, hzQ, m, max_eq_right h]
    · exact indicator_of_notMem hzQ _
  have hG (z : BoundedLimitPoint n) (hz : z ∉ K) : G z = 0 := by
    by_cases hzQ : z ∈ Q
    · have h : ¬v z < w z := fun hh => hz (hactive z hzQ (neg_lt_neg_iff.mp hh))
      simp [G, hzQ, J, h]
    · exact indicator_of_notMem hzQ _
  obtain ⟨E, hE, hEc, hED, a, d, hba, had, hdc, hKE⟩ :=
    Equation.Internal.LocalEnergy.Weak.exists_enclosing_subcylinder hD hbc (K := K) hK hKQ
  have hEQ : closure E ×ˢ Icc a d ⊆ Q := fun _ hz =>
    ⟨hED hz.1, hba.trans_le hz.2.1, hz.2.2.trans_lt hdc⟩
  have hEsub := (Set.prod_mono (s₁ := E) subset_closure Ioo_subset_Icc_self).trans hEQ
  have h0 := (hm.1.rawEnergy.sub (hv.restrict hQ hQU).1.rawEnergy).2.2 E hE hEc a d had hEQ
  have hEraw : HasEnergyOn p E a d f G := by
    apply HasEnergyOn.Internal.congr_ae (h := h0)
    · rw [cylinder_measure_eq]
      filter_upwards [ae_restrict_mem (hE.measurableSet.prod measurableSet_Ioo)] with z hz
      exact (indicator_of_mem (hEsub hz) (fun y => m y - v y)).symm
    · rw [cylinder_measure_eq]
      filter_upwards [ae_restrict_mem (hE.measurableSet.prod measurableSet_Ioo)] with z hz
      exact (indicator_of_mem (hEsub hz) (fun y => J y - Gv y)).symm
  have hraw := compact_correction_energy hE (hEc.isBounded.subset subset_closure) hK hKE
    (fun z hz => by by_contra hn; exact hz (hf z hn))
    (fun z hz => by by_contra hn; exact hz (hG z hn)) hEraw U
  let P := fun z => v z + f z
  let H := fun z => Gv z + G z
  have hPraw : HasEnergyOnOpen p U P H := by
    refine ⟨hv.1.rawEnergy.1.add hraw.1, hv.1.rawEnergy.2.1.add hraw.2.1, ?_⟩
    intro V hV hcV α β hαβ hVU
    exact HasEnergyOn.Internal.add_raw hV (hcV.isBounded.subset subset_closure)
      (hv.1.rawEnergy.2.2 V hV hcV α β hαβ hVU) (hraw.2.2 V hV hcV α β hαβ hVU)
  have hd : WeakData p A U P H 0 :=
    WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hv.1.isOpen hPraw MemLp.zero
  have hPQ : EqOn P m Q := fun z hz => by simp [P, f, hz]
  have hHQ : EqOn H J Q := fun z hz => by simp [H, G, hz]
  let V : Bool → Set (BoundedLimitPoint n) := fun i => if i then Q else U \ K
  have ho : ∀ i, IsOpen (V i) := by
    intro i
    cases i
    · exact hv.1.isOpen.sdiff hK.isClosed
    · exact hQ
  have hs : ∀ i, V i ⊆ U := by
    intro i
    cases i
    · exact sdiff_subset
    · exact hQU
  have hP : PParabolic.Coefficient.IsWeakSubsolutionWith p A U P H := by
    refine weakSign_of_open_cover hd V ho hs ?_ ?_
    · intro z hz
      by_cases hzK : z ∈ K
      · exact mem_iUnion.mpr ⟨true, hKQ hzK⟩
      · exact mem_iUnion.mpr ⟨false, hz, hzK⟩
    · intro i φ hφ
      cases i
      · have hv' := (hv.restrict (ho false) (hs false)).2 φ hφ
        simp only [Pi.zero_apply, zero_mul, integral_zero] at hv'
        refine le_trans (le_of_eq (integral_congr_ae ?_)) hv'
        filter_upwards [ae_restrict_mem (ho false).measurableSet] with z hz
        change z ∈ U \ K at hz
        simp only [weakIntegrand, P, H, hf z hz.2, hG z hz.2, add_zero]
      · have hm' := hm.2 φ hφ
        simp only [Pi.zero_apply, zero_mul, integral_zero] at hm'
        refine le_trans (le_of_eq (integral_congr_ae ?_)) hm'
        filter_upwards [ae_restrict_mem hQ.measurableSet] with z hz
        simp only [weakIntegrand, hPQ hz, hHQ hz]
  have hneg := hP.neg (ν := ν) (Λ := Λ)
  have heq : -P = parabolicModification Q u (fun z => min (q z) (u z)) := by
    funext z
    by_cases hz : z ∈ Q
    · simp only [parabolicModification, Set.piecewise, if_pos hz, Pi.neg_apply, hPQ hz, m, w, v]
      rcases le_total (q z) (u z) with hqu | huq
      · rw [max_eq_left (neg_le_neg hqu), neg_neg, min_eq_left hqu]
      · rw [max_eq_right (neg_le_neg huq), neg_neg, min_eq_right huq]
    · simp [parabolicModification, Set.piecewise, P, f, hz, v]
  rw [heq, neg_zero] at hneg
  exact ⟨_, hneg⟩

/-- KKP Lemma 3.6 with continuous traces on the closed replacement box.
A strict height shift and an upward step below the terminal face confine each
approximation to a compact active set in the open box. -/
private theorem ordered_weak_pasting_locally_bounded {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (U : Set (Space n × ℝ)) (hU : IsOpen U) (lo hi : Space n) (b c : ℝ)
    (hbc : b < c) (_hbox : ∀ i, lo i < hi i) (hQU : comparisonBox lo hi b c ⊆ U)
    (u h : Space n × ℝ → ℝ)
    (hu : PParabolic.Coefficient.IsWeakSupersolution p A U u)
    (hh : PParabolic.Coefficient.IsWeakSupersolution p A (comparisonBox lo hi b c) h)
    (huc : ContinuousOn u U)
    (hucQ : ContinuousOn u (closure (comparisonBox lo hi b c)))
    (hhc : ContinuousOn h (closure (comparisonBox lo hi b c)))
    (hbu : ∃ M : ℝ, ∀ z ∈ comparisonBox lo hi b c, |u z| ≤ M)
    (hbh : ∃ M : ℝ, ∀ z ∈ comparisonBox lo hi b c, |h z| ≤ M)
    (hord : ∀ z ∈ comparisonBox lo hi b c, h z ≤ u z)
    (htrace : EqOn h u (comparisonBoundary lo hi b c)) :
    PParabolic.Coefficient.IsWeakSupersolution p A U
      (parabolicModification (spatialBox lo hi ×ˢ Ioc b c) u h) := by
  classical
  let D := spatialBox lo hi
  let Q := spaceTimeCylinder D b c
  have hD : IsOpen D := Equation.Internal.Comparison.spatialBox_isOpen lo hi
  have hC : IsCompact (closure Q) := by
    change IsCompact (closure (D ×ˢ Ioo b c))
    rw [closure_prod_eq, closure_Ioo hbc.ne]
    exact (Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).prod isCompact_Icc
  have hcl : closure Q = closure D ×ˢ Icc b c := by
    change closure (D ×ˢ Ioo b c) = _
    rw [closure_prod_eq, closure_Ioo hbc.ne]
  obtain ⟨M, huM⟩ := hbu
  obtain ⟨N, hhN⟩ := hbh
  obtain ⟨Ju, hu⟩ := hu
  obtain ⟨Jh, hh⟩ := hh
  let B := max M 0 + max N 0
  have hB : 0 ≤ B := add_nonneg (le_max_right _ _) (le_max_right _ _)
  let e (j : ℕ) : ℝ := ((j : ℝ) + 1)⁻¹
  have he (j : ℕ) : 0 < e j := inv_pos.mpr (by positivity)
  have helim : Tendsto e atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  let s (j : ℕ) := c - e j
  have hsc (j : ℕ) : s j < c := sub_lt_self _ (he j)
  let q (j : ℕ) (z : BoundedLimitPoint n) := h z + e j + downwardStep (s j) 0 B z
  let v (j : ℕ) := parabolicModification Q u (fun z => min (q j z) (u z))
  have hr (j : ℕ) (z : BoundedLimitPoint n) :
      downwardStep (s j) 0 B z = if z.2 ≤ s j then 0 else B := by
    by_cases hz : z.2 ≤ s j <;> simp [downwardStep, hz]
  have hqsuper (j : ℕ) : PParabolic.Coefficient.IsWeakSupersolutionWith p A Q (q j) Jh :=
    weak_supersolution_with_add_upward_step (ν := ν) (Λ := Λ) (hh.add_const (e j)) (s j) B hB
  have hvs (j : ℕ) : PParabolic.Coefficient.IsWeakSupersolution p A U (v j) := by
    let K := {z ∈ closure Q | h z + e j ≤ u z} ∩ {z | z.2 ≤ s j}
    have hKclosed : IsClosed K :=
      (isClosed_closure.isClosed_le (hhc.add continuousOn_const) hucQ).inter
        (isClosed_le continuous_snd continuous_const)
    have hK : IsCompact K := hC.of_isClosed_subset hKclosed (fun _ hz => hz.1.1)
    have hKQ : K ⊆ Q := by
      intro z hz
      have hzcl := hz.1.1
      rw [hcl] at hzcl
      have hbad : z ∉ comparisonBoundary lo hi b c := by
        intro hzB
        have h_eq := htrace hzB
        linarith only [hz.1.2, h_eq, he j]
      have hfront : z.1 ∉ frontier D := by
        intro hh
        apply hbad
        rw [comparisonBoundary_eq_parabolicBoundary]
        exact Or.inr ⟨hh, hzcl.2⟩
      have hbot : z.2 ≠ b := by
        intro heq
        apply hbad
        rw [comparisonBoundary_eq_parabolicBoundary]
        exact Or.inl ⟨hzcl.1, heq⟩
      have hsp : z.1 ∈ D := by
        by_contra hn
        exact hfront (by rw [hD.frontier_eq]; exact ⟨hzcl.1, hn⟩)
      exact ⟨hsp, lt_of_le_of_ne hzcl.2.1 (Ne.symm hbot), hz.2.trans_lt (hsc j)⟩
    refine compact_replacement (ν := ν) (Λ := Λ) hD hbc hu (hqsuper j) hQU hK hKQ ?_
    intro z hz hlt
    have htime : z.2 ≤ s j := by
      by_contra hn
      have huM' := (le_abs_self (u z)).trans (huM z hz)
      have hhN' := (neg_abs_le (h z)).trans' (neg_le_neg (hhN z hz))
      have hMN : M + N ≤ B := add_le_add (le_max_left _ _) (le_max_left _ _)
      have hh' := he j
      rw [show q j z = h z + e j + B by simp [q, hr, hn]] at hlt
      linarith only [hlt, huM', hhN', hMN, hh']
    exact ⟨⟨subset_closure hz, by simpa only [q, hr, if_pos htime, add_zero] using hlt.le⟩, htime⟩
  have hvB (j : ℕ) (z : BoundedLimitPoint n) (hz : z ∈ Q) : |v j z| ≤ B := by
    have huB : |u z| ≤ B := (huM z hz).trans
      (by dsimp only [B]; linarith only [le_max_left M 0, le_max_right N 0])
    have hhB : |h z| ≤ B := (hhN z hz).trans
      (by dsimp only [B]; linarith only [le_max_left N 0, le_max_right M 0])
    have hq₀ : h z ≤ q j z := by
      have hs₀ : 0 ≤ downwardStep (s j) 0 B z := by
        rw [hr]
        split_ifs
        · exact le_rfl
        · exact hB
      dsimp only [q]
      linarith only [he j, hs₀]
    simp only [v, parabolicModification, Set.piecewise, if_pos hz]
    exact abs_le.mpr ⟨le_min ((abs_le.mp hhB).1.trans hq₀) (abs_le.mp huB).1,
      (min_le_right _ _).trans (abs_le.mp huB).2⟩
  refine bounded_weak_supersolution_limit hn p ν Λ A U hU v _ hvs ?_ ?_
  · intro K hKU hK
    obtain ⟨L, hL⟩ := hK.bddAbove_image (huc.mono hKU).norm
    refine ⟨max B L, fun j => (ae_restrict_mem hK.measurableSet).mono ?_⟩
    intro z hz
    by_cases hzQ : z ∈ Q
    · exact (hvB j z hzQ).trans (le_max_left B L)
    · rw [show v j z = u z by simp only [v, parabolicModification, Set.piecewise, if_neg hzQ],
        ← Real.norm_eq_abs]
      exact (hL ⟨z, hz, rfl⟩).trans (le_max_right B L)
  · have hnull : ∀ᵐ z ∂(volume : Measure (BoundedLimitPoint n)), z.2 ≠ c := by
      rw [ae_iff]
      have heq : {z : BoundedLimitPoint n | ¬ z.2 ≠ c} = univ ×ˢ ({c} : Set ℝ) := by
        ext z
        simp
      rw [heq, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero]
    filter_upwards [ae_mono Measure.restrict_le_self hnull] with z hzc
    let P := D ×ˢ Ioc b c
    have hPQ : z ∈ P ↔ z ∈ Q := by
      constructor
      · intro hz
        exact ⟨hz.1, hz.2.1, lt_of_le_of_ne hz.2.2 hzc⟩
      · intro hz
        exact ⟨hz.1, hz.2.1, hz.2.2.le⟩
    change Tendsto (fun j => v j z) atTop (𝓝 (parabolicModification P u h z))
    by_cases hz : z ∈ Q
    · simp only [parabolicModification, Set.piecewise, if_pos (hPQ.mpr hz)]
      have hs : Tendsto s atTop (𝓝 c) := by
        simpa only [s, sub_zero] using tendsto_const_nhds.sub helim
      have hl : Tendsto (fun j => h z + e j) atTop (𝓝 (h z)) := by
        simpa only [add_zero] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => h z) atTop (𝓝 (h z))).add helim
      have hlim : Tendsto (fun j => min (h z + e j) (u z)) atTop (𝓝 (h z)) := by
        have huc' : Tendsto (fun _ : ℕ => u z) atTop (𝓝 (u z)) := tendsto_const_nhds
        simpa only [min_eq_left (hord z hz)] using hl.min huc'
      apply hlim.congr'
      filter_upwards [hs.eventually (lt_mem_nhds hz.2.2)] with j hj
      simp only [v, parabolicModification, Set.piecewise, if_pos hz, q, hr, if_pos hj.le, add_zero]
    · simp only [parabolicModification, Set.piecewise, if_neg (mt hPQ.mp hz)]
      have hvz : (fun j => v j z) = fun _ => u z := by
        funext j
        simp only [v, parabolicModification, Set.piecewise, if_neg hz]
      rw [hvz]
      exact tendsto_const_nhds


/-- KKP Lemma 3.6 with a compact box and an interior terminal face. -/
theorem ordered_weak_pasting {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (U : Set (Space n × ℝ)) (hU : IsOpen U) (lo hi : Space n) (b c : ℝ)
    (hbc : b < c) (_hbox : ∀ i, lo i < hi i) (hsub : closure (comparisonBox lo hi b c) ⊆ U)
    (u h : Space n × ℝ → ℝ)
    (hu : PParabolic.Coefficient.IsWeakSupersolution p A U u)
    (hh : PParabolic.Coefficient.IsWeakSupersolution p A (comparisonBox lo hi b c) h)
    (huc : ContinuousOn u U) (hhc : ContinuousOn h (closure (comparisonBox lo hi b c)))
    (hbu : ∃ M : ℝ, ∀ z ∈ U, |u z| ≤ M)
    (hbh : ∃ M : ℝ, ∀ z ∈ comparisonBox lo hi b c, |h z| ≤ M)
    (hord : ∀ z ∈ comparisonBox lo hi b c, h z ≤ u z)
    (htrace : EqOn h u (comparisonBoundary lo hi b c)) :
    PParabolic.Coefficient.IsWeakSupersolution p A U
      (parabolicModification (spatialBox lo hi ×ˢ Ioc b c) u h) := by
  obtain ⟨M, hM⟩ := hbu
  exact ordered_weak_pasting_locally_bounded hn p ν Λ A U hU lo hi b c hbc _hbox
    (subset_closure.trans hsub) u h hu hh huc (huc.mono hsub) hhc
    ⟨M, fun z hz => hM z (hsub (subset_closure hz))⟩ hbh hord htrace

/-- An ordered homogeneous replacement preserves the local weak supersolution
inequality across the compact box, including its terminal face. -/
theorem ordered_obstacle_mixed_paste {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (U : Set (Space n × ℝ)) (hU : IsOpen U) (lo hi : Space n) (b c : ℝ)
    (hbc : b < c) (hbox : ∀ i, lo i < hi i) (hsub : closure (comparisonBox lo hi b c) ⊆ U)
    (u h : Space n × ℝ → ℝ)
    (hu : ContinuousOn u U) (hs : PParabolic.Coefficient.IsWeakSupersolution p A U u)
    (hh : ContinuousOn h (closure (comparisonBox lo hi b c)))
    (he : PParabolic.Coefficient.IsWeakSolution p A (comparisonBox lo hi b c) h)
    (hb : EqOn h u (comparisonBoundary lo hi b c))
    (hord : ∀ z ∈ comparisonBox lo hi b c, h z ≤ u z) :
    PParabolic.Coefficient.IsWeakSupersolution p A U
      (parabolicModification (spatialBox lo hi ×ˢ Ioc b c) u h) := by
  obtain ⟨G, hG⟩ := he
  have hC : IsCompact (closure (comparisonBox lo hi b c)) := by
    rw [Equation.Internal.Comparison.comparisonBox_closure lo hi hbc]
    exact (Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hC.bddAbove_image (hu.mono hsub).norm
  obtain ⟨N, hN⟩ := hC.bddAbove_image hh.norm
  refine ordered_weak_pasting_locally_bounded hn p ν Λ A U hU lo hi b c hbc hbox
    (subset_closure.trans hsub) u h hs ⟨G, hG.to_super_and_sub.1⟩ hu (hu.mono hsub) hh ⟨M, ?_⟩ ⟨N, ?_⟩ hord hb
  · intro z hz
    rw [← Real.norm_eq_abs]
    exact hM ⟨z, subset_closure hz, rfl⟩
  · intro z hz
    rw [← Real.norm_eq_abs]
    exact hN ⟨z, subset_closure hz, rfl⟩

/-- The nonnegative dissipation in the compact-slab order test leaves a
vanishing positive part on almost every time slice, hence order by continuity. -/
private theorem compact_slab_order {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [hA : IsResolutivityStructure p ν Λ A]
    {U : Set (Space n × ℝ)} (hU : IsOpen U) {D : Set (Space n)} (hD : IsOpen D)
    (hDc : IsCompact (closure D)) {b c : ℝ} (hbc : b < c)
    (hsub : closure (spaceTimeCylinder D b c) ⊆ U)
    {u v : Space n × ℝ → ℝ} {Ju Jv : Space n × ℝ → HilbertVec n}
    (hu : ContinuousOn u U) (hv : ContinuousOn v U)
    (hsu : PParabolic.Coefficient.IsWeakSupersolutionWith p A U u Ju)
    (hsv : PParabolic.Coefficient.IsWeakSubsolutionWith p A U v Jv)
    (ho : ∀ z ∈ parabolicBoundary D b c, v z ≤ u z) {δ : ℝ} (hδ : 0 < δ) :
    ∀ z ∈ spaceTimeCylinder D b c, v z ≤ u z + δ := by
  have ht := local_distributional_positive_part_order_test hn p ν Λ A U hU D hD
    (hDc.isBounded.subset subset_closure) b c hbc hsub u v Ju Jv hu hv hsu hsv δ hδ ho
  have hclosed : closure D ×ˢ Icc b c ⊆ U := by
    rwa [← closure_Ioo hbc.ne, ← closure_prod_eq]
  have hslice : ∀ᵐ t ∂timeMeasure b c, ∀ x ∈ D, v (x,t.val) ≤ u (x,t.val) + δ := by
    filter_upwards [ht] with t ht x hx
    have hdiss : 0 ≤ ∫ z in (spaceTimeCylinder D b t.val) ∩ {z | u z + δ < v z},
        inner ℝ (A z (Jv z) - A z (Ju z)) (Jv z - Ju z) := by
      apply integral_nonneg_of_ae
      filter_upwards [ae_mono Measure.restrict_le_self hA.toIsPStructure.strictMono] with z hz
      by_cases h : Jv z = Ju z
      · simp [h]
      · exact (hz _ _ h).le
    let e := fun y : Space n => positivePart (v (y,t.val) - u (y,t.val) - δ) ^ (2 : ℕ)
    have hcont : ContinuousOn e (closure D) := by
      have hmap : MapsTo (fun y : Space n => (y,t.val)) (closure D) U :=
        fun y hy => hclosed ⟨hy, t.property.1.le, t.property.2.le⟩
      have hp : ContinuousOn (fun y : Space n => v (y,t.val) - u (y,t.val) - δ) (closure D) :=
        ((hv.sub hu).comp (continuous_id.prodMk continuous_const).continuousOn
          hmap).sub (continuousOn_const (c := δ))
      exact (continuous_max.comp_continuousOn (hp.prodMk continuousOn_const)).pow 2
    have hzero : (∫ y in D, e y) = 0 := by
      have hnonneg : 0 ≤ ∫ y in D, e y := integral_nonneg fun y => sq_nonneg _
      exact le_antisymm (by dsimp only [e]; linarith only [ht, hdiss]) hnonneg
    have hae := (integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg
      (positivePart (v (y,t.val) - u (y,t.val) - δ)))
      ((hcont.integrableOn_compact hDc).mono_set subset_closure)).mp hzero
    have he := Measure.eqOn_open_of_ae_eq hae hD (hcont.mono subset_closure)
      continuousOn_const hx
    have hp : positivePart (v (x,t.val) - u (x,t.val) - δ) = 0 :=
      sq_eq_zero_iff.mp (show e x = 0 by exact he)
    have hle := le_max_left (v (x,t.val) - u (x,t.val) - δ) 0
    rw [← positivePart, hp] at hle
    linarith only [hle]
  rintro ⟨x,t⟩ ⟨hx,ht⟩
  let f := fun s : ℝ => max (v (x,s)) (u (x,s) + δ)
  let g := fun s : ℝ => u (x,s) + δ
  have hfg : f =ᵐ[volume.restrict (Ioo b c)] g := by
    apply Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
    filter_upwards [hslice] with s hs
    exact max_eq_right (hs x hx)
  have hmap : MapsTo (fun s : ℝ => (x,s)) (Ioo b c) U :=
    fun s hs => hclosed ⟨subset_closure hx, hs.1.le, hs.2.le⟩
  have hpair : ContinuousOn (fun s : ℝ => (x,s)) (Ioo b c) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hg : ContinuousOn g (Ioo b c) := (hu.comp hpair hmap).add continuousOn_const
  have hf : ContinuousOn f (Ioo b c) :=
    continuous_max.comp_continuousOn ((hv.comp hpair hmap).prodMk hg)
  exact max_eq_right_iff.mp (Measure.eqOn_open_of_ae_eq hfg isOpen_Ioo hf hg ht)

/-- Continuous weak order on a fitted cylinder, including its terminal face.
A positive discrepancy is enclosed in an interior comparison slab, and the
constant shift absorbs the discrepancy on the artificial bottom and sides. -/
theorem continuous_weak_cylinder_order {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A] (F : FittedBoxes n)
    (b c : ℝ) (hbc : b < c) (u v : Space n × ℝ → ℝ)
    (hu : ContinuousOn u (closure (spaceTimeCylinder F.base b c)))
    (hv : ContinuousOn v (closure (spaceTimeCylinder F.base b c)))
    (hsu : PParabolic.Coefficient.IsWeakSupersolution p A (spaceTimeCylinder F.base b c) u)
    (hsv : PParabolic.Coefficient.IsWeakSubsolution p A (spaceTimeCylinder F.base b c) v)
    (ho : ∀ z ∈ parabolicBoundary F.base b c, v z ≤ u z) :
    ∀ z ∈ closure (spaceTimeCylinder F.base b c), v z ≤ u z := by
  let D := F.base
  let U := spaceTimeCylinder D b c
  have hD : IsOpen D :=
    isOpen_iUnion fun i => Equation.Internal.Comparison.spatialBox_isOpen (F.lo i) (F.hi i)
  have hDc : IsCompact (closure D) := by
    rw [show D = F.base from rfl, FittedBoxes.base, closure_iUnion_of_finite]
    exact isCompact_iUnion fun i =>
      Equation.Internal.Comparison.spatialBox_closure_isCompact (F.lo i) (F.hi i)
  have hclU : closure U = closure D ×ˢ Icc b c := by
    change closure (D ×ˢ Ioo b c) = _
    rw [closure_prod_eq, closure_Ioo hbc.ne]
  have huC : ContinuousOn u (closure D ×ˢ Icc b c) := hclU ▸ hu
  have hvC : ContinuousOn v (closure D ×ˢ Icc b c) := hclU ▸ hv
  refine le_on_closure (s := U) ?_ hv hu
  intro z hz
  by_contra! hbad
  let δ := (v z - u z) / 3
  have hδ : 0 < δ := div_pos (sub_pos.mpr hbad) (by norm_num)
  have hDb := hDc.isBounded.subset subset_closure
  let K := (closure D ×ˢ Icc b c) ∩ (fun y => v y - u y) ⁻¹' Ici δ
  obtain ⟨hK, hKD⟩ :=
    Supersolutions.Internal.Comparison.positive_discrepancy_compact D hD hDb b c
      v u hvC huC ho δ hδ
  obtain ⟨V, hV, hKV, hVD, hVc⟩ :=
    exists_open_between_and_isCompact_closure (hK.image continuous_fst) hD
      (show Prod.fst '' K ⊆ D by
        rintro x ⟨y, hy, hxy⟩
        rw [← hxy]
        exact (hKD hy).1)
  have hzK : z ∈ K := ⟨⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩,
    show δ ≤ v z - u z by dsimp [δ]; linarith only [hbad]⟩
  obtain ⟨s, hbs, _, hs⟩ :=
    Supersolutions.Internal.Comparison.exists_positive_discrepancy_bottom_gap D hD hDb b c
      hbc v u hvC huC ho δ hδ
  let a := (b + min s z.2) / 2
  let d := (z.2 + c) / 2
  have hba : b < a := by dsimp [a]; linarith only [lt_min hbs hz.2.1]
  have has : a ≤ s := by dsimp [a]; linarith only [hbs, min_le_left s z.2]
  have haz : a < z.2 := by dsimp [a]; linarith only [hz.2.1, min_le_right s z.2]
  have hzd : z.2 < d := by dsimp [d]; linarith only [hz.2.2]
  have hdc : d < c := by dsimp [d]; linarith only [hz.2.2]
  have had := haz.trans hzd
  have hcl : closure (spaceTimeCylinder V a d) ⊆ U := by
    change closure (V ×ˢ Ioo a d) ⊆ D ×ˢ Ioo b c
    rw [closure_prod_eq, closure_Ioo had.ne]
    exact fun y hy => ⟨hVD hy.1, hba.trans_le hy.2.1, hy.2.2.trans_lt hdc⟩
  have hord : ∀ y ∈ parabolicBoundary V a d, v y ≤ u y + δ := by
    rintro y (⟨hy, hya⟩ | ⟨hy, hyt⟩)
    · have hya' : y.2 = a := hya
      have hsmall := hs y ⟨subset_closure (hVD hy), hya' ▸ hba.le, hya' ▸ has⟩
      linarith only [hsmall]
    · have hnot : y.1 ∉ V := ((hV.frontier_eq ▸ hy) : y.1 ∈ closure V \ V).2
      have hyC : y ∈ closure D ×ˢ Icc b c :=
        ⟨subset_closure (hVD (frontier_subset_closure hy)), hba.le.trans hyt.1,
          hyt.2.trans hdc.le⟩
      by_contra! hgt
      apply hnot
      exact hKV (mem_image_of_mem Prod.fst ⟨hyC, show δ ≤ v y - u y by linarith only [hgt]⟩)
  obtain ⟨Ju, hJu⟩ := hsu
  obtain ⟨Jv, hJv⟩ := hsv
  have htest := compact_slab_order hn p ν Λ A (hD.prod isOpen_Ioo) hV hVc had hcl
    ((hu.mono subset_closure).add continuousOn_const) (hv.mono subset_closure)
    (hJu.add_const δ) hJv hord hδ z ⟨hKV (mem_image_of_mem Prod.fst hzK), haz, hzd⟩
  change v z ≤ (u z + δ) + δ at htest
  dsimp only [δ] at htest
  linarith only [htest, hbad]

/-- A constituent-box replacement preserves the weak subsolution sign and the
parabolic trace, with the replacement's value on the active terminal slice. -/
theorem schwarz_single_modification {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A] (F : FittedBoxes n)
    (b c : ℝ) (hbc : b < c) (v h : Space n × ℝ → ℝ)
    (hv : ContinuousOn v (closure (spaceTimeCylinder F.base b c)))
    (hsub : PParabolic.Coefficient.IsWeakSubsolution p A (spaceTimeCylinder F.base b c) v)
    (i : Fin F.count)
    (hh : ContinuousOn h (closure (comparisonBox (F.lo i) (F.hi i) b c)))
    (hs : PParabolic.Coefficient.IsWeakSolution p A (comparisonBox (F.lo i) (F.hi i) b c) h)
    (hdata : EqOn h v (comparisonBoundary (F.lo i) (F.hi i) b c)) :
    let w := parabolicModification (spatialBox (F.lo i) (F.hi i) ×ˢ Ioc b c) v h
    ContinuousOn w (closure (spaceTimeCylinder F.base b c)) ∧
      PParabolic.Coefficient.IsWeakSubsolution p A (spaceTimeCylinder F.base b c) w ∧
      (∀ z ∈ spaceTimeCylinder F.base b c, v z ≤ w z) ∧
      EqOn w v (parabolicBoundary F.base b c) := by
  classical
  let S := spatialBox (F.lo i) (F.hi i)
  let U := spaceTimeCylinder F.base b c
  let Q := comparisonBox (F.lo i) (F.hi i) b c
  let P := S ×ˢ Ioc b c
  let w := parabolicModification P v h
  have hS : IsOpen S := Equation.Internal.Comparison.spatialBox_isOpen _ _
  have hD : IsOpen F.base :=
    isOpen_iUnion fun j => Equation.Internal.Comparison.spatialBox_isOpen (F.lo j) (F.hi j)
  have hSD : S ⊆ F.base := subset_iUnion (fun j => spatialBox (F.lo j) (F.hi j)) i
  have hQU : Q ⊆ U := fun _ hz => ⟨hSD hz.1, hz.2⟩
  have hvQ := hv.mono (closure_mono hQU)
  have hclU : closure U = closure F.base ×ˢ Icc b c := by
    change closure (F.base ×ˢ Ioo b c) = _
    rw [closure_prod_eq, closure_Ioo hbc.ne]
  have hclQ : closure Q = closure S ×ˢ Icc b c :=
    Equation.Internal.Comparison.comparisonBox_closure _ _ hbc
  have hC : IsCompact (closure Q) := by
    rw [hclQ]
    exact (Equation.Internal.Comparison.spatialBox_closure_isCompact _ _).prod isCompact_Icc
  have hord : ∀ z ∈ Q, v z ≤ h z := by
    let G : FittedBoxes n :=
      ⟨1, fun _ => F.lo i, fun _ => F.hi i, fun _ => F.strict i, by
        intro j x y hxy
        have hxy' : x.2 = y.2 := by
          cases hx : x.2 <;> cases hy : y.2 <;> simp [hx, hy] at hxy ⊢
          · exact ((F.strict i j).ne hxy).elim
          · exact ((F.strict i j).ne hxy.symm).elim
        exact Prod.ext (Subsingleton.elim _ _) hxy'⟩
    have hbase : G.base = S := by
      change (⋃ _ : Fin 1, S) = S
      rw [iUnion_const]
    have hbox : spaceTimeCylinder G.base b c = Q := by rw [hbase]; rfl
    obtain ⟨J, hJ⟩ := hs
    have hsuper : PParabolic.Coefficient.IsWeakSupersolution p A Q h := ⟨J, hJ.to_super_and_sub.1⟩
    intro z hz
    refine continuous_weak_cylinder_order hn p ν Λ A G b c hbc h v
      (hbox.symm ▸ hh) (hbox.symm ▸ hvQ) (hbox.symm ▸ hsuper)
      (hbox.symm ▸ hsub.restrict (hS.prod isOpen_Ioo) hQU) ?_
      z (subset_closure (hbox.symm ▸ hz))
    intro y hy
    rw [hbase, ← comparisonBoundary_eq_parabolicBoundary] at hy
    exact (hdata hy).ge
  change ContinuousOn w (closure U) ∧ PParabolic.Coefficient.IsWeakSubsolution p A U w ∧
    (∀ z ∈ U, v z ≤ w z) ∧ EqOn w v (parabolicBoundary F.base b c)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- On the closed parent cylinder the active set agrees with this open patch.
    let R := S ×ˢ Ioi b
    have hR : IsOpen R := hS.prod isOpen_Ioi
    have hclR : closure R = closure S ×ˢ Ici b := by
      change closure (S ×ˢ Ioi b) = _
      rw [closure_prod_eq, closure_Ioi]
    have hinter : closure U ∩ closure R ⊆ closure Q := by
      rw [hclU, hclR, hclQ]
      rintro z ⟨hzU, hzR⟩
      exact ⟨hzR.1, hzU.2⟩
    have hjoin : ContinuousOn (R.piecewise h v) (closure U) := by
      refine ContinuousOn.piecewise ?_ (hh.mono hinter) (hv.mono inter_subset_left)
      rintro z ⟨hzU, hfront⟩
      have hzQ := hinter ⟨hzU, frontier_subset_closure hfront⟩
      rw [hclQ] at hzQ
      have hnR : z ∉ R := by
        rw [hR.frontier_eq] at hfront
        exact hfront.2
      apply hdata
      rw [comparisonBoundary_eq_parabolicBoundary]
      by_cases hbot : z.2 = b
      · exact Or.inl ⟨hzQ.1, hbot⟩
      · have ht : b < z.2 := lt_of_le_of_ne hzQ.2.1 (Ne.symm hbot)
        have hnS : z.1 ∉ S := fun hx => hnR ⟨hx, ht⟩
        exact Or.inr ⟨by rw [hS.frontier_eq]; exact ⟨hzQ.1, hnS⟩, hzQ.2⟩
    apply hjoin.congr
    intro z hz
    rw [hclU] at hz
    have hmem : z ∈ P ↔ z ∈ R :=
      ⟨fun hzP => ⟨hzP.1, hzP.2.1⟩, fun hzR => ⟨hzR.1, hzR.2, hz.2.2⟩⟩
    simp only [w, parabolicModification, Set.piecewise, hmem]
  · obtain ⟨M, hM⟩ := hC.bddAbove_image hvQ.norm
    obtain ⟨N, hN⟩ := hC.bddAbove_image hh.norm
    obtain ⟨J, hJ⟩ := hs
    have hneg : PParabolic.Coefficient.IsWeakSupersolution p A U
        (parabolicModification P (-v) (-h)) :=
      ordered_weak_pasting_locally_bounded hn p ν Λ A U (hD.prod isOpen_Ioo)
        (F.lo i) (F.hi i) b c hbc (F.strict i) hQU (-v) (-h)
        (by simpa only [neg_zero] using hsub.neg (ν := ν) (Λ := Λ))
        ⟨-J, by simpa only [neg_zero] using hJ.to_super_and_sub.2.neg (ν := ν) (Λ := Λ)⟩
        (hv.neg.mono subset_closure) hvQ.neg hh.neg
        ⟨M, fun z hz => by
          simpa only [Pi.neg_apply, abs_neg, Real.norm_eq_abs] using hM ⟨z, subset_closure hz, rfl⟩⟩
        ⟨N, fun z hz => by
          simpa only [Pi.neg_apply, abs_neg, Real.norm_eq_abs] using hN ⟨z, subset_closure hz, rfl⟩⟩
        (fun z hz => neg_le_neg (hord z hz)) (fun z hz => congrArg Neg.neg (hdata hz))
    have heq : -parabolicModification P (-v) (-h) = w := by
      funext z
      by_cases hz : z ∈ P <;>
        simp only [w, parabolicModification, Set.piecewise, Pi.neg_apply, hz,
          if_true, if_false, neg_neg]
    simpa only [neg_zero, heq] using hneg.neg (ν := ν) (Λ := Λ)
  · intro z hz
    by_cases hzP : z ∈ P
    · simpa only [w, parabolicModification, Set.piecewise, if_pos hzP] using
        hord z ⟨hzP.1, hzP.2.1, hz.2.2⟩
    · simp only [w, parabolicModification, Set.piecewise, if_neg hzP, le_refl]
  · intro z hz
    have hnP : z ∉ P := by
      intro hzP
      rcases hz with ⟨_, ht⟩ | ⟨hx, _⟩
      · exact (ne_of_gt hzP.2.1) ht
      · rw [hD.frontier_eq] at hx
        exact hx.2 (hSD hzP.1)
    simp only [w, parabolicModification, Set.piecewise, if_neg hnP]

/-- Weak homogeneity on an open cover gives weak homogeneity on the whole
domain when the common function is bounded. -/
private theorem weak_solution_of_bounded_open_cover {n : ℕ} (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    {U : Set (Space n × ℝ)} (hU : IsOpen U) (w : Space n × ℝ → ℝ)
    (hbound : ∃ M : ℝ, ∀ z ∈ U, |w z| ≤ M)
    {ι : Type*} (V : ι → Set (Space n × ℝ)) (hV : ∀ i, IsOpen (V i))
    (hsub : ∀ i, V i ⊆ U) (hcover : U ⊆ ⋃ i, V i)
    (hw : ∀ i, PParabolic.Coefficient.IsWeakSolution p A (V i) w) :
    PParabolic.Coefficient.IsWeakSolution p A U w := by
  choose G hG using hw
  obtain ⟨M, hM⟩ := hbound
  have hb (z : Space n × ℝ) (_hz : z ∈ U) :
      ∃ V : Set (Space n × ℝ), V ∈ 𝓝 z ∧ ∃ M : ℝ, ∀ y ∈ V ∩ U, |w y| ≤ M :=
    ⟨univ, univ_mem, M, fun y hy => hM y hy.2⟩
  obtain ⟨H, hH, heq, _⟩ :=
    Obstacle.Internal.LocalEnergy.Weak.locally_bounded_energy_and_profiles_of_cover_source
      p hU w hb V hV hsub hcover G (fun i => (hG i).1.rawEnergy)
  have hd : WeakData p A U w H 0 :=
    WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hU hH MemLp.zero
  have hl (i : ι) (φ : Analysis.smoothTestSubmodule (V i)) :
      (∫ z in V i, weakIntegrand A w H φ.val z) = 0 := by
    calc
      _ = ∫ z in V i, weakIntegrand A w (G i) φ.val z := by
        apply integral_congr_ae
        filter_upwards [heq i] with z hz
        simp only [weakIntegrand, hz]
      _ = 0 := by simpa using (hG i).2 φ
  have hsubw := weakSign_of_open_cover hd V hV hsub hcover (fun i φ _ => (hl i φ).le)
  have hdneg : WeakData p A U (-w) (-H) 0 := by
    simpa only [neg_zero] using hd.neg (ν := ν) (Λ := Λ)
  have hsubneg := weakSign_of_open_cover hdneg V hV hsub hcover (fun i φ _ => by
    have hs := ((hG i).neg (ν := ν) (Λ := Λ)).2 φ
    simp only [neg_zero, Pi.zero_apply, zero_mul, integral_zero] at hs
    refine le_of_eq ((integral_congr_ae ?_).trans hs)
    filter_upwards [heq i] with z hz
    simp only [weakIntegrand, Pi.neg_apply, hz])
  have hsup : PParabolic.Coefficient.IsWeakSupersolutionWith p A U w H := by
    simpa only [neg_neg, neg_zero] using hsubneg.neg (ν := ν) (Λ := Λ)
  exact ⟨H, PParabolic.Coefficient.IsWeakSolutionWith.of_super_and_sub hsup hsubw⟩

/-- The fixed-field interior Hölder property for bounded homogeneous weak solutions on cylinders
with open base, on each compact subset of the cylinder. -/
private abbrev HomogeneousInteriorModulus {n : ℕ} (p : Exponent) (A : StructureOperator n) : Prop :=
  ∀ (D : Set (Space n)) (a d : ℝ), IsOpen D → a < d →
    ∀ K : Set (BoundedLimitPoint n), IsCompact K → K ⊆ spaceTimeCylinder D a d →
    ∀ M : ℝ, ∃ α C : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < C ∧
    ∀ f : BoundedLimitPoint n → ℝ, PParabolic.Coefficient.IsWeakSolution p A (spaceTimeCylinder D a d) f →
      (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D a d), |f z| ≤ M) →
      ∃ g : BoundedLimitPoint n → ℝ, ContinuousOn g (spaceTimeCylinder D a d) ∧
        g =ᵐ[volume.restrict (spaceTimeCylinder D a d)] f ∧
        ∀ x ∈ K, ∀ y ∈ K, |g x - g y| ≤ C * dist x y ^ α

private theorem homogeneous_modulus_for_field {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A] :
    HomogeneousInteriorModulus p A := by
  intro D a d hD had K hK hKU M
  obtain ⟨α, C, hα, hα₁, hC, hmod⟩ :=
    bounded_homogeneous_interior_modulus hn p ν Λ
      (IsPStructure.ν_pos (p := p) (Λ := Λ) (𝒜 := A))
      (IsPStructure.Λ_pos (p := p) (ν := ν) (𝒜 := A))
      D a d hD had K hK hKU M
  exact ⟨α, C, hα, hα₁, hC, hmod A⟩

/-! ### Schwarz alternation -/

/-- In dimension at least one, a bounded monotone sequence of alternating structural weak Dirichlet
replacements with continuous initial value and a common interior modulus on the fitted boxes
converges locally uniformly to a continuous limit on the fitted cylinder that solves the weak
equation on each box. -/
private theorem schwarz_interior_with_modulus {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (F : FittedBoxes n) (b c : ℝ) (hbc : b < c)
    (v : ℕ → BoundedLimitPoint n → ℝ) (ι : ℕ → Fin F.count) (h : ℕ → BoundedLimitPoint n → ℝ)
    (hcovers : ∀ i : Fin F.count, ∀ j : ℕ, ∃ k ≥ j, ι k = i)
    (hh : ∀ j, ContinuousOn (h j) (closure (comparisonBox (F.lo (ι j)) (F.hi (ι j)) b c)) ∧
      PParabolic.Coefficient.IsWeakSolution p A (comparisonBox (F.lo (ι j)) (F.hi (ι j)) b c) (h j) ∧
      EqOn (h j) (v j) (comparisonBoundary (F.lo (ι j)) (F.hi (ι j)) b c))
    (hstep : ∀ j, v (j+1) = parabolicModification
      (spatialBox (F.lo (ι j)) (F.hi (ι j)) ×ˢ Ioc b c) (v j) (h j))
    (hbound : ∃ M : ℝ, ∀ j z, z ∈ spaceTimeCylinder F.base b c → |v j z| ≤ M)
    (hmono : ∀ z ∈ spaceTimeCylinder F.base b c, Monotone (fun j => v j z))
    (hv₀ : ContinuousOn (v 0) (closure (spaceTimeCylinder F.base b c))) :
    let Q := fun i => comparisonBox (F.lo i) (F.hi i) b c
    (∀ i z, z ∈ Q i → ∀ ε : ℝ, 0 < ε → ∃ δ > 0,
      ∀ j y, ι j = i → y ∈ Q i → dist y z < δ → dist (h j y) (h j z) ≤ ε) →
    ∃ w : BoundedLimitPoint n → ℝ, TendstoLocallyUniformlyOn v w atTop (spaceTimeCylinder F.base b c) ∧
      ContinuousOn w (spaceTimeCylinder F.base b c) ∧
      ∀ i, PParabolic.Coefficient.IsWeakSolution p A (Q i) w := by
  classical
  intro Q hmod
  let U := spaceTimeCylinder F.base b c
  have hQi (i : Fin F.count) : IsOpen (Q i) :=
    (Equation.Internal.Comparison.spatialBox_isOpen (F.lo i) (F.hi i)).prod isOpen_Ioo
  have hQU (i : Fin F.count) : Q i ⊆ U :=
    Set.prod_mono (subset_iUnion (fun i => spatialBox (F.lo i) (F.hi i)) i) (Subset.rfl : Ioo b c ⊆ Ioo b c)
  have hUU : U = ⋃ i, Q i := by
    ext z
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz.1
      exact mem_iUnion.mpr ⟨i, hi, hz.2⟩
    · intro hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      exact hQU i hi
  have hU : IsOpen U := hUU.symm ▸ isOpen_iUnion hQi
  obtain ⟨M, hM⟩ := hbound
  let w (z : BoundedLimitPoint n) := ⨆ j, v j z
  have hpt (z : BoundedLimitPoint n) (hz : z ∈ U) : Tendsto (fun j => v j z) atTop (𝓝 (w z)) :=
    tendsto_atTop_ciSup (hmono z hz) ⟨M, by
      rintro _ ⟨j, rfl⟩
      exact (le_abs_self _).trans (hM j z hz)⟩
  have hv (j : ℕ) : ContinuousOn (v j) U := by
    induction j with
    | zero => exact hv₀.mono subset_closure
    | succ j ih =>
      rw [hstep j]
      let D := spatialBox (F.lo (ι j)) (F.hi (ι j))
      let P := D ×ˢ Ioc b c
      have hD : IsOpen D := Equation.Internal.Comparison.spatialBox_isOpen _ _
      have hclP : closure P = closure (Q (ι j)) := by
        change closure (D ×ˢ Ioc b c) = closure (D ×ˢ Ioo b c)
        rw [closure_prod_eq, closure_prod_eq, closure_Ioc hbc.ne, closure_Ioo hbc.ne]
      have hInt : interior P = Q (ι j) := by
        change interior (D ×ˢ Ioc b c) = D ×ˢ Ioo b c
        rw [interior_prod_eq, hD.interior_eq, interior_Ioc]
      have hbd : U ∩ frontier P ⊆ comparisonBoundary (F.lo (ι j)) (F.hi (ι j)) b c := by
        rintro z ⟨hz, hzfr⟩
        have hzl := frontier_subset_closure hzfr
        change z ∈ closure (D ×ˢ Ioc b c) at hzl
        rw [closure_prod_eq, closure_Ioc hbc.ne] at hzl
        have hnot : z.1 ∉ D := by
          intro h
          exact hzfr.2 (hInt.symm ▸ (show z ∈ Q (ι j) from ⟨h, hz.2⟩))
        rw [comparisonBoundary_eq_parabolicBoundary]
        exact Or.inr ⟨by rw [hD.frontier_eq]; exact ⟨hzl.1, hnot⟩, hzl.2⟩
      change ContinuousOn (parabolicModification P (v j) (h j)) U
      let _ : ∀ z, Decidable (z ∈ P) := fun z => Classical.propDecidable (z ∈ P)
      unfold parabolicModification
      refine ContinuousOn.piecewise (fun z hz => (hh j).2.2 (hbd hz)) ?_ (ih.mono inter_subset_left)
      rw [hclP]
      exact (hh j).1.mono inter_subset_right
  choose σ hσ hσi using hcovers
  have hσlim (i : Fin F.count) : Tendsto (fun j => σ i j + 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [eventually_ge_atTop j] with k hk
    exact hk.trans ((hσ i k).trans (Nat.le_succ _))
  have hrepl (i : Fin F.count) (j : ℕ) (z : BoundedLimitPoint n) (hz : z ∈ Q i) :
      v (σ i j + 1) z = h (σ i j) z := by
    rw [hstep (σ i j), hσi]
    have hzP : z ∈ spatialBox (F.lo i) (F.hi i) ×ˢ Ioc b c :=
      ⟨hz.1, hz.2.1, hz.2.2.le⟩
    simp only [parabolicModification, Set.piecewise, if_pos hzP]
  have hptQ (i : Fin F.count) (z : BoundedLimitPoint n) (hz : z ∈ Q i) :
      Tendsto (fun j => h (σ i j) z) atTop (𝓝 (w z)) :=
    ((hpt z (hQU i hz)).comp (hσlim i)).congr (fun j => hrepl i j z hz)
  have hwc : ContinuousOn w U := by
    rw [hUU, continuousOn_iUnion_iff_of_isOpen hQi]
    intro i z hz
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hm⟩ := hmod i z hz (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun y hy hyz => ?_⟩
    have hl := (hptQ i y hy).dist (hptQ i z hz)
    exact (le_of_tendsto hl (Eventually.of_forall fun j => hm (σ i j) y (hσi i j) hy hyz)).trans_lt
      (half_lt_self hε)
  have hunif : TendstoLocallyUniformlyOn v w atTop U := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mpr
    intro K hKU hK
    exact Monotone.tendstoUniformlyOn_of_forall_tendsto hK (fun j => (hv j).mono hKU)
      (fun z hz => hmono z (hKU hz)) (hwc.mono hKU) (fun z hz => hpt z (hKU hz))
  refine ⟨w, hunif, hwc, fun i => ?_⟩
  have hsln (j : ℕ) : PParabolic.Coefficient.IsWeakSolution p A (Q i) (h (σ i j)) := by
    simpa only [Q, hσi] using (hh (σ i j)).2.1
  have hib (j : ℕ) {z : BoundedLimitPoint n} (hz : z ∈ Q i) : |h (σ i j) z| ≤ M := by
    rw [← hrepl i j z hz]
    exact hM _ _ (hQU i hz)
  have hlim : ∀ᵐ z ∂volume.restrict (Q i), Tendsto (fun j => h (σ i j) z) atTop (𝓝 (w z)) :=
    (ae_restrict_mem (hQi i).measurableSet).mono fun z hz => hptQ i z hz
  have hsup (j : ℕ) : PParabolic.Coefficient.IsWeakSupersolution p A (Q i) (h (σ i j)) := by
    obtain ⟨G, hG⟩ := hsln j
    exact ⟨G, hG.to_super_and_sub.1⟩
  have hinf (j : ℕ) : PParabolic.Coefficient.IsWeakSupersolution p A (Q i) (-(h (σ i j))) := by
    obtain ⟨G, hG⟩ := hsln j
    exact ⟨-G, by simpa only [neg_zero] using hG.to_super_and_sub.2.neg (ν := ν) (Λ := Λ)⟩
  have hMb (K : Set (BoundedLimitPoint n)) (hK : K ⊆ Q i) (hKc : IsCompact K) :
      ∃ M : ℝ, ∀ j, ∀ᵐ z ∂volume.restrict K, |h (σ i j) z| ≤ M :=
    ⟨M, fun j => (ae_restrict_mem hKc.measurableSet).mono fun _ hz => hib j (hK hz)⟩
  obtain ⟨Gs, hGs⟩ := bounded_weak_supersolution_limit hn p ν Λ A (Q i) (hQi i)
    (fun j => h (σ i j)) w hsup hMb hlim
  have hinf' := bounded_weak_supersolution_limit hn p ν Λ A (Q i) (hQi i)
    (fun j => -(h (σ i j))) (-w) hinf
    (by simpa only [Pi.neg_apply, abs_neg] using hMb)
    (hlim.mono fun _ hz => hz.neg)
  have hsub : PParabolic.Coefficient.IsWeakSubsolution p A (Q i) w := by
    simpa only [neg_neg, neg_zero] using hinf'.neg (ν := ν) (Λ := Λ)
  obtain ⟨Gt, hGt⟩ := hsub
  exact ⟨Gs, PParabolic.Coefficient.IsWeakSolutionWith.of_super_and_sub hGs
    (hGt.congr_gradient hGs.1.coherent)⟩

/-- The preterminal boundary squeeze for the alternating replacements given a continuous
same-data supersolution on the whole fitted cylinder. -/
private theorem schwarz_boundary_with_upper_solution {n : ℕ} (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (F : FittedBoxes n) (b c : ℝ) (hbc : b < c)
    (v : ℕ → BoundedLimitPoint n → ℝ) (ι : ℕ → Fin F.count) (h : ℕ → BoundedLimitPoint n → ℝ)
    (hh : ∀ j, ContinuousOn (h j) (closure (comparisonBox (F.lo (ι j)) (F.hi (ι j)) b c)) ∧
      PParabolic.Coefficient.IsWeakSolution p A (comparisonBox (F.lo (ι j)) (F.hi (ι j)) b c) (h j) ∧
      EqOn (h j) (v j) (comparisonBoundary (F.lo (ι j)) (F.hi (ι j)) b c))
    (hstep : ∀ j, v (j+1) = parabolicModification
      (spatialBox (F.lo (ι j)) (F.hi (ι j)) ×ˢ Ioc b c) (v j) (h j))
    (hmono : ∀ z ∈ spaceTimeCylinder F.base b c, Monotone (fun j => v j z))
    (hdata : ∀ j, EqOn (v j) (v 0) (parabolicBoundary F.base b c))
    (hv₀ : ContinuousOn (v 0) (closure (spaceTimeCylinder F.base b c)))
    (hw₀ : PParabolic.Coefficient.IsWeakSubsolution p A (spaceTimeCylinder F.base b c) (v 0))
    (w H : BoundedLimitPoint n → ℝ)
    (hlim : ∀ z ∈ spaceTimeCylinder F.base b c, Tendsto (fun j => v j z) atTop (𝓝 (w z)))
    (hH : PParabolic.Coefficient.IsWeakSupersolution p A (spaceTimeCylinder F.base b c) H)
    (hHc : ContinuousOn H (closure (spaceTimeCylinder F.base b c)))
    (hHb : EqOn H (v 0) (parabolicBoundary F.base b c)) :
    ∀ z ∈ parabolicBoundary F.base b c, z.2 < c →
      Tendsto w (𝓝[spaceTimeCylinder F.base b c] z) (𝓝 (v 0 z)) := by
  let U := spaceTimeCylinder F.base b c
  have hD : IsOpen F.base :=
    isOpen_iUnion fun i => Equation.Internal.Comparison.spatialBox_isOpen (F.lo i) (F.hi i)
  have hDb : Bornology.IsBounded F.base := by
    apply IsCompact.isBounded
      (s := closure F.base) ?_ |>.subset subset_closure
    rw [FittedBoxes.base, closure_iUnion_of_finite]
    exact isCompact_iUnion fun i =>
      Equation.Internal.Comparison.spatialBox_closure_isCompact (F.lo i) (F.hi i)
  have hcl : closure U = closure F.base ×ˢ Icc b c := by
    change closure (F.base ×ˢ Ioo b c) = _
    rw [closure_prod_eq, closure_Ioo hbc.ne]
  obtain ⟨JH, hH⟩ := hH
  obtain ⟨J₀, hw₀⟩ := hw₀
  have h₀ : ∀ z ∈ U, v 0 z ≤ H z :=
    continuous_local_order (ν := ν) (Λ := Λ) hD hDb hbc (hcl ▸ hHc) (hcl ▸ hv₀) hH hw₀
      (fun z hz => (hHb hz).symm.le)
  have hupper (j : ℕ) (z : BoundedLimitPoint n) (hz : z ∈ closure U) (hzt : z.2 < c) : v j z ≤ H z := by
    induction j generalizing z with
    | zero => exact le_on_closure h₀ hv₀ hHc hz
    | succ j ih =>
      by_cases hzU : z ∈ U
      · let D := spatialBox (F.lo (ι j)) (F.hi (ι j))
        let P := D ×ˢ Ioc b c
        have hDi : IsOpen D := Equation.Internal.Comparison.spatialBox_isOpen _ _
        have hDbi : Bornology.IsBounded D :=
          (Equation.Internal.Comparison.spatialBox_closure_isCompact (F.lo (ι j)) (F.hi (ι j))).isBounded.subset
            subset_closure
        have hDiU : D ⊆ F.base := subset_iUnion
          (fun i => spatialBox (F.lo i) (F.hi i)) (ι j)
        change v (j + 1) z ≤ H z
        rw [hstep j]
        change parabolicModification P (v j) (h j) z ≤ H z
        by_cases hzP : z ∈ P
        · simp only [parabolicModification, Set.piecewise, if_pos hzP]
          let T := (z.2 + c) / 2
          have hzT : z.2 < T := by dsimp [T]; linarith only [hzt]
          have hTc : T < c := by dsimp [T]; linarith only [hzt]
          have hbT : b < T := hzP.2.1.trans hzT
          have hQ : closure D ×ˢ Icc b T ⊆ closure U := by
            rw [hcl]
            exact Set.prod_mono (closure_mono hDiU) (Icc_subset_Icc_right hTc.le)
          have hQh : closure D ×ˢ Icc b T ⊆
              closure (comparisonBox (F.lo (ι j)) (F.hi (ι j)) b c) := by
            rw [Equation.Internal.Comparison.comparisonBox_closure _ _ hbc]
            exact Set.prod_mono subset_rfl (Icc_subset_Icc_right hTc.le)
          have hQo : spaceTimeCylinder D b T ⊆ comparisonBox (F.lo (ι j)) (F.hi (ι j)) b c :=
            Set.prod_mono subset_rfl (Ioo_subset_Ioo_right hTc.le)
          have hQU : spaceTimeCylinder D b T ⊆ U :=
            Set.prod_mono hDiU (Ioo_subset_Ioo_right hTc.le)
          obtain ⟨J, hJ⟩ := (hh j).2.1
          apply continuous_local_order (ν := ν) (Λ := Λ) hDi hDbi hbT
            (hHc.mono hQ) ((hh j).1.mono hQh)
            (hH.restrict (hDi.prod isOpen_Ioo) hQU)
            (hJ.to_super_and_sub.2.restrict (hDi.prod isOpen_Ioo) hQo) _ z
            ⟨hzP.1, hzP.2.1, hzT⟩
          rintro y (⟨hy, hyt⟩ | ⟨hy, hyt⟩)
          · have hyB : y ∈ comparisonBoundary (F.lo (ι j)) (F.hi (ι j)) b c := by
              rw [comparisonBoundary_eq_parabolicBoundary]
              exact Or.inl ⟨hy, hyt⟩
            have heq : y.2 = b := hyt
            have hyC : y ∈ closure D ×ˢ Icc b T :=
              ⟨hy, heq.symm ▸ left_mem_Icc.mpr hbT.le⟩
            exact ((hh j).2.2 hyB).le.trans (ih y (hQ hyC) (hyC.2.2.trans_lt hTc))
          · have hyB : y ∈ comparisonBoundary (F.lo (ι j)) (F.hi (ι j)) b c := by
              rw [comparisonBoundary_eq_parabolicBoundary]
              exact Or.inr ⟨hy, Icc_subset_Icc_right hTc.le hyt⟩
            exact ((hh j).2.2 hyB).le.trans
              (ih y (hQ ⟨frontier_subset_closure hy, hyt⟩) (hyt.2.trans_lt hTc))
        · simpa only [parabolicModification, Set.piecewise, if_neg hzP] using ih z hz hzt
      · have hzcl := hz
        rw [hcl] at hzcl
        have hzb : z ∈ parabolicBoundary F.base b c := by
          by_cases hbot : z.2 = b
          · exact Or.inl ⟨hzcl.1, hbot⟩
          have hzD : z.1 ∉ F.base := fun h =>
            hzU ⟨h, lt_of_le_of_ne hzcl.2.1 (Ne.symm (show z.2 ≠ b from hbot)), hzt⟩
          exact Or.inr ⟨by rw [hD.frontier_eq]; exact ⟨hzcl.1, hzD⟩, hzcl.2⟩
        exact ((hdata (j + 1) hzb).trans (hHb hzb).symm).le
  intro z hz hzt
  have hzC : z ∈ closure U := by
    rw [hcl]
    rcases hz with ⟨hx, ht⟩ | ⟨hx, ht⟩
    · have heq : z.2 = b := ht
      exact ⟨hx, heq.symm ▸ left_mem_Icc.mpr hbc.le⟩
    · exact ⟨frontier_subset_closure hx, ht⟩
  have hvT := (hv₀ z hzC).mono subset_closure
  have hHT := (hHc z hzC).mono subset_closure
  change Tendsto H (𝓝[U] z) (𝓝 (H z)) at hHT
  rw [hHb hz] at hHT
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hvT hHT
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact ge_of_tendsto (hlim y hy) (Eventually.of_forall fun j => hmono y hy (Nat.zero_le j))
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact le_of_tendsto (hlim y hy)
      (Eventually.of_forall fun j => hupper j y (subset_closure hy) hy.2.2)

/-- Recurrent continuous box replacements converge locally uniformly to a
weak solution with the seed's preterminal parabolic boundary values. -/
theorem kkp_schwarz_alternating_limit {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (F : FittedBoxes n) (b c : ℝ) (hbc : b < c)
    (v : ℕ → Space n × ℝ → ℝ) (ι : ℕ → Fin F.count) (h : ℕ → Space n × ℝ → ℝ)
    (hcovers : ∀ i : Fin F.count, ∀ j : ℕ, ∃ k ≥ j, ι k = i)
    (hh : ∀ j, ContinuousOn (h j) (closure (comparisonBox (F.lo (ι j)) (F.hi (ι j)) b c)) ∧
      PParabolic.Coefficient.IsWeakSolution p A (comparisonBox (F.lo (ι j)) (F.hi (ι j)) b c) (h j) ∧
      EqOn (h j) (v j) (comparisonBoundary (F.lo (ι j)) (F.hi (ι j)) b c))
    (hstep : ∀ j, v (j+1) = parabolicModification
      (spatialBox (F.lo (ι j)) (F.hi (ι j)) ×ˢ Ioc b c) (v j) (h j))
    (hbound : ∃ M : ℝ, ∀ j z, z ∈ spaceTimeCylinder F.base b c → |v j z| ≤ M)
    (hmono : ∀ z ∈ spaceTimeCylinder F.base b c, Monotone (fun j => v j z))
    (hdata : ∀ j, EqOn (v j) (v 0) (parabolicBoundary F.base b c))
    (hv₀ : ContinuousOn (v 0) (closure (spaceTimeCylinder F.base b c)))
    (hw₀ : PParabolic.Coefficient.IsWeakSubsolution p A (spaceTimeCylinder F.base b c) (v 0)) :
    ∃ w : Space n × ℝ → ℝ, TendstoLocallyUniformlyOn v w atTop (spaceTimeCylinder F.base b c) ∧
      ContinuousOn w (spaceTimeCylinder F.base b c) ∧
      PParabolic.Coefficient.IsWeakSolution p A (spaceTimeCylinder F.base b c) w ∧
      ∀ z ∈ parabolicBoundary F.base b c, z.2 < c →
        Tendsto w (𝓝[spaceTimeCylinder F.base b c] z) (𝓝 (v 0 z)) := by
  let U := spaceTimeCylinder F.base b c
  let D (i : Fin F.count) := spatialBox (F.lo i) (F.hi i)
  let Q (i : Fin F.count) := comparisonBox (F.lo i) (F.hi i) b c
  have hD (i) : IsOpen (D i) := Equation.Internal.Comparison.spatialBox_isOpen _ _
  have hQ (i) : IsOpen (Q i) := (hD i).prod isOpen_Ioo
  have hQU (i : Fin F.count) : Q i ⊆ U :=
    Set.prod_mono (subset_iUnion D i) (Subset.rfl : Ioo b c ⊆ Ioo b c)
  have hUQ : U ⊆ ⋃ i, Q i := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz.1
    exact mem_iUnion.mpr ⟨i, hi, hz.2⟩
  have hU : IsOpen U :=
    (isOpen_iUnion hD).prod isOpen_Ioo
  obtain ⟨M, hM⟩ := hbound
  have hmod (i) (z) (hz : z ∈ Q i) (ε : ℝ) (hε : 0 < ε) :
      ∃ δ > 0, ∀ j y, ι j = i → y ∈ Q i → dist y z < δ → dist (h j y) (h j z) ≤ ε := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ((hQ i).mem_nhds hz)
    let K := Metric.closedBall z (r/2)
    have hKQ : K ⊆ Q i := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
    obtain ⟨α, C, hα, _, hC, hboundK⟩ :=
      homogeneous_modulus_for_field hn p ν Λ A (D i) b c (hD i) hbc
        K (isCompact_closedBall _ _) hKQ M
    have hc : ContinuousAt (fun t : ℝ => C * t ^ α) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr hα.le))
    obtain ⟨s, hs, hsε⟩ := (Metric.continuousAt_iff.mp hc) ε hε
    refine ⟨min s (r/2), lt_min hs (half_pos hr), ?_⟩
    intro j y hj _ hy
    have hsol : PParabolic.Coefficient.IsWeakSolution p A (Q i) (h j) := by
      simpa only [Q, hj] using (hh j).2.1
    have hbj : ∀ᵐ x ∂volume.restrict (Q i), |h j x| ≤ M := by
      filter_upwards [ae_restrict_mem (hQ i).measurableSet] with x hx
      have hp : x ∈ spatialBox (F.lo (ι j)) (F.hi (ι j)) ×ˢ Ioc b c := by
        rw [hj]
        exact ⟨hx.1, hx.2.1, hx.2.2.le⟩
      have he : v (j+1) x = h j x := by
        rw [hstep j]
        simp only [parabolicModification, Set.piecewise, if_pos hp]
      exact he ▸ hM _ _ (hQU i hx)
    obtain ⟨q, hqc, hqae, hqest⟩ := hboundK (h j) hsol hbj
    have hjc : ContinuousOn (h j) (Q i) := by
      have hc := (hh j).1.mono subset_closure
      simpa only [Q, hj] using hc
    have heq := Measure.eqOn_open_of_ae_eq hqae (hQ i) hqc hjc
    have hyK : y ∈ K := (hy.trans_le (min_le_right s (r/2))).le
    have hzK : z ∈ K := Metric.mem_closedBall_self (half_pos hr).le
    have hys : dist (dist y z) 0 < s := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
      exact hy.trans_le (min_le_left s (r/2))
    have hsmall := hsε hys
    rw [Real.zero_rpow hα.ne', mul_zero, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hC.le (Real.rpow_nonneg dist_nonneg _))] at hsmall
    rw [Real.dist_eq, ← heq (hKQ hyK), ← heq (hKQ hzK)]
    exact (hqest y hyK z hzK).trans hsmall.le
  obtain ⟨w, hwlim, hwc, hw⟩ :=
    schwarz_interior_with_modulus hn p ν Λ A F b c hbc v ι h hcovers hh hstep ⟨M,hM⟩ hmono hv₀ hmod
  have hpt (z : BoundedLimitPoint n) (hz : z ∈ U) := hwlim.tendsto_at hz
  have hwM : ∃ M : ℝ, ∀ z ∈ U, |w z| ≤ M :=
    ⟨M, fun z hz => le_of_tendsto (hpt z hz).abs (Eventually.of_forall fun j => hM j z hz)⟩
  have hclU : closure U = closure F.base ×ˢ Icc b c := by
    change closure (F.base ×ˢ Ioo b c) = _
    rw [closure_prod_eq, closure_Ioo hbc.ne]
  have hbd : parabolicBoundary F.base b c ⊆ closure U := by
    rw [hclU]
    rintro z (⟨hx, ht⟩ | ⟨hx, ht⟩)
    · exact ⟨hx, (show z.2 = b from ht).symm ▸ left_mem_Icc.mpr hbc.le⟩
    · exact ⟨frontier_subset_closure hx, ht⟩
  let g : C(parabolicBoundary F.base b c, ℝ) :=
    ⟨fun z => v 0 z, continuousOn_iff_continuous_domRestrict.mp (hv₀.mono hbd)⟩
  obtain ⟨s, hsc, ⟨G, hs⟩, hsg⟩ :=
    exists_continuous_fitted_dirichlet hn p ν Λ A F b c hbc g
  refine ⟨w, hwlim, hwc, weak_solution_of_bounded_open_cover p ν Λ A hU w hwM Q hQ hQU hUQ hw, ?_⟩
  exact schwarz_boundary_with_upper_solution p ν Λ A F b c hbc v ι h hh hstep hmono hdata hv₀ hw₀
    w s hpt ⟨G,hs.to_super_and_sub.1⟩ hsc (fun z hz => hsg ⟨z,hz⟩)

/-! ### Lower obstacle replacements -/

/-- A nonempty fitted cover contains a common-top box. A dense sequence of
admissible endpoint triples, repeated using natural pairing, gives recurrence. -/
private theorem exists_recurrent_common_top_schedule {n : ℕ} (F : FittedBoxes n)
    (hF : 0 < F.count) {b c : ℝ} (hbc : b < c) :
    ∃ B : ℕ → CommonTopBox F.base b c, RecurrentBoxSchedule B := by
  let i : Fin F.count := ⟨0,hF⟩
  let lo (j : Fin n) := (2 * F.lo i j + F.hi i j) / 3
  let hi (j : Fin n) := (F.lo i j + 2 * F.hi i j) / 3
  have hmid : (b+c)/2 ∈ Ioo b c := ⟨by linarith only [hbc], by linarith only [hbc]⟩
  have hsub : closure (spatialBox lo hi) ⊆ F.base := by
    intro x hx
    apply mem_iUnion.mpr
    refine ⟨i, fun j => ?_⟩
    have hc : IsClosed {y : Space n | lo j ≤ y j ∧ y j ≤ hi j} :=
      (isClosed_le continuous_const (continuous_apply j)).inter
        (isClosed_le (continuous_apply j) continuous_const)
    have hbounds := closure_minimal
      (show spatialBox lo hi ⊆ {y : Space n | lo j ≤ y j ∧ y j ≤ hi j} from
        fun y hy => ⟨(hy j).1.le,(hy j).2.le⟩) hc hx
    have hj := F.strict i j
    exact ⟨(show F.lo i j < lo j by dsimp [lo]; linarith only [hj]).trans_le hbounds.1,
      hbounds.2.trans_lt (show hi j < F.hi i j by dsimp [hi]; linarith only [hj])⟩
  let Q₀ : CommonTopBox F.base b c :=
    ⟨lo, hi, (b+c)/2, fun j => by
      have hj := F.strict i j
      dsimp [lo, hi]
      linarith only [hj], hmid, hsub⟩
  let data : CommonTopBox F.base b c → Space n × Space n × ℝ :=
    fun Q => (Q.lo, Q.hi, Q.bottom)
  let X := Set.range data
  let : Nonempty X := ⟨⟨data Q₀, mem_range_self Q₀⟩⟩
  obtain ⟨a, ha⟩ := TopologicalSpace.exists_dense_seq X
  choose q hq using fun j => (a j).property
  refine ⟨fun j => q j.unpair.1, ?_⟩
  intro Q δ hδ N
  obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp ha ⟨data Q,mem_range_self Q⟩ δ hδ
  change dist (data Q) (a k).val < δ at hk
  rw [← hq k, dist_comm] at hk
  have hk' : max (dist (q k).lo Q.lo)
      (max (dist (q k).hi Q.hi) (dist (q k).bottom Q.bottom)) < δ := hk
  have hdist := max_lt_iff.mp hk'
  have hdist' := max_lt_iff.mp hdist.2
  refine ⟨Nat.pair k N, Nat.right_le_pair k N, ?_⟩
  simpa only [Nat.unpair_pair] using And.intro hdist.1 hdist'

/-- A strictly interior compact set remains inside the active cylinder of an
arbitrarily late inset replacement. Its closed cylinder shortened at the test
top is still inside the closed testing box. -/
private theorem recurrent_inset_of_compact {n : ℕ} {D : Set (Space n)} {b c : ℝ}
    (B : ℕ → CommonTopBox D b c) (hB : RecurrentBoxSchedule B)
    {lo hi : Space n} {s t : ℝ} (hst : s < t)
    (hsub : closure (comparisonBox lo hi s t) ⊆ spaceTimeCylinder D b c)
    {L : Set (Space n × ℝ)} (hL : IsCompact L) (hLne : L.Nonempty)
    (hLQ : L ⊆ spatialBox lo hi ×ˢ Ioi s) (htop : ∀ z ∈ L, z.2 ≤ t) (N : ℕ) :
    ∃ j ≥ N, L ⊆ spatialBox (B j).lo (B j).hi ×ˢ Ioi (B j).bottom ∧
      closure (spatialBox (B j).lo (B j).hi) ⊆ spatialBox lo hi ∧ (B j).bottom ∈ Ioo s t := by
  let E := spatialBox lo hi
  have hQcl : closure (comparisonBox lo hi s t) = closure E ×ˢ Icc s t :=
    Equation.Internal.Comparison.comparisonBox_closure _ _ hst
  obtain ⟨z₀,hz₀⟩ := hLne
  have hED : closure E ⊆ D := fun x hx =>
    (hsub (hQcl.symm ▸ (show (x,s) ∈ closure E ×ˢ Icc s t from ⟨hx,le_rfl,hst.le⟩))).1
  have hb : b < s :=
    (hsub (hQcl.symm ▸ (show (z₀.1,s) ∈ closure E ×ˢ Icc s t from
      ⟨subset_closure (hLQ hz₀).1,le_rfl,hst.le⟩))).2.1
  have hc : t < c :=
    (hsub (hQcl.symm ▸ (show (z₀.1,t) ∈ closure E ×ˢ Icc s t from
      ⟨subset_closure (hLQ hz₀).1,hst.le,le_rfl⟩))).2.2
  obtain ⟨m, hm, hmin⟩ := hL.exists_isMinOn ⟨z₀,hz₀⟩ continuous_snd.continuousOn
  have hlow (i : Fin n) : ∃ ℓ : ℝ, lo i < ℓ ∧ ∀ z ∈ L, ℓ ≤ z.1 i := by
    obtain ⟨y, hy, hmin⟩ := hL.exists_isMinOn ⟨z₀,hz₀⟩
      (((continuous_apply i).comp continuous_fst).continuousOn)
    exact ⟨y.1 i, ((hLQ hy).1 i).1, fun _ hz => hmin hz⟩
  have hhigh (i : Fin n) : ∃ r : ℝ, r < hi i ∧ ∀ z ∈ L, z.1 i ≤ r := by
    obtain ⟨y, hy, hmax⟩ := hL.exists_isMaxOn ⟨z₀,hz₀⟩
      (((continuous_apply i).comp continuous_fst).continuousOn)
    exact ⟨y.1 i, ((hLQ hy).1 i).2, fun _ hz => hmax hz⟩
  choose ℓ hℓ hℓL using hlow
  choose r hr hrL using hhigh
  let l₀ (i : Fin n) := (lo i + ℓ i)/2
  let r₀ (i : Fin n) := (hi i + r i)/2
  let a := (s+m.2)/2
  have hℓr (i : Fin n) := (hℓL i z₀ hz₀).trans (hrL i z₀ hz₀)
  have hla (i : Fin n) : lo i < l₀ i ∧ l₀ i < ℓ i := by
    have hh := hℓ i
    dsimp [l₀]
    constructor <;> linarith only [hh]
  have hra (i : Fin n) : r i < r₀ i ∧ r₀ i < hi i := by
    have hh := hr i
    dsimp [r₀]
    constructor <;> linarith only [hh]
  have ha : s < a ∧ a < m.2 := by
    have hsm : s < m.2 := (hLQ hm).2
    dsimp [a]
    constructor <;> linarith only [hsm]
  have hcl_inset (l r' : Space n) (hl : ∀ i, lo i < l i) (hr' : ∀ i, r' i < hi i) :
      closure (spatialBox l r') ⊆ E := by
    intro x hx i
    have hclosed : IsClosed {y : Space n | l i ≤ y i ∧ y i ≤ r' i} :=
      (isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_le (continuous_apply i) continuous_const)
    have hbounds := closure_minimal
      (show spatialBox l r' ⊆ {y : Space n | l i ≤ y i ∧ y i ≤ r' i} from
        fun y hy => ⟨(hy i).1.le,(hy i).2.le⟩) hclosed hx
    exact ⟨(hl i).trans_le hbounds.1,hbounds.2.trans_lt (hr' i)⟩
  let Q : CommonTopBox D b c :=
    ⟨l₀, r₀, a, fun i => (hla i).2.trans_le ((hℓr i).trans_lt (hra i).1).le,
      ⟨hb.trans ha.1, ha.2.trans_le ((htop m hm).trans hc.le)⟩,
      (hcl_inset _ _ (fun i => (hla i).1) (fun i => (hra i).2)).trans (subset_closure.trans hED)⟩
  let X := Space n × Space n × ℝ
  let W (i : Fin n) : Set X :=
    {q | lo i < q.1 i ∧ q.1 i < ℓ i ∧ r i < q.2.1 i ∧ q.2.1 i < hi i}
  let T : Set X := {q | s < q.2.2 ∧ q.2.2 < m.2}
  let O := (⋂ i, W i) ∩ T
  have hW (i) : IsOpen (W i) := by
    have hleft := (continuous_apply i).comp (continuous_fst : Continuous (Prod.fst : X → Space n))
    have hright := (continuous_apply i).comp
      (continuous_fst.comp (continuous_snd : Continuous (Prod.snd : X → Space n × ℝ)))
    exact (isOpen_lt continuous_const hleft).inter
      ((isOpen_lt hleft continuous_const).inter
        ((isOpen_lt continuous_const hright).inter (isOpen_lt hright continuous_const)))
  have ho : IsOpen O := (isOpen_iInter_of_finite hW).inter
    ((isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).inter
      (isOpen_lt (continuous_snd.comp continuous_snd) continuous_const))
  have hmem : (Q.lo,Q.hi,Q.bottom) ∈ O := by
    refine ⟨mem_iInter.mpr fun i => ?_,ha⟩
    exact ⟨(hla i).1,(hla i).2,(hra i).1,(hra i).2⟩
  obtain ⟨δ,hδ,hδO⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hmem)
  obtain ⟨j,hj,hjl,hjr,hjt⟩ := hB Q δ hδ N
  have hclose : ((B j).lo,(B j).hi,(B j).bottom) ∈ O :=
    hδO (max_lt_iff.mpr ⟨hjl,max_lt_iff.mpr ⟨hjr,hjt⟩⟩)
  have hface (i : Fin n) : (lo i < (B j).lo i ∧ (B j).lo i < ℓ i ∧ r i < (B j).hi i ∧ (B j).hi i < hi i) :=
    mem_iInter.mp hclose.1 i
  have htime : s < (B j).bottom ∧ (B j).bottom < m.2 := hclose.2
  refine ⟨j,hj,?_,hcl_inset _ _ (fun i => (hface i).1) (fun i => (hface i).2.2.2),
    htime.1,htime.2.trans_le (htop m hm)⟩
  intro z hz
  exact ⟨fun i => ⟨(hface i).2.1.trans_le (hℓL i z hz),
    (hrL i z hz).trans_lt (hface i).2.2.1⟩, htime.2.trans_le (hmin hz)⟩

/-- KKS compact boundary capture for a continuous increasing sequence. -/
private theorem compact_index_lt {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {f : ℕ → X → ℝ} {a : X → ℝ}
    (hf : ∀ k, ContinuousOn (f k) K) (ha : ContinuousOn a K)
    (hmono : ∀ z ∈ K, Monotone fun k => f k z)
    (hcover : ∀ z ∈ K, ∃ k, a z < f k z) :
    ∃ k, ∀ z ∈ K, a z < f k z := by
  classical
  let V (k : ℕ) : Set K := {z | a z < f k z}
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨k, hk⟩ := isCompact_univ.elim_directed_cover V
    (fun k => isOpen_lt ha.domRestrict (hf k).domRestrict)
    (fun z _ => mem_iUnion.mpr (hcover z z.property))
    (fun i j => ⟨max i j,
      fun z hz => lt_of_lt_of_le hz (hmono z z.property (le_max_left i j)),
      fun z hz => lt_of_lt_of_le hz (hmono z z.property (le_max_right i j))⟩)
  exact ⟨k, fun z hz => hk (show (⟨z, hz⟩ : K) ∈ univ from mem_univ _)⟩

/-- KKS comparison with a box test follows from recurrence and one strict
bottom and lateral gap captured by a finite iterate. -/
private theorem kks_superparabolic_of_orbit {n : ℕ} (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) {b c : ℝ}
    (B : ℕ → CommonTopBox D b c) (hB : RecurrentBoxSchedule B)
    (h w : ℕ → Space n × ℝ → ℝ) (u : Space n × ℝ → ℝ)
    (hw : ∀ j, ContinuousOn (w j) (closure (spaceTimeCylinder D b c)))
    (hs : ∀ j, let Q := comparisonBox (B j).lo (B j).hi (B j).bottom c
      ContinuousOn (h j) (closure Q) ∧ PParabolic.Coefficient.IsWeakSolution p A Q (h j) ∧
      EqOn (h j) (w j) (comparisonBoundary (B j).lo (B j).hi (B j).bottom c) ∧
      w (j + 1) = parabolicModification (spatialBox (B j).lo (B j).hi ×ˢ Ioc (B j).bottom c)
        (w j) (fun z => max (w j z) (h j z)))
    (hlim : ∀ z ∈ spaceTimeCylinder D b c,
      Monotone (fun j => w j z) ∧ Tendsto (fun j => w j z) atTop (𝓝 (u z)))
    (husc : LowerSemicontinuousOn u (spaceTimeCylinder D b c)) :
    PParabolic.Coefficient.IsSuperparabolic p A (spaceTimeCylinder D b c)
      (fun z => (u z : EReal)) := by
  refine ⟨hD.prod isOpen_Ioo, ?_, fun _ _ => EReal.coe_ne_bot _, fun _ hz => subset_closure ⟨hz,EReal.coe_ne_top _⟩, ?_⟩
  · rw [lowerSemicontinuousOn_iff]
    intro z hz r hr
    cases r with
    | bot => exact Eventually.of_forall (fun _ => EReal.bot_lt_coe _)
    | coe r =>
      exact (husc z hz r (EReal.coe_lt_coe_iff.mp hr)).mono
        (fun _ hx => EReal.coe_lt_coe_iff.mpr hx)
    | top => simp at hr
  intro lo hi s t _ hst hsub q hqc hq hbd z hz
  apply EReal.coe_le_coe_iff.mpr
  by_contra! hbad
  let δ := (q z - u z)/2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hbad)
  let E := spatialBox lo hi
  let K := closure (comparisonBox lo hi s t)
  let U := spaceTimeCylinder D b c
  let R := parabolicBoundary E s t
  let f := fun y => q y + (-δ)
  have hcl : K = closure E ×ˢ Icc s t :=
    Equation.Internal.Comparison.comparisonBox_closure _ _ hst
  have hK : IsCompact K :=
    hcl.symm ▸ (Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).prod isCompact_Icc
  have hR : IsCompact R := by
    change IsCompact ((closure E ×ˢ {s}) ∪ (frontier E ×ˢ Icc s t))
    refine ((Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).prod isCompact_singleton).union ?_
    exact ((Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).of_isClosed_subset
      isClosed_frontier frontier_subset_closure).prod isCompact_Icc
  have hRK : R ⊆ K := by
    rw [hcl]
    rintro y (⟨hx,ht⟩ | ⟨hx,ht⟩)
    · exact ⟨hx,(show y.2 = s from ht).symm ▸ left_mem_Icc.mpr hst.le⟩
    · exact ⟨frontier_subset_closure hx,ht⟩
  have hwK (j : ℕ) : ContinuousOn (w j) K := (hw j).mono (hsub.trans subset_closure)
  have hfK : ContinuousOn f K := hqc.add continuousOn_const
  have hhit (y : Space n × ℝ) (hy : y ∈ R) : ∃ j, f y < w j y := by
    have hqu : q y ≤ u y := EReal.coe_le_coe_iff.mp (hbd y hy)
    have hfu : f y < u y := by dsimp [f]; linarith only [hqu,hδ]
    exact ((hlim y (hsub (hRK hy))).2.eventually (eventually_gt_nhds hfu)).exists
  obtain ⟨N,hN⟩ := compact_index_lt hR (fun j => (hwK j).mono hRK) (hfK.mono hRK)
    (fun y hy => (hlim y (hsub (hRK hy))).1) hhit
  let L₀ := K ∩ {y | w N y - f y ≤ 0}
  let L := insert z L₀
  have hzc : z ∈ K := subset_closure hz
  have hLK : L ⊆ K := insert_subset_iff.mpr ⟨hzc,inter_subset_left⟩
  have hL : IsCompact L := by
    have hclosed := ((hwK N).sub hfK).preimage_isClosed_of_isClosed hK.isClosed
      (isClosed_Iic (a := (0 : ℝ)))
    exact (hK.of_isClosed_subset hclosed inter_subset_left).insert _
  have hE : IsOpen E := Equation.Internal.Comparison.spatialBox_isOpen _ _
  have hLQ : L ⊆ E ×ˢ Ioi s := by
    intro y hy
    rcases (mem_insert_iff.mp hy) with rfl | hy₀
    · exact ⟨hz.1,hz.2.1⟩
    have hyC := hLK hy
    rw [hcl] at hyC
    have hyR : y ∉ R := by
      intro hyR
      have hh := hN y hyR
      have hn : w N y - f y ≤ 0 := hy₀.2
      linarith only [hh,hn]
    refine ⟨?_, lt_of_le_of_ne hyC.2.1 (fun he => hyR (Or.inl ⟨hyC.1,he.symm⟩))⟩
    by_contra hout
    exact hyR (Or.inr ⟨hE.frontier_eq.symm ▸ ⟨hyC.1,hout⟩,hyC.2⟩)
  have hLt (y) (hy : y ∈ L) : y.2 ≤ t := (hcl ▸ hLK hy).2.2
  obtain ⟨j,hj,hLj,hjE,hjt⟩ := recurrent_inset_of_compact B hB hst hsub hL
    ⟨z,mem_insert z L₀⟩ hLQ hLt N
  let J := spatialBox (B j).lo (B j).hi
  let a := (B j).bottom
  let V := spaceTimeCylinder J a t
  have hV : IsOpen V := (Equation.Internal.Comparison.spatialBox_isOpen _ _).prod isOpen_Ioo
  have hVcl : closure V = closure J ×ˢ Icc a t := by
    change closure (J ×ˢ Ioo a t) = _
    rw [closure_prod_eq, closure_Ioo hjt.2.ne]
  have hVK : closure V ⊆ K := by
    rw [hVcl,hcl]
    exact prod_mono (hjE.trans subset_closure) (Icc_subset_Icc_left hjt.1.le)
  have hVQ : V ⊆ comparisonBox lo hi s t :=
    prod_mono (subset_closure.trans hjE) (Ioo_subset_Ioo_left hjt.1.le)
  have hzcV : z ∈ V := ⟨(hLj (mem_insert z L₀)).1,(hLj (mem_insert z L₀)).2,hz.2.2⟩
  have htc : t < c := (hsub (hcl.symm ▸ (show (z.1,t) ∈ closure E ×ˢ Icc s t from
    ⟨subset_closure hz.1,hst.le,le_rfl⟩))).2.2
  have hsV : V ⊆ comparisonBox (B j).lo (B j).hi a c :=
    prod_mono subset_rfl (Ioo_subset_Ioo_right htc.le)
  have hsh : closure J ×ˢ Icc a t ⊆ closure (comparisonBox (B j).lo (B j).hi a c) := by
    rw [Equation.Internal.Comparison.comparisonBox_closure _ _ (B j).bottom_mem.2]
    exact prod_mono subset_rfl (Icc_subset_Icc_right htc.le)
  obtain ⟨Gq,hGq⟩ := hq.2
  obtain ⟨Gj,hGj⟩ := (hs j).2.1
  have horder := continuous_local_order (ν := ν) (Λ := Λ)
    (Equation.Internal.Comparison.spatialBox_isOpen (B j).lo (B j).hi)
    ((Equation.Internal.Comparison.spatialBox_closure_isCompact (B j).lo (B j).hi).isBounded.subset
      subset_closure) hjt.2 ((hs j).1.mono hsh) (hfK.mono (hVcl ▸ hVK))
    (hGj.to_super_and_sub.1.restrict hV hsV)
    ((hGq.to_super_and_sub.2.add_const (-δ)).restrict hV hVQ)
  have ho : ∀ y ∈ parabolicBoundary J a t, f y ≤ h j y := by
    intro y hy
    have hyC : y ∈ closure J ×ˢ Icc a t := by
      rcases hy with ⟨hx,ht⟩ | ⟨hx,ht⟩
      · exact ⟨hx,(show y.2 = a from ht).symm ▸ left_mem_Icc.mpr hjt.2.le⟩
      · exact ⟨frontier_subset_closure hx,ht⟩
    have hyK := hVK (hVcl.symm ▸ hyC)
    have hyL : y ∉ L := by
      intro hy'
      rcases hy with ⟨hx,ht⟩ | ⟨hx,ht⟩
      · exact (ne_of_lt (hLj hy').2) (show y.2 = a from ht).symm
      · exact ((Equation.Internal.Comparison.spatialBox_isOpen (B j).lo (B j).hi).frontier_eq ▸ hx).2
          (hLj hy').1
    have hygap : f y ≤ w N y := by
      by_contra! hn
      apply hyL
      exact mem_insert_of_mem _ ⟨hyK, show w N y - f y ≤ 0 by linarith only [hn]⟩
    have hytrace : y ∈ comparisonBoundary (B j).lo (B j).hi a c := by
      rw [comparisonBoundary_eq_parabolicBoundary]
      rcases hy with ⟨hx,ht⟩ | ⟨hx,ht⟩
      · exact Or.inl ⟨hx,ht⟩
      · exact Or.inr ⟨hx,Icc_subset_Icc_right htc.le ht⟩
    exact hygap.trans (((hlim y (hsub hyK)).1 hj).trans ((hs j).2.2.1 hytrace).symm.le)
  have heval := horder ho z hzcV
  have hzu := hsub hzc
  have hzP : z ∈ spatialBox (B j).lo (B j).hi ×ˢ Ioc (B j).bottom c := ⟨hzcV.1,hzcV.2.1,hzu.2.2.le⟩
  have hmax : h j z ≤ w (j+1) z := by
    rw [(hs j).2.2.2]
    simpa only [parabolicModification, Set.piecewise, if_pos hzP] using
      le_max_right (w j z) (h j z)
  have hfin := heval.trans (hmax.trans
    ((hlim z hzu).1.ge_of_tendsto (hlim z hzu).2 (j+1)))
  dsimp only [f,δ] at hfin
  linarith only [hfin,hbad]

private theorem weak_subsolution_of_bounded_open_cover {n : ℕ} (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    {U : Set (BoundedLimitPoint n)} (hU : IsOpen U) (w : BoundedLimitPoint n → ℝ)
    (hbound : ∃ M : ℝ, ∀ z ∈ U, |w z| ≤ M)
    {ι : Type*} (V : ι → Set (BoundedLimitPoint n)) (hV : ∀ i, IsOpen (V i))
    (hsub : ∀ i, V i ⊆ U) (hcover : U ⊆ ⋃ i, V i)
    (hw : ∀ i, PParabolic.Coefficient.IsWeakSubsolution p A (V i) w) :
    PParabolic.Coefficient.IsWeakSubsolution p A U w := by
  choose G hG using hw
  obtain ⟨M, hM⟩ := hbound
  have hb (z : BoundedLimitPoint n) (_hz : z ∈ U) :
      ∃ V : Set (BoundedLimitPoint n), V ∈ 𝓝 z ∧ ∃ M : ℝ, ∀ y ∈ V ∩ U, |w y| ≤ M :=
    ⟨univ, univ_mem, M, fun y hy => hM y hy.2⟩
  obtain ⟨H, hH, heq, _⟩ :=
    Obstacle.Internal.LocalEnergy.Weak.locally_bounded_energy_and_profiles_of_cover_source
      p hU w hb V hV hsub hcover G (fun i => (hG i).1.rawEnergy)
  refine ⟨H, weakSign_of_open_cover
    (WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hU hH MemLp.zero) V hV hsub hcover ?_⟩
  intro i φ hφ
  have h := (hG i).2 φ hφ
  simp only [Pi.zero_apply, zero_mul, integral_zero] at h
  refine le_trans (le_of_eq (integral_congr_ae ?_)) h
  filter_upwards [heq i] with z hz
  simp only [weakIntegrand, hz]

private theorem weak_subsolution_eqOn {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    {A : StructureOperator n} [IsPStructure p ν Λ A] {U : Set (BoundedLimitPoint n)}
    (hU : IsOpen U) {u v : BoundedLimitPoint n → ℝ}
    (hu : PParabolic.Coefficient.IsWeakSubsolution p A U u) (heq : EqOn u v U) :
    PParabolic.Coefficient.IsWeakSubsolution p A U v := by
  obtain ⟨G, hG⟩ := hu
  have hae : u =ᵐ[volume.restrict U] v :=
    (ae_restrict_mem hU.measurableSet).mono fun _ hz => heq hz
  have hraw := Equation.LocalEnergy.Weak.raw_energy_congr_ae_open hG.1.rawEnergy hae
  refine ⟨G, WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hU hraw MemLp.zero, fun φ hφ => ?_⟩
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (hG.2 φ hφ)
  filter_upwards [hae] with z hz
  simp only [weakIntegrand, hz]

/-- On any open preterminal set where the old iterate is a subsolution,
common-top replacement followed by a maximum preserves its weak sign. -/
private theorem common_top_max_subsolution {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    {U : Set (BoundedLimitPoint n)} (hU : IsOpen U) (lo hi : Space n) (b c : ℝ) (hbc : b < c)
    (htop : ∀ z ∈ U, z.2 < c) (u h : BoundedLimitPoint n → ℝ)
    (huc : ContinuousOn u (closure (comparisonBox lo hi b c)))
    (hu : PParabolic.Coefficient.IsWeakSubsolution p A U u)
    (hhc : ContinuousOn h (closure (comparisonBox lo hi b c)))
    (hh : PParabolic.Coefficient.IsWeakSubsolution p A (comparisonBox lo hi b c) h)
    (hb : EqOn h u (comparisonBoundary lo hi b c))
    (huM : ∃ M : ℝ, ∀ z ∈ U, |u z| ≤ M) :
    PParabolic.Coefficient.IsWeakSubsolution p A U
      (parabolicModification (spatialBox lo hi ×ˢ Ioc b c) u (fun z => max (u z) (h z))) := by
  classical
  let Q := comparisonBox lo hi b c
  let P := spatialBox lo hi ×ˢ Ioc b c
  have hD : IsOpen (spatialBox lo hi) := Equation.Internal.Comparison.spatialBox_isOpen _ _
  have hQ : IsOpen Q := hD.prod isOpen_Ioo
  have hcl : closure Q = closure (spatialBox lo hi) ×ˢ Icc b c :=
    Equation.Internal.Comparison.comparisonBox_closure lo hi hbc
  have hC : IsCompact (closure Q) := by
    rw [hcl]
    exact (Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).prod isCompact_Icc
  obtain ⟨M, hM⟩ := huM
  obtain ⟨N, hN⟩ := hC.bddAbove_image hhc.abs
  let e (j : ℕ) : ℝ := ((j : ℝ) + 1)⁻¹
  have he (j : ℕ) : 0 < e j := inv_pos.mpr (by positivity)
  have he0 : Tendsto e atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  let v (j : ℕ) := parabolicModification Q u (fun z => max (u z) (h z - e j))
  have hvB (j : ℕ) (z : BoundedLimitPoint n) (hz : z ∈ U) : |v j z| ≤ max M N := by
    have huB := abs_le.mp ((hM z hz).trans (le_max_left M N))
    by_cases hzQ : z ∈ Q
    · have hhB := ((hN ⟨z, subset_closure hzQ, rfl⟩).trans (le_max_right M N))
      simp only [v, parabolicModification, Set.piecewise, if_pos hzQ]
      exact abs_le.mpr ⟨huB.1.trans (le_max_left _ _),
        max_le huB.2 ((sub_le_self _ (he j).le).trans (le_abs_self _ |>.trans hhB))⟩
    · simpa only [v, parabolicModification, Set.piecewise, if_neg hzQ] using abs_le.mpr huB
  have hvs (j : ℕ) : PParabolic.Coefficient.IsWeakSubsolution p A U (v j) := by
    let K := {z ∈ closure Q | u z ≤ h z - e j}
    have hK : IsClosed K := isClosed_closure.isClosed_le huc (hhc.sub continuousOn_const)
    have hKUQ : U ∩ K ⊆ Q := by
      intro z hz
      have hzcl := hz.2.1
      rw [hcl] at hzcl
      have hbad : z ∉ comparisonBoundary lo hi b c := by
        intro hzB
        have h_eq := hb hzB
        linarith only [hz.2.2, h_eq, he j]
      have hfront : z.1 ∉ frontier (spatialBox lo hi) := by
        intro hfront
        apply hbad
        rw [comparisonBoundary_eq_parabolicBoundary]
        exact Or.inr ⟨hfront, hzcl.2⟩
      have hbot : z.2 ≠ b := by
        intro heq
        apply hbad
        rw [comparisonBoundary_eq_parabolicBoundary]
        exact Or.inl ⟨hzcl.1, heq⟩
      have hsp : z.1 ∈ spatialBox lo hi := by
        by_contra hn
        exact hfront (by rw [hD.frontier_eq]; exact ⟨hzcl.1, hn⟩)
      exact ⟨hsp, lt_of_le_of_ne hzcl.2.1 (Ne.symm hbot), htop z hz.1⟩
    let V : Bool → Set (BoundedLimitPoint n) := fun i => if i then U ∩ Q else U \ K
    have hV (i : Bool) : IsOpen (V i) := by
      cases i
      · exact hU.sdiff hK
      · exact hU.inter hQ
    have hVU (i : Bool) : V i ⊆ U := by
      cases i
      · exact sdiff_subset
      · exact inter_subset_left
    refine weak_subsolution_of_bounded_open_cover p ν Λ A hU (v j) ⟨max M N, hvB j⟩
      V hV hVU ?_ ?_
    · intro z hz
      by_cases hzK : z ∈ K
      · exact mem_iUnion.mpr ⟨true, hz, hKUQ ⟨hz, hzK⟩⟩
      · exact mem_iUnion.mpr ⟨false, hz, hzK⟩
    · intro i
      cases i
      · refine weak_subsolution_eqOn (ν := ν) (Λ := Λ) (hV false) (hu.restrict (hV false) (hVU false)) ?_
        intro z hz
        change z ∈ U \ K at hz
        by_cases hzQ : z ∈ Q
        · have hzlt : h z - e j ≤ u z := le_of_lt (lt_of_not_ge
            (fun hzge => hz.2 ⟨subset_closure hzQ, hzge⟩))
          simp only [v, parabolicModification, Set.piecewise, if_pos hzQ, max_eq_left hzlt]
        · simp only [v, parabolicModification, Set.piecewise, if_neg hzQ]
      · obtain ⟨G, hG⟩ := hu.restrict (hV true) (hVU true)
        obtain ⟨H, hH⟩ := (hh.add_const (-e j)).restrict (hV true)
          (show V true ⊆ Q from inter_subset_right)
        refine weak_subsolution_eqOn (ν := ν) (Λ := Λ) (hV true)
          ⟨_, weakSubsolutionWith_max (ν := ν) (Λ := Λ) hG hH⟩ ?_
        intro z hz
        have hzQ : z ∈ Q := hz.2
        simp only [v, parabolicModification, Set.piecewise, if_pos hzQ, sub_eq_add_neg]
  let w := parabolicModification P u (fun z => max (u z) (h z))
  have hs : PParabolic.Coefficient.IsWeakSupersolution p A U (-w) := by
    refine bounded_weak_supersolution_limit hn p ν Λ A U hU (fun j => -v j) (-w)
      (fun j => by simpa only [neg_zero] using (hvs j).neg (ν := ν) (Λ := Λ)) ?_ ?_
    · intro K hKU hK
      refine ⟨max M N, fun j => (ae_restrict_mem hK.measurableSet).mono ?_⟩
      intro z hz
      simpa only [Pi.neg_apply, abs_neg] using hvB j z (hKU hz)
    · filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
      have hPQ : z ∈ P ↔ z ∈ Q :=
        ⟨fun h => ⟨h.1, h.2.1, htop z hz⟩, fun h => ⟨h.1, h.2.1, h.2.2.le⟩⟩
      by_cases hzQ : z ∈ Q
      · have ht : Tendsto (fun j => h z - e j) atTop (𝓝 (h z)) := by
          simpa only [sub_zero] using tendsto_const_nhds.sub he0
        simpa only [w, v, Pi.neg_apply, parabolicModification, Set.piecewise,
          if_pos hzQ, if_pos (hPQ.mpr hzQ)] using (tendsto_const_nhds.max ht).neg
      · simpa only [w, v, Pi.neg_apply, parabolicModification, Set.piecewise,
          if_neg hzQ, if_neg (mt hPQ.mp hzQ)] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => -u z) atTop (𝓝 (-u z)))
  simpa only [neg_neg, neg_zero] using hs.neg (ν := ν) (Λ := Λ)

/-- The strict noncontact sets of the finite KKS iterates carry weak
subsolutions. A newly active point has an open neighborhood given by the
homogeneous replacement. -/
private theorem kks_step_subsolution_off_contact {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    {U : Set (BoundedLimitPoint n)} (hU : IsOpen U) (lo hi : Space n) (b c : ℝ) (hbc : b < c)
    (htop : ∀ z ∈ U, z.2 < c) (ψ u h : BoundedLimitPoint n → ℝ)
    (hψ : ContinuousOn ψ U) (huc : ContinuousOn u U)
    (huQ : ContinuousOn u (closure (comparisonBox lo hi b c)))
    (hu : PParabolic.Coefficient.IsWeakSubsolution p A (U ∩ {z | ψ z < u z}) u)
    (hhc : ContinuousOn h (closure (comparisonBox lo hi b c)))
    (he : PParabolic.Coefficient.IsWeakSolution p A (comparisonBox lo hi b c) h)
    (hb : EqOn h u (comparisonBoundary lo hi b c))
    (huM : ∃ M : ℝ, ∀ z ∈ U, |u z| ≤ M) :
    let w := parabolicModification (spatialBox lo hi ×ˢ Ioc b c) u (fun z => max (u z) (h z))
    ContinuousOn w U →
    PParabolic.Coefficient.IsWeakSubsolution p A (U ∩ {z | ψ z < w z}) w := by
  classical
  intro w hwc
  let Q := comparisonBox lo hi b c
  let P := spatialBox lo hi ×ˢ Ioc b c
  let S := U ∩ {z | ψ z < w z}
  let T := U ∩ {z | ψ z < u z}
  let V := (S ∩ Q) ∩ {z | u z < h z}
  have hQ : IsOpen Q :=
    (Equation.Internal.Comparison.spatialBox_isOpen lo hi).prod isOpen_Ioo
  have hQcl : IsCompact (closure Q) := by
    rw [Equation.Internal.Comparison.comparisonBox_closure lo hi hbc]
    exact (Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).prod isCompact_Icc
  have hS : IsOpen S :=
    (hψ.prodMk hwc).isOpen_inter_preimage hU (isOpen_lt continuous_fst continuous_snd)
  have hT : IsOpen T :=
    (hψ.prodMk huc).isOpen_inter_preimage hU (isOpen_lt continuous_fst continuous_snd)
  have hV : IsOpen V := by
    have hc : ContinuousOn (fun z => (u z, h z)) (S ∩ Q) :=
      (huc.mono (inter_subset_left.trans inter_subset_left)).prodMk
        (hhc.mono (inter_subset_right.trans subset_closure))
    exact hc.isOpen_inter_preimage (hS.inter hQ) (isOpen_lt continuous_fst continuous_snd)
  have hwu (z : BoundedLimitPoint n) : u z ≤ w z := by
    by_cases hz : z ∈ P
    · simpa only [w, P, parabolicModification, Set.piecewise, if_pos hz] using le_max_left (u z) (h z)
    · simp only [w, P, parabolicModification, Set.piecewise, if_neg hz, le_refl]
  have hTS : T ⊆ S := fun z hz => ⟨hz.1, lt_of_lt_of_le (show ψ z < u z from hz.2) (hwu z)⟩
  have hVS : V ⊆ S := inter_subset_left.trans inter_subset_left
  obtain ⟨G, hG⟩ := he
  have hhs : PParabolic.Coefficient.IsWeakSubsolution p A Q h := ⟨G, hG.to_super_and_sub.2⟩
  obtain ⟨M, hM⟩ := huM
  obtain ⟨N, hN⟩ := hQcl.bddAbove_image hhc.abs
  have hwM : ∃ L : ℝ, ∀ z ∈ S, |w z| ≤ L := by
    refine ⟨max M N, fun z hz => ?_⟩
    have huB := (hM z hz.1).trans (le_max_left M N)
    by_cases hzP : z ∈ P
    · have hzQ : z ∈ Q := ⟨hzP.1, hzP.2.1, htop z hz.1⟩
      have hhB := (hN ⟨z, subset_closure hzQ, rfl⟩).trans (le_max_right M N)
      simp only [w, P, parabolicModification, Set.piecewise, if_pos hzP]
      exact abs_le.mpr ⟨(abs_le.mp huB).1.trans (le_max_left _ _),
        max_le (abs_le.mp huB).2 (abs_le.mp hhB).2⟩
    · simpa only [w, P, parabolicModification, Set.piecewise, if_neg hzP] using huB
  let C : Bool → Set (BoundedLimitPoint n) := fun i => if i then T else V
  have hC (i : Bool) : IsOpen (C i) := by cases i; exacts [hV, hT]
  have hCS (i : Bool) : C i ⊆ S := by cases i; exacts [hVS, hTS]
  refine weak_subsolution_of_bounded_open_cover p ν Λ A hS w hwM C hC hCS ?_ ?_
  · intro z hz
    by_cases hzT : z ∈ T
    · exact mem_iUnion.mpr ⟨true, hzT⟩
    · have hzu : u z ≤ ψ z := le_of_not_gt fun hlt => hzT ⟨hz.1, hlt⟩
      have hzw : ψ z < w z := hz.2
      have hzP : z ∈ P := by
        by_contra hn
        rw [show w z = u z by simp only [w, P, parabolicModification, Set.piecewise, if_neg hn]] at hzw
        exact (not_lt_of_ge hzu) hzw
      have hzh : u z < h z := by
        by_contra! hle
        rw [show w z = u z by simp only [w, P, parabolicModification, Set.piecewise,
          if_pos hzP, max_eq_left hle]] at hzw
        exact (not_lt_of_ge hzu) hzw
      exact mem_iUnion.mpr ⟨false, ⟨hz, hzP.1, hzP.2.1, htop z hz.1⟩, hzh⟩
  · intro i
    cases i
    · have hVQ : V ⊆ Q := inter_subset_left.trans inter_subset_right
      refine weak_subsolution_eqOn (ν := ν) (Λ := Λ) hV (hhs.restrict hV hVQ) ?_
      intro z hz
      have hzQ := hVQ hz
      have hzP : z ∈ P := ⟨hzQ.1, hzQ.2.1, hzQ.2.2.le⟩
      have hlt : u z < h z := hz.2
      simp only [w, P, parabolicModification, Set.piecewise, if_pos hzP, max_eq_right hlt.le]
    · exact common_top_max_subsolution hn p ν Λ A hT lo hi b c hbc
        (fun z hz => htop z hz.1) u h huQ hu hhc hhs hb
        ⟨M, fun z hz => hM z hz.1⟩

/-- Comparison of two synchronized replacement orbits against a constant
shift, including on the common top of the original closed cylinder. -/
private theorem kks_synchronized_le_add {n : ℕ} (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D : Set (Space n)) (b c : ℝ) (hbc : b < c)
    (B : ℕ → CommonTopBox D b c) (k : ℝ) (v w h g : ℕ → BoundedLimitPoint n → ℝ)
    (hh : ∀ j, let Q := comparisonBox (B j).lo (B j).hi (B j).bottom c
      ContinuousOn (h j) (closure Q) ∧ PParabolic.Coefficient.IsWeakSolution p A Q (h j) ∧
        EqOn (h j) (v j) (comparisonBoundary (B j).lo (B j).hi (B j).bottom c))
    (hg : ∀ j, let Q := comparisonBox (B j).lo (B j).hi (B j).bottom c
      ContinuousOn (g j) (closure Q) ∧ PParabolic.Coefficient.IsWeakSolution p A Q (g j) ∧
        EqOn (g j) (w j) (comparisonBoundary (B j).lo (B j).hi (B j).bottom c))
    (hvstep : ∀ j, v (j+1) = parabolicModification
      (spatialBox (B j).lo (B j).hi ×ˢ Ioc (B j).bottom c) (v j) (fun z => max (v j z) (h j z)))
    (hwstep : ∀ j, w (j+1) = parabolicModification
      (spatialBox (B j).lo (B j).hi ×ˢ Ioc (B j).bottom c) (w j) (fun z => max (w j z) (g j z)))
    (h₀ : ∀ z ∈ closure (spaceTimeCylinder D b c), v 0 z ≤ w 0 z + k) :
    ∀ j z, z ∈ closure (spaceTimeCylinder D b c) → v j z ≤ w j z + k := by
  classical
  intro j
  induction j with
  | zero => exact h₀
  | succ j ih =>
    let S := spatialBox (B j).lo (B j).hi
    let a := (B j).bottom
    let Q := comparisonBox (B j).lo (B j).hi a c
    let P := S ×ˢ Ioc a c
    have hac : a < c := (B j).bottom_mem.2
    have hcl : closure Q = closure S ×ˢ Icc a c :=
      Equation.Internal.Comparison.comparisonBox_closure _ _ hac
    have hP : P ⊆ closure Q := by
      rw [hcl]
      exact fun z hz => ⟨subset_closure hz.1, hz.2.1.le, hz.2.2⟩
    have hQ : closure Q ⊆ closure (spaceTimeCylinder D b c) := by
      rw [hcl, show spaceTimeCylinder D b c = D ×ˢ Ioo b c from rfl, closure_prod_eq,
        closure_Ioo hbc.ne]
      exact prod_mono ((B j).compactInside.trans subset_closure)
        (Icc_subset_Icc_left (B j).bottom_mem.1.le)
    have hB : parabolicBoundary S a c ⊆ closure Q := by
      rw [hcl]
      rintro z (⟨hx, ht⟩ | ⟨hx, ht⟩)
      · exact ⟨hx, (show z.2 = a from ht).symm ▸ left_mem_Icc.mpr hac.le⟩
      · exact ⟨frontier_subset_closure hx, ht⟩
    obtain ⟨G, hG⟩ := (hg j).2.1
    obtain ⟨H, hH⟩ := (hh j).2.1
    have hSc : IsOpen S := Equation.Internal.Comparison.spatialBox_isOpen _ _
    have hSb : Bornology.IsBounded S :=
      (Equation.Internal.Comparison.spatialBox_closure_isCompact _ _).isBounded.subset
        subset_closure
    have hgc : ContinuousOn (fun z => g j z + k) (closure Q) :=
      (hg j).1.add continuousOn_const
    have hle : ∀ z ∈ Q, h j z ≤ g j z + k :=
      continuous_local_order (ν := ν) (Λ := Λ) hSc hSb hac (hcl ▸ hgc) (hcl ▸ (hh j).1)
        (hG.to_super_and_sub.1.add_const k) hH.to_super_and_sub.2 (fun z hz => by
          have hzB : z ∈ comparisonBoundary (B j).lo (B j).hi a c := by
            rwa [comparisonBoundary_eq_parabolicBoundary]
          rw [(hh j).2.2 hzB, (hg j).2.2 hzB]
          exact ih z (hQ (hB hz)))
    have hleC := le_on_closure hle (hh j).1 hgc
    intro z hz
    rw [hvstep j, hwstep j]
    change parabolicModification P (v j) (fun z => max (v j z) (h j z)) z ≤
      parabolicModification P (w j) (fun z => max (w j z) (g j z)) z + k
    by_cases hzP : z ∈ P
    · simp only [parabolicModification, Set.piecewise, if_pos hzP]
      exact max_le ((ih z hz).trans (add_le_add (le_max_left _ _) le_rfl))
        ((hleC (hP hzP)).trans (add_le_add (le_max_right _ _) le_rfl))
    · simpa only [parabolicModification, Set.piecewise, if_neg hzP] using ih z hz

/-- A bound between the starting obstacles also bounds the pointwise limits
of synchronized replacements. It can be applied in both directions. -/
private theorem kks_synchronized_limit_le_add {n : ℕ} {D : Set (Space n)} {b c k : ℝ}
    {v w : ℕ → BoundedLimitPoint n → ℝ} {u u' : BoundedLimitPoint n → ℝ}
    (hvw : ∀ j z, z ∈ closure (spaceTimeCylinder D b c) → v j z ≤ w j z + k)
    (hv : ∀ z ∈ spaceTimeCylinder D b c, Tendsto (fun j => v j z) atTop (𝓝 (u z)))
    (hw : ∀ z ∈ spaceTimeCylinder D b c, Tendsto (fun j => w j z) atTop (𝓝 (u' z))) :
    ∀ z ∈ spaceTimeCylinder D b c, u z ≤ u' z + k :=
  fun z hz => le_of_tendsto_of_tendsto (hv z hz) ((hw z hz).add_const k)
    (Eventually.of_forall fun j => hvw j z (subset_closure hz))

/-- Flatten the obstacle in a neighborhood of a point with a uniform
perturbation. The flattened value is a constant homogeneous datum there. -/
private theorem kks_exists_locally_constant_perturbation {n : ℕ}
    {X : Set (BoundedLimitPoint n)} {ψ : BoundedLimitPoint n → ℝ} (hψ : ContinuousOn ψ X)
    {z : BoundedLimitPoint n} (hz : z ∈ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : BoundedLimitPoint n → ℝ, ContinuousOn q X ∧
      (∀ y, |q y - ψ y| ≤ ε) ∧
      (∀ᶠ y in 𝓝[X] z, q y = ψ z) := by
  let q (y : BoundedLimitPoint n) := max (ψ y - ε) (min (ψ y + ε) (ψ z))
  refine ⟨q, (hψ.sub continuousOn_const).sup'
    ((hψ.add continuousOn_const).inf' continuousOn_const), ?_, ?_⟩
  · intro y
    have hlo : ψ y - ε ≤ q y := le_max_left _ _
    have hhi : q y ≤ ψ y + ε := max_le (by linarith only [hε]) (min_le_left _ _)
    exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩
  · have hsmall := (hψ z hz).eventually (Metric.ball_mem_nhds (ψ z) hε)
    filter_upwards [hsmall] with y hy
    have hdiff : |ψ y - ψ z| < ε := by
      simpa only [Metric.mem_ball, Real.dist_eq] using hy
    obtain ⟨hl, hh⟩ := abs_lt.mp hdiff
    have hmin : ψ z ≤ ψ y + ε := by linarith only [hl]
    have hmax : ψ y - ε ≤ ψ z := by linarith only [hh]
    simp only [q, min_eq_right hmin, max_eq_right hmax]

/-- The hypotheses and conclusions for the fixed-field alternating maximum replacements. -/
private abbrev KKSMaxSteps {n : ℕ} (p : Exponent) (A : StructureOperator n)
    {D : Set (Space n)} {b c : ℝ} (B : ℕ → CommonTopBox D b c)
    (h w : ℕ → BoundedLimitPoint n → ℝ) : Prop :=
  ∀ j, let Q := comparisonBox (B j).lo (B j).hi (B j).bottom c
    ContinuousOn (h j) (closure Q) ∧ PParabolic.Coefficient.IsWeakSolution p A Q (h j) ∧
    EqOn (h j) (w j) (comparisonBoundary (B j).lo (B j).hi (B j).bottom c) ∧
    w (j + 1) = parabolicModification (spatialBox (B j).lo (B j).hi ×ˢ Ioc (B j).bottom c)
      (w j) (fun z => max (w j z) (h j z))

/-- If the previous iterate is a weak subsolution on a closed preterminal
buffer, a common-top replacement is exact below the shortened top. -/
private theorem kks_step_exact_on_shortened_box {n : ℕ} (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    {D : Set (Space n)} {b c : ℝ} (B : ℕ → CommonTopBox D b c)
    (h w : ℕ → BoundedLimitPoint n → ℝ) (hw : ∀ j, ContinuousOn (w j) (closure (spaceTimeCylinder D b c)))
    (hs : KKSMaxSteps p A B h w)
    {V : Set (BoundedLimitPoint n)} (hVU : V ⊆ spaceTimeCylinder D b c)
    (j : ℕ) {d : ℝ} (hd : (B j).bottom < d) (hdc : d < c)
    (hcl : closure (comparisonBox (B j).lo (B j).hi (B j).bottom d) ⊆ V)
    (hsub : PParabolic.Coefficient.IsWeakSubsolution p A V (w j)) :
    EqOn (w (j+1)) (h j) (comparisonBox (B j).lo (B j).hi (B j).bottom d) := by
  let E := spatialBox (B j).lo (B j).hi
  let a := (B j).bottom
  let Q := spaceTimeCylinder E a d
  have hE : IsOpen E := Equation.Internal.Comparison.spatialBox_isOpen _ _
  have hQ : IsOpen Q := hE.prod isOpen_Ioo
  have hC : closure Q = closure E ×ˢ Icc a d := by
    change closure (E ×ˢ Ioo a d) = _
    rw [closure_prod_eq, closure_Ioo hd.ne]
  have hQc : Q ⊆ spaceTimeCylinder E a c := prod_mono subset_rfl (Ioo_subset_Ioo_right hdc.le)
  have hQcl : closure E ×ˢ Icc a d ⊆ closure (comparisonBox (B j).lo (B j).hi a c) := by
    rw [Equation.Internal.Comparison.comparisonBox_closure _ _ (B j).bottom_mem.2]
    exact prod_mono subset_rfl (Icc_subset_Icc_right hdc.le)
  obtain ⟨G, hG⟩ := hsub
  obtain ⟨H, hH⟩ := (hs j).2.1
  have hord := continuous_local_order (ν := ν) (Λ := Λ) hE
    ((Equation.Internal.Comparison.spatialBox_closure_isCompact (B j).lo (B j).hi).isBounded.subset
      subset_closure) hd ((hs j).1.mono hQcl)
    ((hw j).mono (hC ▸ (hcl.trans (hVU.trans subset_closure))))
    (hH.to_super_and_sub.1.restrict hQ hQc)
    (hG.restrict hQ (subset_closure.trans hcl))
  intro z hz
  have hle := hord (fun y hy => by
    apply ((hs j).2.2.1 _).symm.le
    rw [comparisonBoundary_eq_parabolicBoundary]
    rcases hy with hy | ⟨hy, ht⟩
    · exact Or.inl hy
    · exact Or.inr ⟨hy, Icc_subset_Icc_right hdc.le ht⟩) z hz
  have hp : z ∈ spatialBox (B j).lo (B j).hi ×ˢ Ioc (B j).bottom c := ⟨hz.1, hz.2.1, (hz.2.2.trans hdc).le⟩
  rw [(hs j).2.2.2]
  simp only [parabolicModification, Set.piecewise, if_pos hp, max_eq_right hle]

/-- A fixed buffered box acquires a cofinal family of actual homogeneous
replacements once all late iterates are weak subsolutions on its buffer. -/
private theorem kks_recurrent_homogeneous_near {n : ℕ} (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    {D : Set (Space n)} {b c : ℝ} (B : ℕ → CommonTopBox D b c)
    (hB : RecurrentBoxSchedule B)
    (h w : ℕ → BoundedLimitPoint n → ℝ) (hw : ∀ j, ContinuousOn (w j) (closure (spaceTimeCylinder D b c)))
    (hs : KKSMaxSteps p A B h w)
    {V : Set (BoundedLimitPoint n)} (hV : IsOpen V) (hVU : V ⊆ spaceTimeCylinder D b c)
    (N : ℕ) (hsub : ∀ j ≥ N, PParabolic.Coefficient.IsWeakSubsolution p A V (w j))
    (z : BoundedLimitPoint n) (hz : z ∈ V) :
    ∃ (E : Set (Space n)) (a d : ℝ) (σ : ℕ → ℕ),
      IsOpen E ∧ a < d ∧ z ∈ spaceTimeCylinder E a d ∧ spaceTimeCylinder E a d ⊆ V ∧
      Tendsto σ atTop atTop ∧
      (∀ j, ContinuousOn (h (σ j)) (spaceTimeCylinder E a d) ∧
        PParabolic.Coefficient.IsWeakSolution p A (spaceTimeCylinder E a d) (h (σ j)) ∧
        EqOn (w (σ j+1)) (h (σ j)) (spaceTimeCylinder E a d)) := by
  obtain ⟨lo, hi, s, t, _, hst, hzP, hPV, _⟩ :=
    Analysis.Internal.Comparison.exists_comparisonBox_cover V hV z hz
  let P := comparisonBox lo hi s t
  have hP : IsOpen P := (Equation.Internal.Comparison.spatialBox_isOpen lo hi).prod isOpen_Ioo
  obtain ⟨l, r, a, d, _, had, hzQ, hQP, hK⟩ :=
    Analysis.Internal.Comparison.exists_comparisonBox_cover P hP z hzP
  let E := spatialBox l r
  let Q := comparisonBox l r a d
  have hQ : IsOpen Q := (Equation.Internal.Comparison.spatialBox_isOpen l r).prod isOpen_Ioo
  have hQV : Q ⊆ V := subset_closure.trans (hQP.trans (subset_closure.trans hPV))
  have hLc : (closure Q).Nonempty := ⟨z, subset_closure hzQ⟩
  have hLQ : closure Q ⊆ spatialBox lo hi ×ˢ Ioi s := fun y hy =>
    ⟨(hQP hy).1, (hQP hy).2.1⟩
  have hLt : ∀ y ∈ closure Q, y.2 ≤ t := fun y hy => (hQP hy).2.2.le
  choose σ hσN hσQ hσE hσt using fun k =>
    recurrent_inset_of_compact B hB hst (hPV.trans hVU) hK hLc hLQ hLt (max N k)
  refine ⟨E, a, d, σ, Equation.Internal.Comparison.spatialBox_isOpen l r, had, hzQ, hQV,
    tendsto_atTop_mono (fun k => (le_max_right N k).trans (hσN k)) tendsto_id, ?_⟩
  have htc : t < c := by
    have hzT : (z.1,t) ∈ closure P := by
      rw [show P = comparisonBox lo hi s t from rfl,
        Equation.Internal.Comparison.comparisonBox_closure _ _ hst]
      exact ⟨subset_closure hzP.1, right_mem_Icc.mpr hst.le⟩
    exact (hVU (hPV hzT)).2.2
  intro k
  let j := σ k
  let W := comparisonBox (B j).lo (B j).hi (B j).bottom t
  have hQW : Q ⊆ W := fun y hy =>
    ⟨(hσQ k (subset_closure hy)).1, (hσQ k (subset_closure hy)).2,
      (hQP (subset_closure hy)).2.2⟩
  have hWQ : W ⊆ comparisonBox (B j).lo (B j).hi (B j).bottom c :=
    fun y hy => ⟨hy.1, hy.2.1, hy.2.2.trans htc⟩
  have hWV : closure W ⊆ V := by
    apply Subset.trans _ hPV
    rw [show W = comparisonBox (B j).lo (B j).hi (B j).bottom t from rfl,
      Equation.Internal.Comparison.comparisonBox_closure _ _ (hσt k).2,
      Equation.Internal.Comparison.comparisonBox_closure _ _ hst]
    exact prod_mono ((hσE k).trans subset_closure) (Icc_subset_Icc_left (hσt k).1.le)
  obtain ⟨G, hG⟩ := (hs j).2.1
  exact ⟨(hs j).1.mono (hQW.trans (hWQ.trans subset_closure)),
    ⟨G, hG.restrict hQ (hQW.trans hWQ)⟩,
    (kks_step_exact_on_shortened_box p ν Λ A B h w hw hs hVU j (hσt k).2 htc hWV
      (hsub j ((le_max_left N k).trans (hσN k)))).mono hQW⟩

/-- Uniform local modulus and bounded weak closure on both signs apply on
the fixed smaller cylinder shared by the recurrent replacements. -/
private theorem kks_homogeneous_pointwise_limit {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (hmod : HomogeneousInteriorModulus p A)
    {E : Set (Space n)} {a d : ℝ} (hE : IsOpen E) (had : a < d)
    (f : ℕ → BoundedLimitPoint n → ℝ) (u : BoundedLimitPoint n → ℝ)
    (hf : ∀ j, ContinuousOn (f j) (spaceTimeCylinder E a d) ∧
      PParabolic.Coefficient.IsWeakSolution p A (spaceTimeCylinder E a d) (f j))
    (M : ℝ) (hM : ∀ j z, z ∈ spaceTimeCylinder E a d → |f j z| ≤ M)
    (hl : ∀ z ∈ spaceTimeCylinder E a d, Tendsto (fun j => f j z) atTop (𝓝 (u z))) :
    ContinuousOn u (spaceTimeCylinder E a d) ∧
      PParabolic.Coefficient.IsWeakSolution p A (spaceTimeCylinder E a d) u := by
  let Q := spaceTimeCylinder E a d
  have hQ : IsOpen Q := hE.prod isOpen_Ioo
  constructor
  · intro z hz
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hQ.mem_nhds hz)
    let K := Metric.closedBall z (r/2)
    have hKQ : K ⊆ Q := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
    have hzK : z ∈ K := Metric.mem_closedBall_self (half_pos hr).le
    obtain ⟨α, C, hα, _, hC, hboundK⟩ := hmod E a d hE had K
      (isCompact_closedBall _ _) hKQ M
    have hest (j : ℕ) (y : BoundedLimitPoint n) (hy : y ∈ K) :
        |f j y - f j z| ≤ C * dist y z ^ α := by
      obtain ⟨g, hgc, hgf, hg⟩ := hboundK (f j) (hf j).2
        ((ae_restrict_mem hQ.measurableSet).mono fun x hx => hM j x hx)
      have he := Measure.eqOn_open_of_ae_eq hgf hQ hgc (hf j).1
      rw [← he (hKQ hy), ← he hz]
      exact hg y hy z hzK
    have hlu (y : BoundedLimitPoint n) (hy : y ∈ K) : |u y - u z| ≤ C * dist y z ^ α :=
      le_of_tendsto (((hl y (hKQ hy)).sub (hl z hz)).abs)
        (Eventually.of_forall fun j => hest j y hy)
    have hc : ContinuousAt (fun t : ℝ => C * t ^ α) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr hα.le))
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨s, hs, hsε⟩ := (Metric.continuousAt_iff.mp hc) ε hε
    refine ⟨min s (r/2), lt_min hs (half_pos hr), ?_⟩
    intro y _ hy
    have hyK : y ∈ K := (hy.trans_le (min_le_right s (r/2))).le
    have hys : dist (dist y z) 0 < s := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
      exact hy.trans_le (min_le_left s (r/2))
    have hsmall := hsε hys
    rw [Real.zero_rpow hα.ne', mul_zero, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hC.le (Real.rpow_nonneg dist_nonneg _))] at hsmall
    rw [Real.dist_eq]
    exact (hlu y hyK).trans_lt hsmall
  · have hlim : ∀ᵐ z ∂volume.restrict Q, Tendsto (fun j => f j z) atTop (𝓝 (u z)) :=
      (ae_restrict_mem hQ.measurableSet).mono fun z hz => hl z hz
    have hsup (j : ℕ) : PParabolic.Coefficient.IsWeakSupersolution p A Q (f j) :=
      (PParabolic.Coefficient.isWeakSolution_iff_super_and_sub.mp (hf j).2).1
    have hinf (j : ℕ) : PParabolic.Coefficient.IsWeakSupersolution p A Q (-f j) := by
      obtain ⟨G, hG⟩ := (hf j).2
      exact ⟨-G, by simpa only [neg_zero] using hG.to_super_and_sub.2.neg (ν := ν) (Λ := Λ)⟩
    have hMb (K : Set (BoundedLimitPoint n)) (hK : K ⊆ Q) (hKc : IsCompact K) :
        ∃ M : ℝ, ∀ j, ∀ᵐ z ∂volume.restrict K, |f j z| ≤ M :=
      ⟨M, fun j => (ae_restrict_mem hKc.measurableSet).mono fun z hz => hM j z (hK hz)⟩
    have hs := bounded_weak_supersolution_limit hn p ν Λ A Q hQ f u hsup hMb hlim
    have hi := bounded_weak_supersolution_limit hn p ν Λ A Q hQ
      (fun j => -f j) (-u) hinf (by simpa only [Pi.neg_apply, abs_neg] using hMb)
      (hlim.mono fun _ hz => hz.neg)
    have ht : PParabolic.Coefficient.IsWeakSubsolution p A Q u := by
      simpa only [neg_neg, neg_zero] using hi.neg (ν := ν) (Λ := Λ)
    exact PParabolic.Coefficient.isWeakSolution_iff_super_and_sub.mpr ⟨hs, ht⟩

private theorem kks_limit_homogeneous_near {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A] (hmod : HomogeneousInteriorModulus p A)
    {D : Set (Space n)} {b c : ℝ} (B : ℕ → CommonTopBox D b c) (hB : RecurrentBoxSchedule B)
    (h w : ℕ → BoundedLimitPoint n → ℝ) (u : BoundedLimitPoint n → ℝ)
    (hw : ∀ j, ContinuousOn (w j) (closure (spaceTimeCylinder D b c)))
    (hs : KKSMaxSteps p A B h w)
    (M : ℝ) (hM : ∀ j z, z ∈ spaceTimeCylinder D b c → |w j z| ≤ M)
    (hlim : ∀ z ∈ spaceTimeCylinder D b c, Tendsto (fun j => w j z) atTop (𝓝 (u z)))
    {V : Set (BoundedLimitPoint n)} (hV : IsOpen V) (hVU : V ⊆ spaceTimeCylinder D b c)
    (N : ℕ) (hsub : ∀ j ≥ N, PParabolic.Coefficient.IsWeakSubsolution p A V (w j))
    (z : BoundedLimitPoint n) (hz : z ∈ V) :
    ∃ Q : Set (BoundedLimitPoint n), IsOpen Q ∧ z ∈ Q ∧ Q ⊆ V ∧ ContinuousOn u Q ∧
      PParabolic.Coefficient.IsWeakSolution p A Q u := by
  obtain ⟨E, a, d, σ, hE, had, hzQ, hQV, hσ, hsigma⟩ :=
    kks_recurrent_homogeneous_near p ν Λ A B hB h w hw hs hV hVU N hsub z hz
  let Q := spaceTimeCylinder E a d
  have hσ' : Tendsto (fun j => σ j + 1) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_succ (σ j)) hσ
  have hfc (y : BoundedLimitPoint n) (hy : y ∈ Q) :
      Tendsto (fun j => h (σ j) y) atTop (𝓝 (u y)) :=
    ((hlim y (hVU (hQV hy))).comp hσ').congr (fun j => (hsigma j).2.2 hy)
  have hbound (j : ℕ) (y : BoundedLimitPoint n) (hy : y ∈ Q) : |h (σ j) y| ≤ M := by
    rw [← (hsigma j).2.2 hy]
    exact hM _ _ (hVU (hQV hy))
  obtain ⟨hc, hsol⟩ := kks_homogeneous_pointwise_limit hn p ν Λ A hmod hE had
    (fun j => h (σ j)) u (fun j => ⟨(hsigma j).1, (hsigma j).2.1⟩) M hbound hfc
  exact ⟨Q, hE.prod isOpen_Ioo, hzQ, hQV, hc, hsol⟩

/-- The box solve must attain its closed parabolic data. With this input the
KKS orbit has the required continuity, bounds and increasing pointwise limit. -/
private theorem kks_orbit_with_fixed_schedule {n : ℕ} (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (F : FittedBoxes n) (b c : ℝ) (hbc : b < c)
    (B : ℕ → CommonTopBox F.base b c)
    (ψ : Space n × ℝ → ℝ) (hψ : ContinuousOn ψ (closure (spaceTimeCylinder F.base b c)))
    (hsolve : ∀ (Q : CommonTopBox F.base b c) (g : Space n × ℝ → ℝ),
      ContinuousOn g (closure (spaceTimeCylinder F.base b c)) →
      ∃ s : Space n × ℝ → ℝ,
        ContinuousOn s (closure (comparisonBox Q.lo Q.hi Q.bottom c)) ∧
        PParabolic.Coefficient.IsWeakSolution p A (comparisonBox Q.lo Q.hi Q.bottom c) s ∧
        EqOn s g (comparisonBoundary Q.lo Q.hi Q.bottom c)) :
    ∃ u : Space n × ℝ → ℝ,
      (∃ h w : ℕ → Space n × ℝ → ℝ, w 0 = ψ ∧
        (∀ j, ContinuousOn (w j) (closure (spaceTimeCylinder F.base b c))) ∧
        (∀ j, let Q := comparisonBox (B j).lo (B j).hi (B j).bottom c
          ContinuousOn (h j) (closure Q) ∧ PParabolic.Coefficient.IsWeakSolution p A Q (h j) ∧
          EqOn (h j) (w j) (comparisonBoundary (B j).lo (B j).hi (B j).bottom c) ∧
          w (j + 1) = parabolicModification (spatialBox (B j).lo (B j).hi ×ˢ Ioc (B j).bottom c)
            (w j) (fun z => max (w j z) (h j z))) ∧
        (∃ M : ℝ, ∀ j z, z ∈ spaceTimeCylinder F.base b c → |w j z| ≤ M) ∧
        (∀ z ∈ spaceTimeCylinder F.base b c,
          Monotone (fun j => w j z) ∧ Tendsto (fun j => w j z) atTop (𝓝 (u z)))) ∧
      LowerSemicontinuousOn u (spaceTimeCylinder F.base b c) ∧
      (∀ z ∈ spaceTimeCylinder F.base b c, ψ z ≤ u z) := by
  classical
  let U := spaceTimeCylinder F.base b c
  let K := closure U
  have hcl : K = closure F.base ×ˢ Icc b c := by
    change closure (F.base ×ˢ Ioo b c) = _
    rw [closure_prod_eq, closure_Ioo hbc.ne]
  have hK : IsCompact K := by
    rw [hcl, FittedBoxes.base, closure_iUnion_of_finite]
    exact (isCompact_iUnion fun i =>
      Equation.Internal.Comparison.spatialBox_closure_isCompact (F.lo i) (F.hi i)).prod
      isCompact_Icc
  obtain ⟨A₀,hA₀⟩ := hK.bddAbove_image hψ.abs
  let M := max A₀ 0
  have hstart (z : Space n × ℝ) (hz : z ∈ K) : |ψ z| ≤ M :=
    (hA₀ ⟨z,hz,rfl⟩).trans (le_max_left _ _)
  let X := {g : Space n × ℝ → ℝ // ContinuousOn g K ∧ ∀ z ∈ K, |g z| ≤ M}
  choose solve hsol using fun j (g : X) => hsolve (B j) g.val g.property.1
  let P (j : ℕ) := spatialBox (B j).lo (B j).hi ×ˢ Ioc (B j).bottom c
  let next (j : ℕ) (g : X) :=
    parabolicModification (P j) g.val fun z => max (g.val z) (solve j g z)
  have hnext (j : ℕ) (g : X) : ContinuousOn (next j g) K ∧ ∀ z ∈ K, |next j g z| ≤ M := by
    let Q := B j
    let E := spatialBox Q.lo Q.hi
    let V := spaceTimeCylinder E Q.bottom c
    let S := E ×ˢ Ioi Q.bottom
    have hE : IsOpen E := Equation.Internal.Comparison.spatialBox_isOpen _ _
    have hEb := (Equation.Internal.Comparison.spatialBox_closure_isCompact Q.lo Q.hi).isBounded.subset
      (subset_closure : E ⊆ closure E)
    have hS : IsOpen S := hE.prod isOpen_Ioi
    have hclS : closure S = closure E ×ˢ Ici Q.bottom := by
      rw [show S = E ×ˢ Ioi Q.bottom from rfl, closure_prod_eq, closure_Ioi]
    have hclV : closure V = closure E ×ˢ Icc Q.bottom c :=
      Equation.Internal.Comparison.comparisonBox_closure _ _ Q.bottom_mem.2
    have hVK : closure V ⊆ K := by
      rw [hcl, hclV]
      exact prod_mono (Q.compactInside.trans subset_closure)
        (Icc_subset_Icc_left Q.bottom_mem.1.le)
    have hbd : parabolicBoundary E Q.bottom c ⊆ closure V := by
      rw [hclV]
      rintro z (⟨hz, ht⟩ | ⟨hz, ht⟩)
      · exact ⟨hz, (show z.2 = Q.bottom from ht).symm ▸ left_mem_Icc.mpr Q.bottom_mem.2.le⟩
      · exact ⟨frontier_subset_closure hz,ht⟩
    have hsolC : ContinuousOn (solve j g) (closure V) := (hsol j g).1
    have htrace : EqOn (solve j g) g.val (parabolicBoundary E Q.bottom c) := (hsol j g).2.2
    constructor
    · have hEq : EqOn (S.piecewise (fun z => max (g.val z) (solve j g z)) g.val) (next j g) K := by
        intro z hz
        have hzt : z.2 ≤ c := by rw [hcl] at hz; exact hz.2.2
        have hp : z ∈ S ↔ z ∈ P j := ⟨fun h => ⟨h.1,h.2,hzt⟩, fun h => ⟨h.1,h.2.1⟩⟩
        by_cases hzS : z ∈ S <;> simp [next, parabolicModification, Set.piecewise, hzS, ← hp]
      apply ContinuousOn.congr _ (fun z hz => (hEq hz).symm)
      refine ContinuousOn.piecewise ?_ ?_ (g.property.1.mono inter_subset_left)
      · rintro z ⟨hz, hzf⟩
        have hzt : z.2 ≤ c := by rw [hcl] at hz; exact hz.2.2
        have hzcl := frontier_subset_closure hzf
        rw [hclS] at hzcl
        have hnot : z ∉ S := ((hS.frontier_eq ▸ hzf) : z ∈ closure S \ S).2
        have hzbd : z ∈ parabolicBoundary E Q.bottom c := by
          by_cases hE' : z.1 ∈ E
          · exact Or.inl ⟨hzcl.1,le_antisymm (le_of_not_gt fun h => hnot ⟨hE',h⟩) hzcl.2⟩
          · exact Or.inr ⟨hE.frontier_eq.symm ▸ ⟨hzcl.1,hE'⟩,hzcl.2,hzt⟩
        exact max_eq_left (htrace hzbd).le
      · have hsmall : K ∩ closure S ⊆ closure V := by
          rw [hclS, hclV]
          rintro z ⟨hz,hz'⟩
          rw [hcl] at hz
          exact ⟨hz'.1,hz'.2,hz.2.2⟩
        exact (g.property.1.mono inter_subset_left).sup' (hsolC.mono hsmall)
    · intro z hz
      by_cases hp : z ∈ P j
      · have hzc : z ∈ closure V := by
          rw [hclV]
          exact ⟨subset_closure hp.1, hp.2.1.le, hp.2.2⟩
        obtain ⟨J,hJ⟩ := (hsol j g).2.1
        obtain ⟨G,hG⟩ := PParabolic.Coefficient.Internal.weakSupersolution_const (p := p) (ν := ν) (Λ := Λ) (A := A)
          (hE.prod isOpen_Ioo : IsOpen V) M
        have hle : ∀ z ∈ V, solve j g z ≤ M :=
          continuous_local_order (ν := ν) (Λ := Λ) hE hEb Q.bottom_mem.2
            continuousOn_const (hclV ▸ hsolC) hG hJ.to_super_and_sub.2 (fun z hz => by
              rw [htrace hz]
              exact (le_abs_self _).trans (g.property.2 z (hVK (hbd hz))))
        have hcap := le_on_closure hle hsolC continuousOn_const hzc
        have hg := abs_le.mp (g.property.2 z hz)
        simpa only [next, parabolicModification, Set.piecewise, if_pos hp] using
          abs_le.mpr ⟨hg.1.trans (le_max_left _ _), max_le hg.2 hcap⟩
      · simpa only [next, parabolicModification, Set.piecewise, if_neg hp] using g.property.2 z hz
  let s : ℕ → X := Nat.rec ⟨ψ,hψ,hstart⟩ (fun j g => ⟨next j g,hnext j g⟩)
  let w (j : ℕ) := (s j).val
  let h (j : ℕ) := solve j (s j)
  let u (z : Space n × ℝ) := ⨆ j, w j z
  have hmono (z : Space n × ℝ) : Monotone (fun j => w j z) :=
    monotone_nat_of_le_succ fun j => by
      change w j z ≤ next j (s j) z
      by_cases hz : z ∈ P j
      · simpa only [next, parabolicModification, Set.piecewise, if_pos hz] using
          (le_max_left (w j z) (h j z))
      · simp only [next, parabolicModification, Set.piecewise, if_neg hz, w, le_refl]
  have hbdd (z : Space n × ℝ) (hz : z ∈ U) : BddAbove (range fun j => w j z) :=
    ⟨M, by rintro _ ⟨j,rfl⟩; exact (le_abs_self _).trans ((s j).property.2 z (subset_closure hz))⟩
  refine ⟨u, ⟨h,w,rfl,fun j => (s j).property.1,fun j => ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact ⟨(hsol j (s j)).1, (hsol j (s j)).2.1, (hsol j (s j)).2.2, rfl⟩
  · exact ⟨M, fun j z hz => (s j).property.2 z (subset_closure hz)⟩
  · exact fun z hz => ⟨hmono z, tendsto_atTop_ciSup (hmono z) (hbdd z hz)⟩
  · exact lowerSemicontinuousOn_ciSup hbdd
      (fun j => ((s j).property.1.mono subset_closure).lowerSemicontinuousOn)
  · exact fun z hz => le_ciSup (hbdd z hz) 0

private theorem kks_weak_subsolution_const {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    {A : StructureOperator n} [IsPStructure p ν Λ A]
    {U : Set (BoundedLimitPoint n)} (hU : IsOpen U) (m : ℝ) :
    PParabolic.Coefficient.IsWeakSubsolution p A U (fun _ => m) := by
  have h := PParabolic.Coefficient.Internal.weakSupersolution_const (p := p) (ν := ν) (Λ := Λ) (A := A) hU (-m)
  simpa only [Pi.neg_def, neg_neg, neg_zero] using h.neg (ν := ν) (Λ := Λ)

private theorem kks_step_closure_subset {n : ℕ} {D : Set (Space n)} {b c : ℝ}
    (Q : CommonTopBox D b c) (hbc : b < c) :
    closure (comparisonBox Q.lo Q.hi Q.bottom c) ⊆ closure (spaceTimeCylinder D b c) := by
  rw [Equation.Internal.Comparison.comparisonBox_closure _ _ Q.bottom_mem.2]
  change closure (spatialBox Q.lo Q.hi) ×ˢ Icc Q.bottom c ⊆ closure (D ×ˢ Ioo b c)
  rw [closure_prod_eq, closure_Ioo hbc.ne]
  exact prod_mono (Q.compactInside.trans subset_closure) (Icc_subset_Icc_left Q.bottom_mem.1.le)

/-- The finite strict sets are weak subsolution regions. -/
private theorem kks_finite_subsolution {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) {b c : ℝ} (hbc : b < c)
    (B : ℕ → CommonTopBox D b c) (h w : ℕ → BoundedLimitPoint n → ℝ) (ψ : BoundedLimitPoint n → ℝ)
    (hzero : w 0 = ψ)
    (hψ : ContinuousOn ψ (closure (spaceTimeCylinder D b c)))
    (hw : ∀ j, ContinuousOn (w j) (closure (spaceTimeCylinder D b c)))
    (hs : KKSMaxSteps p A B h w)
    (M : ℝ) (hM : ∀ j z, z ∈ spaceTimeCylinder D b c → |w j z| ≤ M) :
    ∀ j, PParabolic.Coefficient.IsWeakSubsolution p A
      (spaceTimeCylinder D b c ∩ {z | ψ z < w j z}) (w j) := by
  let U := spaceTimeCylinder D b c
  have hU : IsOpen U := hD.prod isOpen_Ioo
  intro j
  induction j with
  | zero =>
    have hset : U ∩ {z | ψ z < w 0 z} = ∅ := by simp [hzero]
    rw [hset]
    have hcon := kks_weak_subsolution_const (p := p) (ν := ν) (Λ := Λ) (A := A)
      (isOpen_empty : IsOpen (∅ : Set (BoundedLimitPoint n))) 0
    exact weak_subsolution_eqOn (ν := ν) (Λ := Λ) isOpen_empty hcon (fun z hz => hz.elim)
  | succ j ih =>
    have hj := kks_step_subsolution_off_contact hn p ν Λ A hU
      (B j).lo (B j).hi (B j).bottom c (B j).bottom_mem.2
      (fun z hz => hz.2.2) ψ (w j) (h j)
      (hψ.mono subset_closure) ((hw j).mono subset_closure)
      ((hw j).mono (kks_step_closure_subset (B j) hbc))
      ih (hs j).1 (hs j).2.1 (hs j).2.2.1 ⟨M, hM j⟩
    rw [← (hs j).2.2.2] at hj
    exact hj ((hw (j+1)).mono subset_closure)

/-- The fixed strict gap of one finite iterate gives a buffered subsolution
region for every later iterate. -/
private theorem kks_limit_noncontact {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A] (hmod : HomogeneousInteriorModulus p A)
    {D : Set (Space n)} (hD : IsOpen D) {b c : ℝ} (hbc : b < c)
    (B : ℕ → CommonTopBox D b c) (hB : RecurrentBoxSchedule B)
    (h w : ℕ → BoundedLimitPoint n → ℝ) (ψ u : BoundedLimitPoint n → ℝ)
    (hzero : w 0 = ψ)
    (hψ : ContinuousOn ψ (closure (spaceTimeCylinder D b c)))
    (hw : ∀ j, ContinuousOn (w j) (closure (spaceTimeCylinder D b c)))
    (hs : KKSMaxSteps p A B h w)
    (M : ℝ) (hM : ∀ j z, z ∈ spaceTimeCylinder D b c → |w j z| ≤ M)
    (hlim : ∀ z ∈ spaceTimeCylinder D b c,
      Monotone (fun j => w j z) ∧ Tendsto (fun j => w j z) atTop (𝓝 (u z))) :
    PParabolic.Coefficient.IsWeakSolution p A (spaceTimeCylinder D b c ∩ {z | ψ z < u z}) u := by
  let U := spaceTimeCylinder D b c
  let S := U ∩ {z | ψ z < u z}
  let V (j : ℕ) := U ∩ {z | ψ z < w j z}
  have hU : IsOpen U := hD.prod isOpen_Ioo
  have hV (j : ℕ) : IsOpen (V j) :=
    ((hψ.mono subset_closure).prodMk ((hw j).mono subset_closure)).isOpen_inter_preimage
      hU (isOpen_lt continuous_fst continuous_snd)
  have hVS (j : ℕ) : V j ⊆ S := fun z hz => ⟨hz.1,
    hz.2.trans_le ((hlim z hz.1).1.ge_of_tendsto (hlim z hz.1).2 j)⟩
  have hVcover (z : BoundedLimitPoint n) (hz : z ∈ S) : ∃ j, z ∈ V j := by
    obtain ⟨j, hj⟩ := ((hlim z hz.1).2.eventually (eventually_gt_nhds hz.2)).exists
    exact ⟨j, hz.1, hj⟩
  have hS : IsOpen S := by
    have heq : S = ⋃ j, V j :=
      Subset.antisymm (fun z hz => mem_iUnion.mpr (hVcover z hz)) (iUnion_subset hVS)
    rw [heq]
    exact isOpen_iUnion hV
  have hlocal (z : S) : ∃ Q : Set (BoundedLimitPoint n), IsOpen Q ∧ (z : BoundedLimitPoint n) ∈ Q ∧
      Q ⊆ S ∧ PParabolic.Coefficient.IsWeakSolution p A Q u := by
    obtain ⟨N, hzV⟩ := hVcover z z.property
    have hweak := kks_finite_subsolution hn p ν Λ A hD hbc B h w ψ hzero hψ hw hs M hM
    have hsub (j : ℕ) (hj : N ≤ j) : PParabolic.Coefficient.IsWeakSubsolution p A (V N) (w j) := by
      obtain ⟨G, hG⟩ := hweak j
      exact ⟨G, hG.restrict (hV N) (fun y hy => ⟨hy.1, hy.2.trans_le ((hlim y hy.1).1 hj)⟩)⟩
    obtain ⟨Q, hQ, hzQ, hQV, _, hsol⟩ :=
      kks_limit_homogeneous_near hn p ν Λ A hmod B hB h w u hw hs M hM
        (fun y hy => (hlim y hy).2) (hV N) inter_subset_left N hsub z hzV
    exact ⟨Q, hQ, hzQ, hQV.trans (hVS N), hsol⟩
  choose Q hQ hzQ hQS hsol using hlocal
  exact weak_solution_of_bounded_open_cover p ν Λ A hS u
    ⟨M, fun z hz => le_of_tendsto (hlim z hz.1).2.abs (Eventually.of_forall fun j => hM j z hz.1)⟩
    Q hQ hQS (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hzQ ⟨z, hz⟩⟩) hsol

/-- On an open region where the seed is constant, every max iterate has
the weak subsolution sign, even when it meets the obstacle. -/
private theorem kks_iterates_subsolution_of_constant_seed {n : ℕ} (hn : 1 ≤ n)
    (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    {D : Set (Space n)} {b c : ℝ} (hbc : b < c)
    (B : ℕ → CommonTopBox D b c) (h w : ℕ → BoundedLimitPoint n → ℝ)
    (hw : ∀ j, ContinuousOn (w j) (closure (spaceTimeCylinder D b c)))
    (hs : KKSMaxSteps p A B h w)
    (M : ℝ) (hM : ∀ j z, z ∈ spaceTimeCylinder D b c → |w j z| ≤ M)
    {V : Set (BoundedLimitPoint n)} (hV : IsOpen V) (hVU : V ⊆ spaceTimeCylinder D b c)
    (m : ℝ) (hzero : EqOn (fun _ => m) (w 0) V) :
    ∀ j, PParabolic.Coefficient.IsWeakSubsolution p A V (w j) := by
  intro j
  induction j with
  | zero =>
    exact weak_subsolution_eqOn (ν := ν) (Λ := Λ) hV
      (kks_weak_subsolution_const (p := p) (ν := ν) (Λ := Λ) (A := A) hV m) hzero
  | succ j ih =>
    rw [(hs j).2.2.2]
    exact common_top_max_subsolution hn p ν Λ A hV (B j).lo (B j).hi (B j).bottom c
      (B j).bottom_mem.2 (fun z hz => (hVU hz).2.2) (w j) (h j)
      ((hw j).mono (kks_step_closure_subset (B j) hbc)) ih (hs j).1
      (PParabolic.Coefficient.isWeakSolution_iff_super_and_sub.mp (hs j).2.1).2
      (hs j).2.2.1 ⟨M, fun z hz => hM j z (hVU hz)⟩

/-- Uniform stability transfers continuity from the locally constant
perturbations, including at the contact points of the original orbit. -/
private theorem kks_limit_continuous {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A] (hmod : HomogeneousInteriorModulus p A)
    (F : FittedBoxes n) {b c : ℝ} (hbc : b < c)
    (B : ℕ → CommonTopBox F.base b c) (hB : RecurrentBoxSchedule B)
    (h w : ℕ → BoundedLimitPoint n → ℝ) (ψ u : BoundedLimitPoint n → ℝ)
    (hzero : w 0 = ψ) (hψ : ContinuousOn ψ (closure (spaceTimeCylinder F.base b c)))
    (hs : KKSMaxSteps p A B h w)
    (hlim : ∀ z ∈ spaceTimeCylinder F.base b c, Tendsto (fun j => w j z) atTop (𝓝 (u z)))
    (hsolve : ∀ (Q : CommonTopBox F.base b c) (g : BoundedLimitPoint n → ℝ),
      ContinuousOn g (closure (spaceTimeCylinder F.base b c)) →
      ∃ s : BoundedLimitPoint n → ℝ,
        ContinuousOn s (closure (comparisonBox Q.lo Q.hi Q.bottom c)) ∧
        PParabolic.Coefficient.IsWeakSolution p A (comparisonBox Q.lo Q.hi Q.bottom c) s ∧
        EqOn s g (comparisonBoundary Q.lo Q.hi Q.bottom c)) :
    ContinuousOn u (spaceTimeCylinder F.base b c) := by
  let U := spaceTimeCylinder F.base b c
  have hU : IsOpen U := (isOpen_iUnion fun i =>
    Equation.Internal.Comparison.spatialBox_isOpen (F.lo i) (F.hi i)).prod isOpen_Ioo
  intro z hz
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let e := ε / 4
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨q, hq, hqψ, hqconst⟩ :=
    kks_exists_locally_constant_perturbation hψ (subset_closure hz) he
  rw [nhdsWithin_eq_nhds.mpr (mem_of_superset (hU.mem_nhds hz) subset_closure)] at hqconst
  have hVmem : U ∩ {y | q y = ψ z} ∈ 𝓝 z := inter_mem (hU.mem_nhds hz) hqconst
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hVmem
  let V := Metric.ball z r
  have hV : IsOpen V := Metric.isOpen_ball
  have hzV : z ∈ V := Metric.mem_ball_self hr
  have hVU : V ⊆ U := hball.trans inter_subset_left
  obtain ⟨v, ⟨g, w', h0, hw', hs', ⟨M, hM⟩, hl⟩, _, _⟩ :=
    kks_orbit_with_fixed_schedule p ν Λ A F b c hbc B q hq hsolve
  have hsub := kks_iterates_subsolution_of_constant_seed hn p ν Λ A hbc B g w' hw' hs' M hM
    hV hVU (ψ z) (fun y hy => by rw [h0]; exact (hball hy).2.symm)
  obtain ⟨Q, hQ, hzQ, _, hvc, _⟩ :=
    kks_limit_homogeneous_near hn p ν Λ A hmod B hB g w' v hw' hs' M hM
      (fun y hy => (hl y hy).2) hV hVU 0 (fun j _ => hsub j) z hzV
  have huv : ∀ y ∈ U, u y ≤ v y + e :=
    kks_synchronized_limit_le_add
      (kks_synchronized_le_add p ν Λ A F.base b c hbc B e w w' h g
        (fun j => ⟨(hs j).1, (hs j).2.1, (hs j).2.2.1⟩)
        (fun j => ⟨(hs' j).1, (hs' j).2.1, (hs' j).2.2.1⟩)
        (fun j => (hs j).2.2.2) (fun j => (hs' j).2.2.2)
        (fun y _ => by
          rw [hzero, h0]
          have hy := (abs_le.mp (hqψ y)).1
          linarith only [hy]))
      hlim (fun y hy => (hl y hy).2)
  have hvu : ∀ y ∈ U, v y ≤ u y + e :=
    kks_synchronized_limit_le_add
      (kks_synchronized_le_add p ν Λ A F.base b c hbc B e w' w g h
        (fun j => ⟨(hs' j).1, (hs' j).2.1, (hs' j).2.2.1⟩)
        (fun j => ⟨(hs j).1, (hs j).2.1, (hs j).2.2.1⟩)
        (fun j => (hs' j).2.2.2) (fun j => (hs j).2.2.2)
        (fun y _ => by
          rw [hzero, h0]
          have hy := (abs_le.mp (hqψ y)).2
          linarith only [hy]))
      (fun y hy => (hl y hy).2) hlim
  have hdist (y : BoundedLimitPoint n) (hy : y ∈ U) : dist (u y) (v y) ≤ e := by
    rw [Real.dist_eq]
    exact abs_le.mpr ⟨by linarith only [hvu y hy], by linarith only [huv y hy]⟩
  have hc := (hvc z hzQ).continuousAt (hQ.mem_nhds hzQ)
  obtain ⟨s, hspos, hsmall⟩ := (Metric.continuousAt_iff.mp hc) e he
  refine ⟨s, hspos, fun y hy hys => ?_⟩
  have hs₀ := hsmall hys
  have htri := dist_triangle (u y) (v y) (u z)
  have htri' := dist_triangle (v y) (v z) (u z)
  have hdz : dist (v z) (u z) ≤ e := dist_comm (u z) (v z) ▸ hdist z hz
  dsimp only [e] at hs₀ hdz ⊢
  have hdy := hdist y hy
  dsimp only [e] at hdy
  linarith only [htri,htri',hdy,hdz,hs₀,hε]

/-- A homogeneous strip removes an internal seam. On the old weak region
the reflected common-top maximum lemma supplies the inequality at the new
parabolic interface. The strip equation supplies it on the seam itself. -/
private theorem kks_thin_strip_paste {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    {U C : Set (BoundedLimitPoint n)} (hU : IsOpen U) (hC : IsClosed C)
    (lo hi : Space n) (a d : ℝ) (had : a < d)
    (htop : ∀ z ∈ U, z.2 < d)
    (hCQ : U ∩ C ⊆ comparisonBox lo hi a d)
    (u h : BoundedLimitPoint n → ℝ)
    (huc : ContinuousOn u (closure (comparisonBox lo hi a d)))
    (hu : PParabolic.Coefficient.IsWeakSupersolution p A (U \ C) u)
    (hhc : ContinuousOn h (closure (comparisonBox lo hi a d)))
    (hh : PParabolic.Coefficient.IsWeakSupersolution p A (comparisonBox lo hi a d) h)
    (hb : EqOn h u (comparisonBoundary lo hi a d))
    (hle : ∀ z ∈ comparisonBox lo hi a d, h z ≤ u z)
    (M : ℝ) (huM : ∀ z ∈ U, |u z| ≤ M)
    (hhM : ∀ z ∈ U ∩ comparisonBox lo hi a d, |h z| ≤ M) :
    PParabolic.Coefficient.IsWeakSupersolution p A U
      (parabolicModification (spatialBox lo hi ×ˢ Ioc a d) u h) := by
  let Q := comparisonBox lo hi a d
  let P := spatialBox lo hi ×ˢ Ioc a d
  let f := parabolicModification P u h
  let V := U \ C
  have hV : IsOpen V := hU.sdiff hC
  have hQ : IsOpen Q := (Equation.Internal.Comparison.spatialBox_isOpen lo hi).prod isOpen_Ioo
  have hmask (z : BoundedLimitPoint n) (hz : z ∈ U) : z ∈ P ↔ z ∈ Q :=
    ⟨fun hp => ⟨hp.1, hp.2.1, htop z hz⟩, fun hq => ⟨hq.1, hq.2.1, hq.2.2.le⟩⟩
  have hm : ∀ z ∈ U, |(-f) z| ≤ M := by
    intro z hz
    rw [Pi.neg_apply, abs_neg]
    by_cases hzQ : z ∈ Q
    · simpa only [f, parabolicModification, Set.piecewise, if_pos ((hmask z hz).2 hzQ)]
        using hhM z ⟨hz, hzQ⟩
    · simpa only [f, parabolicModification, Set.piecewise, if_neg (mt (hmask z hz).1 hzQ)]
        using huM z hz
  have hweakV : PParabolic.Coefficient.IsWeakSubsolution p A V (-f) := by
    have hu' : PParabolic.Coefficient.IsWeakSubsolution p A V (-u) := by
      simpa only [neg_zero] using hu.neg (ν := ν) (Λ := Λ)
    have hh' : PParabolic.Coefficient.IsWeakSubsolution p A Q (-h) := by
      simpa only [neg_zero] using hh.neg (ν := ν) (Λ := Λ)
    have hr := common_top_max_subsolution hn p ν Λ A hV lo hi a d had
      (fun z hz => htop z hz.1) (-u) (-h) huc.neg hu' hhc.neg hh'
      (fun z hz => congrArg Neg.neg (hb hz))
      ⟨M, fun z (hz : z ∈ V) => by simpa only [Pi.neg_apply, abs_neg] using huM z hz.1⟩
    refine weak_subsolution_eqOn (ν := ν) (Λ := Λ) hV hr ?_
    intro z hz
    by_cases hzQ : z ∈ Q
    · have hp := (hmask z hz.1).2 hzQ
      have hh' : -u z ≤ -h z := neg_le_neg (hle z hzQ)
      simp only [f, P, Pi.neg_apply, parabolicModification, Set.piecewise, if_pos hp,
        max_eq_right hh']
    · have hp := mt (hmask z hz.1).1 hzQ
      simp only [f, P, Pi.neg_apply, parabolicModification, Set.piecewise, if_neg hp]
  have hweakQ : PParabolic.Coefficient.IsWeakSubsolution p A (U ∩ Q) (-f) := by
    have hh' : PParabolic.Coefficient.IsWeakSubsolution p A Q (-h) := by
      simpa only [neg_zero] using hh.neg (ν := ν) (Λ := Λ)
    refine weak_subsolution_eqOn (ν := ν) (Λ := Λ) (hU.inter hQ)
      (hh'.restrict (hU.inter hQ) inter_subset_right) ?_
    intro z hz
    have hp := (hmask z hz.1).2 hz.2
    simp only [f, P, Pi.neg_apply, parabolicModification, Set.piecewise, if_pos hp]
  let W : Bool → Set (BoundedLimitPoint n) := fun i => if i then U ∩ Q else V
  have hW (i : Bool) : IsOpen (W i) := by cases i; exacts [hV, hU.inter hQ]
  have hWU (i : Bool) : W i ⊆ U := by cases i; exacts [sdiff_subset, inter_subset_left]
  have hcover : U ⊆ ⋃ i, W i := by
    intro z hz
    by_cases hzc : z ∈ C
    · exact mem_iUnion.mpr ⟨true, hz, hCQ ⟨hz,hzc⟩⟩
    · exact mem_iUnion.mpr ⟨false, hz, hzc⟩
  have hweak := weak_subsolution_of_bounded_open_cover p ν Λ A hU (-f) ⟨M, hm⟩
    W hW hWU hcover (fun i => by cases i; exacts [hweakV,hweakQ])
  simpa only [neg_neg, neg_zero] using hweak.neg (ν := ν) (Λ := Λ)

/-- Shrinking strips across a volume-null seam recover the original weak
supersolution. The limit is eventually exact at every off-seam point. -/
private theorem kks_weak_of_shrinking_strips {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    {U C : Set (BoundedLimitPoint n)} (hU : IsOpen U) (hC : IsClosed C) (hnull : volume C = 0)
    (u : BoundedLimitPoint n → ℝ) (hu : PParabolic.Coefficient.IsWeakSupersolution p A (U \ C) u)
    (lo hi : ℕ → Space n) (a d : ℕ → ℝ) (had : ∀ j, a j < d j)
    (htop : ∀ j z, z ∈ U → z.2 < d j)
    (hCQ : ∀ j, U ∩ C ⊆ comparisonBox (lo j) (hi j) (a j) (d j))
    (hoff : ∀ z ∈ U \ C, ∀ᶠ j in atTop, z ∉ comparisonBox (lo j) (hi j) (a j) (d j))
    (h : ℕ → BoundedLimitPoint n → ℝ)
    (huc : ∀ j, ContinuousOn u (closure (comparisonBox (lo j) (hi j) (a j) (d j))))
    (hhc : ∀ j, ContinuousOn (h j) (closure (comparisonBox (lo j) (hi j) (a j) (d j))))
    (hh : ∀ j, PParabolic.Coefficient.IsWeakSupersolution p A
      (comparisonBox (lo j) (hi j) (a j) (d j)) (h j))
    (hb : ∀ j, EqOn (h j) u (comparisonBoundary (lo j) (hi j) (a j) (d j)))
    (hle : ∀ j z, z ∈ comparisonBox (lo j) (hi j) (a j) (d j) → h j z ≤ u z)
    (M : ℝ) (huM : ∀ z ∈ U, |u z| ≤ M)
    (hhM : ∀ j z, z ∈ U ∩ comparisonBox (lo j) (hi j) (a j) (d j) → |h j z| ≤ M) :
    PParabolic.Coefficient.IsWeakSupersolution p A U u := by
  let Q (j : ℕ) := comparisonBox (lo j) (hi j) (a j) (d j)
  let P (j : ℕ) := spatialBox (lo j) (hi j) ×ˢ Ioc (a j) (d j)
  let f (j : ℕ) := parabolicModification (P j) u (h j)
  have hmask (j : ℕ) (z : BoundedLimitPoint n) (hz : z ∈ U) : z ∈ P j ↔ z ∈ Q j :=
    ⟨fun hp => ⟨hp.1,hp.2.1,htop j z hz⟩, fun hq => ⟨hq.1,hq.2.1,hq.2.2.le⟩⟩
  refine bounded_weak_supersolution_limit hn p ν Λ A U hU f u (fun j => ?_) ?_ ?_
  · exact kks_thin_strip_paste hn p ν Λ A hU hC (lo j) (hi j) (a j) (d j)
      (had j) (htop j) (hCQ j) u (h j) (huc j) hu (hhc j) (hh j) (hb j) (hle j) M huM (hhM j)
  · intro K hKU hK
    refine ⟨M, fun j => (ae_restrict_mem hK.measurableSet).mono fun z hz => ?_⟩
    have hzU := hKU hz
    by_cases hzQ : z ∈ Q j
    · simpa only [f, parabolicModification, Set.piecewise, if_pos ((hmask j z hzU).2 hzQ)]
        using hhM j z ⟨hzU,hzQ⟩
    · simpa only [f, parabolicModification, Set.piecewise, if_neg (mt (hmask j z hzU).1 hzQ)]
        using huM z hzU
  · have hnot : ∀ᵐ z ∂(volume : Measure (BoundedLimitPoint n)), z ∉ C := by
      rw [ae_iff]
      simp only [not_not]
      exact hnull
    filter_upwards [ae_restrict_mem hU.measurableSet, ae_mono Measure.restrict_le_self hnot] with z hz hzc
    apply tendsto_const_nhds.congr'
    filter_upwards [hoff z ⟨hz,hzc⟩] with j hj
    simp only [f, parabolicModification, Set.piecewise, if_neg (mt (hmask j z hz).1 hj)]

private abbrev KKSBoxSolvesOn {n : ℕ} (p : Exponent) (A : StructureOperator n)
    (U : Set (BoundedLimitPoint n)) (u : BoundedLimitPoint n → ℝ) : Prop :=
  ∀ (lo hi : Space n) (a d : ℝ), (∀ i, lo i < hi i) → a < d →
    closure (comparisonBox lo hi a d) ⊆ U →
    ∃ h : BoundedLimitPoint n → ℝ, ContinuousOn h (closure (comparisonBox lo hi a d)) ∧
      PParabolic.Coefficient.IsWeakSolution p A (comparisonBox lo hi a d) h ∧
      EqOn h u (comparisonBoundary lo hi a d)

private theorem kks_weak_supersolution_of_local_cover {n : ℕ} (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    {U : Set (BoundedLimitPoint n)} (hU : IsOpen U) (u : BoundedLimitPoint n → ℝ)
    (M : ℝ) (hM : ∀ z ∈ U, |u z| ≤ M)
    (hlocal : ∀ z ∈ U, ∃ V : Set (BoundedLimitPoint n), IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧
      PParabolic.Coefficient.IsWeakSupersolution p A V u) :
    PParabolic.Coefficient.IsWeakSupersolution p A U u := by
  choose V hV hzV hVU hsol using fun z : U => hlocal z z.property
  have h := weak_subsolution_of_bounded_open_cover p ν Λ A hU (-u)
    ⟨M, fun z hz => by simpa only [Pi.neg_apply, abs_neg] using hM z hz⟩
    V hV hVU (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩, hzV ⟨z,hz⟩⟩)
    (fun z => by simpa only [neg_zero] using (hsol z).neg (ν := ν) (Λ := Λ))
  simpa only [neg_neg, neg_zero] using h.neg (ν := ν) (Λ := Λ)

/-- A bounded continuous comparison supersolution that is weak off a
single coordinate plane is weak across that plane. -/
private theorem kks_remove_coordinate_seam {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    {U : Set (BoundedLimitPoint n)} (hU : IsOpen U) (u : BoundedLimitPoint n → ℝ)
    (huc : ContinuousOn u U) (M : ℝ) (hM : ∀ z ∈ U, |u z| ≤ M)
    (hcomp : PParabolic.Coefficient.IsSuperparabolic p A U (fun z => (u z : EReal)))
    (hdir : KKSBoxSolvesOn p A U u)
    (i : Fin n) (s : ℝ)
    (hu : PParabolic.Coefficient.IsWeakSupersolution p A (U \ {z | z.1 i = s}) u) :
    PParabolic.Coefficient.IsWeakSupersolution p A U u := by
  classical
  let C : Set (BoundedLimitPoint n) := {z | z.1 i = s}
  have hC : IsClosed C := isClosed_eq ((continuous_apply i).comp continuous_fst) continuous_const
  have hnull : volume C = 0 := by
    exact PParabolic.Analysis.volume_spacetime_coordinate_hyperplane i s
  apply kks_weak_supersolution_of_local_cover p ν Λ A hU u M hM
  intro z hz
  by_cases hzC : z ∈ C
  · obtain ⟨l, r, a, d, hlr, had, hzW, hWU, _⟩ :=
      Analysis.Internal.Comparison.exists_comparisonBox_cover U hU z hz
    let W := comparisonBox l r a d
    have hW : IsOpen W := (Equation.Internal.Comparison.spatialBox_isOpen l r).prod isOpen_Ioo
    have hl : l i < s := hzC ▸ (hzW.1 i).1
    have hr : s < r i := hzC ▸ (hzW.1 i).2
    let δ := min (s - l i) (r i - s)
    have hδ : 0 < δ := lt_min (sub_pos.mpr hl) (sub_pos.mpr hr)
    let e (j : ℕ) := δ / ((j : ℝ) + 1)
    have he (j : ℕ) : 0 < e j := div_pos hδ (by positivity)
    have heδ (j : ℕ) : e j ≤ δ := by
      exact div_le_self hδ.le (le_add_of_nonneg_left (Nat.cast_nonneg j))
    have helim : Tendsto e atTop (𝓝 0) := by
      have ht : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
        tendsto_atTop_mono (fun j => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
      simpa only [e, div_eq_mul_inv, mul_zero, Function.comp_apply] using
        (tendsto_inv_atTop_zero.comp ht).const_mul δ
    let lo (j : ℕ) : Space n := Function.update l i (s - e j)
    let hi (j : ℕ) : Space n := Function.update r i (s + e j)
    have hends (j : ℕ) : l i ≤ s - e j ∧ s + e j ≤ r i := by
      have hh := heδ j
      constructor
      · have ht := min_le_left (s - l i) (r i - s)
        dsimp only [δ] at hh
        linarith only [hh,ht]
      · have ht := min_le_right (s - l i) (r i - s)
        dsimp only [δ] at hh
        linarith only [hh,ht]
    have hstrict (j : ℕ) (k : Fin n) : lo j k < hi j k := by
      by_cases hk : k = i
      · subst k
        simpa only [lo, hi, Function.update_self] using (show s - e j < s + e j by linarith only [he j])
      · simpa only [lo, hi, Function.update_of_ne hk] using hlr k
    let Q (j : ℕ) := comparisonBox (lo j) (hi j) a d
    have hQW (j : ℕ) : Q j ⊆ W := by
      intro y hy
      refine ⟨fun k => ?_, hy.2⟩
      by_cases hk : k = i
      · subst k
        have hval := hy.1 i
        simp only [lo, hi, Function.update_self] at hval
        exact ⟨(hends j).1.trans_lt hval.1, hval.2.trans_le (hends j).2⟩
      · simpa only [lo, hi, Function.update_of_ne hk] using hy.1 k
    have hcl (j : ℕ) : closure (Q j) ⊆ U := (closure_mono (hQW j)).trans hWU
    have hCW (j : ℕ) : W ∩ C ⊆ Q j := by
      intro y hy
      refine ⟨fun k => ?_, hy.1.2⟩
      by_cases hk : k = i
      · subst k
        have hyC : y.1 i = s := hy.2
        simp only [lo, hi, Function.update_self, hyC]
        constructor <;> linarith only [he j]
      · simpa only [lo, hi, Function.update_of_ne hk] using hy.1.1 k
    have hoff (y : BoundedLimitPoint n) (hy : y ∈ W \ C) : ∀ᶠ j in atTop, y ∉ Q j := by
      have hyC : y.1 i ≠ s := hy.2
      have hgap : 0 < |y.1 i - s| := abs_pos.mpr (sub_ne_zero.mpr hyC)
      filter_upwards [helim.eventually (gt_mem_nhds hgap)] with j hj
      intro hyQ
      have hyi := hyQ.1 i
      simp only [lo, hi, Function.update_self] at hyi
      exact (not_lt_of_ge hj.le) (abs_lt.mpr ⟨by linarith only [hyi.1], by linarith only [hyi.2]⟩)
    choose h hhc hhs hbd using fun j => hdir (lo j) (hi j) a d (hstrict j) had (hcl j)
    have hle (j : ℕ) (y : BoundedLimitPoint n) (hy : y ∈ Q j) : h j y ≤ u y := by
      apply EReal.coe_le_coe_iff.mp
      exact hcomp.2.2.2.2 (lo j) (hi j) a d (hstrict j) had (hcl j) (h j) (hhc j)
        ⟨(hhc j).mono subset_closure, hhs j⟩ (fun w hw => (hbd j hw).symm ▸ le_rfl) y hy
    have hQl (j : ℕ) : IsOpen (Q j) :=
      (Equation.Internal.Comparison.spatialBox_isOpen (lo j) (hi j)).prod isOpen_Ioo
    have hhm (j : ℕ) (y : BoundedLimitPoint n) (hy : y ∈ W ∩ Q j) : |h j y| ≤ M := by
      obtain ⟨G, hG⟩ := hhs j
      obtain ⟨H, hH⟩ := kks_weak_subsolution_const (p := p) (ν := ν) (Λ := Λ)
        (A := A) (hQl j) (-M)
      have hqcl : closure (Q j) = closure (spatialBox (lo j) (hi j)) ×ˢ Icc a d :=
        Equation.Internal.Comparison.comparisonBox_closure _ _ had
      have hlow := continuous_local_order (ν := ν) (Λ := Λ)
        (Equation.Internal.Comparison.spatialBox_isOpen (lo j) (hi j))
        ((Equation.Internal.Comparison.spatialBox_closure_isCompact (lo j) (hi j)).isBounded.subset
          subset_closure) had (hqcl ▸ hhc j) continuousOn_const hG.to_super_and_sub.1 hH
        (fun w hw => by
          have hw' : w ∈ comparisonBoundary (lo j) (hi j) a d := by
            rwa [comparisonBoundary_eq_parabolicBoundary]
          rw [hbd j hw']
          have hwcl : w ∈ closure (Q j) := by
            rw [hqcl]
            rcases hw with ⟨hx,ht⟩ | ⟨hx,ht⟩
            · exact ⟨hx, (show w.2 = a from ht).symm ▸ left_mem_Icc.mpr had.le⟩
            · exact ⟨frontier_subset_closure hx,ht⟩
          exact (abs_le.mp (hM w (hcl j hwcl))).1)
      exact abs_le.mpr ⟨hlow y hy.2, (hle j y hy.2).trans
        (le_abs_self _ |>.trans (hM y (hWU (subset_closure hy.1))))⟩
    refine ⟨W, hW, hzW, subset_closure.trans hWU, ?_⟩
    exact kks_weak_of_shrinking_strips hn p ν Λ A hW hC hnull u
      (hu.restrict (hW.sdiff hC) (fun _ hy => ⟨hWU (subset_closure hy.1), hy.2⟩))
      lo hi (fun _ => a) (fun _ => d) (fun _ => had) (fun _ _ hy => hy.2.2)
      hCW hoff h (fun j => huc.mono (hcl j)) hhc
      (fun j => (PParabolic.Coefficient.isWeakSolution_iff_super_and_sub.mp (hhs j)).1)
      hbd hle M (fun y hy => hM y (hWU (subset_closure hy))) hhm
  · exact ⟨U \ C, hU.sdiff hC, ⟨hz,hzC⟩, sdiff_subset, hu⟩

/-- Remove a finite coordinate grid of seams one plane at a time. At each
step the remaining planes are kept outside the weak comparison domain. -/
private theorem kks_remove_coordinate_grid {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    {U : Set (BoundedLimitPoint n)} (hU : IsOpen U) (u : BoundedLimitPoint n → ℝ)
    (huc : ContinuousOn u U) (M : ℝ) (hM : ∀ z ∈ U, |u z| ≤ M)
    (hcomp : PParabolic.Coefficient.IsSuperparabolic p A U (fun z => (u z : EReal)))
    (hdir : KKSBoxSolvesOn p A U u) (S : Finset (Fin n × ℝ))
    (hu : PParabolic.Coefficient.IsWeakSupersolution p A
      (U \ ⋃ j ∈ S, {z | z.1 j.1 = j.2}) u) :
    PParabolic.Coefficient.IsWeakSupersolution p A U u := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hu
  | insert j S hj ih =>
    let C : Set (BoundedLimitPoint n) := ⋃ k ∈ S, {z | z.1 k.1 = k.2}
    let V := U \ C
    have hC : IsClosed C := by
      exact S.finite_toSet.isClosed_biUnion (fun k _ =>
        isClosed_eq ((continuous_apply k.1).comp continuous_fst) continuous_const)
    have hV : IsOpen V := hU.sdiff hC
    have hVU : V ⊆ U := sdiff_subset
    have heq : U \ ⋃ k ∈ insert j S, {z : BoundedLimitPoint n | z.1 k.1 = k.2} =
        V \ {z | z.1 j.1 = j.2} := by
      ext z
      simp only [Finset.set_biUnion_insert, Set.mem_sdiff, Set.mem_union, not_or, V, C]
      tauto
    apply ih
    exact kks_remove_coordinate_seam hn p ν Λ A hV u (huc.mono hVU)
      M (fun z hz => hM z (hVU hz)) (hcomp.restrict hV hVU)
      (fun lo hi a d hlr had hsub => hdir lo hi a d hlr had (hsub.trans hVU))
      j.1 j.2 (heq ▸ hu)

/-- Comparison passes to a spatial cell replacement. A test first stays
below the original function, then stays below the solve on its intersection
with the replaced cell. -/
private theorem kks_comparison_after_cell_paste {n : ℕ} (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    {U : Set (BoundedLimitPoint n)} (lo hi : Space n) (a d : ℝ) (had : a < d)
    (htime : ∀ z ∈ U, z.2 ∈ Ioo a d) (u h : BoundedLimitPoint n → ℝ)
    (huc : ContinuousOn u U)
    (hu : PParabolic.Coefficient.IsSuperparabolic p A U (fun z => (u z : EReal)))
    (hhc : ContinuousOn h (closure (comparisonBox lo hi a d)))
    (hh : PParabolic.Coefficient.IsWeakSolution p A (comparisonBox lo hi a d) h)
    (hb : EqOn h u (comparisonBoundary lo hi a d))
    (hle : ∀ z ∈ U ∩ comparisonBox lo hi a d, h z ≤ u z) :
    let f := parabolicModification (spatialBox lo hi ×ˢ (univ : Set ℝ)) u h
    ContinuousOn f U ∧ PParabolic.Coefficient.IsSuperparabolic p A U (fun z => (f z : EReal)) := by
  classical
  let E := spatialBox lo hi
  let Q := comparisonBox lo hi a d
  let T := E ×ˢ (univ : Set ℝ)
  let f := parabolicModification T u h
  have hE : IsOpen E := Equation.Internal.Comparison.spatialBox_isOpen _ _
  have hT : IsOpen T := hE.prod isOpen_univ
  have hTcl : closure T = closure E ×ˢ (univ : Set ℝ) := by
    change closure (E ×ˢ (univ : Set ℝ)) = _
    rw [closure_prod_eq, closure_univ]
  have hQcl : closure Q = closure E ×ˢ Icc a d :=
    Equation.Internal.Comparison.comparisonBox_closure _ _ had
  have hfc : ContinuousOn f U := by
    let dec : ∀ z : BoundedLimitPoint n, Decidable (z ∈ T) := fun z => Classical.propDecidable (z ∈ T)
    unfold f parabolicModification
    refine ContinuousOn.piecewise ?_ (hhc.mono ?_) (huc.mono inter_subset_left)
    · rintro y ⟨hyU, hy⟩
      have hyC := hTcl ▸ frontier_subset_closure hy
      have hyT : y ∉ T := ((hT.frontier_eq ▸ hy) : y ∈ closure T \ T).2
      have hyE : y.1 ∉ E := fun he => hyT ⟨he, mem_univ _⟩
      apply hb
      rw [comparisonBoundary_eq_parabolicBoundary]
      exact Or.inr ⟨hE.frontier_eq.symm ▸ ⟨hyC.1,hyE⟩, Ioo_subset_Icc_self (htime y hyU)⟩
    · rintro y ⟨hyU,hy⟩
      exact hQcl.symm ▸ ⟨(hTcl ▸ hy).1, Ioo_subset_Icc_self (htime y hyU)⟩
  have hfu (y : BoundedLimitPoint n) (hy : y ∈ U) : f y ≤ u y := by
    by_cases hyt : y ∈ T
    · simpa only [f, parabolicModification, Set.piecewise, if_pos hyt] using
        hle y ⟨hy,hyt.1,htime y hy⟩
    · simp only [f, parabolicModification, Set.piecewise, if_neg hyt, le_rfl]
  refine ⟨hfc, hu.1, ?_, fun _ _ => EReal.coe_ne_bot _, fun _ hy => subset_closure ⟨hy,EReal.coe_ne_top _⟩, ?_⟩
  · rw [lowerSemicontinuousOn_iff]
    intro y hy r hr
    cases r with
    | bot => exact Eventually.of_forall (fun _ => EReal.bot_lt_coe _)
    | coe r =>
      exact (hfc.lowerSemicontinuousOn y hy r (EReal.coe_lt_coe_iff.mp hr)).mono
        (fun _ ht => EReal.coe_lt_coe_iff.mpr ht)
    | top => simp at hr
  intro l r s t _ hst hRU g hgc hg hgb y hyR
  let S := spatialBox l r
  let R := comparisonBox l r s t
  have hS : IsOpen S := Equation.Internal.Comparison.spatialBox_isOpen _ _
  have hRcl : closure R = closure S ×ˢ Icc s t :=
    Equation.Internal.Comparison.comparisonBox_closure _ _ hst
  have hbR : comparisonBoundary l r s t ⊆ closure R := by
    rw [hRcl, comparisonBoundary_eq_parabolicBoundary]
    rintro z (⟨hx,ht⟩ | ⟨hx,ht⟩)
    · exact ⟨hx,(show z.2 = s from ht).symm ▸ left_mem_Icc.mpr hst.le⟩
    · exact ⟨frontier_subset_closure hx,ht⟩
  have hgule : ∀ z ∈ R, g z ≤ u z := fun z hz =>
    EReal.coe_le_coe_iff.mp (hu.2.2.2.2 l r s t (fun i => (hyR.1 i).1.trans (hyR.1 i).2)
      hst hRU g hgc hg (fun w hw => (hgb w hw).trans
        (EReal.coe_le_coe_iff.mpr (hfu w (hRU (hbR hw))))) z hz)
  have hguleC := le_on_closure hgule hgc (huc.mono hRU)
  by_cases hyT : y ∈ spatialBox lo hi ×ˢ (univ : Set ℝ)
  · let J := spatialBox (fun i => max (l i) (lo i)) (fun i => min (r i) (hi i))
    have hJ : IsOpen J := Equation.Internal.Comparison.spatialBox_isOpen _ _
    have hJS : J ⊆ S := fun x hx i =>
      ⟨(le_max_left _ _).trans_lt (hx i).1, (hx i).2.trans_le (min_le_left _ _)⟩
    have hJE : J ⊆ E := fun x hx i =>
      ⟨(le_max_right _ _).trans_lt (hx i).1, (hx i).2.trans_le (min_le_right _ _)⟩
    have hJin : S ∩ E ⊆ J := fun x hx i =>
      ⟨max_lt_iff.mpr ⟨(hx.1 i).1,(hx.2 i).1⟩, lt_min (hx.1 i).2 (hx.2 i).2⟩
    have hae : a < s ∧ t < d := by
      have hys : (y.1,s) ∈ closure R :=
        hRcl.symm ▸ ⟨subset_closure hyR.1, left_mem_Icc.mpr hst.le⟩
      have hyt : (y.1,t) ∈ closure R :=
        hRcl.symm ▸ ⟨subset_closure hyR.1, right_mem_Icc.mpr hst.le⟩
      exact ⟨(htime _ (hRU hys)).1, (htime _ (hRU hyt)).2⟩
    let V := spaceTimeCylinder J s t
    have hV : IsOpen V := hJ.prod isOpen_Ioo
    have hVR : V ⊆ R := fun x hx => ⟨hJS hx.1,hx.2⟩
    have hVQ : V ⊆ Q := fun x hx => ⟨hJE hx.1,hae.1.trans hx.2.1,hx.2.2.trans hae.2⟩
    have hVCr : closure J ×ˢ Icc s t ⊆ closure R :=
      hRcl.symm ▸ prod_mono (closure_mono hJS) subset_rfl
    have hVCq : closure J ×ˢ Icc s t ⊆ closure Q :=
      hQcl.symm ▸ prod_mono (closure_mono hJE) (Icc_subset_Icc hae.1.le hae.2.le)
    obtain ⟨G,hG⟩ := hg.2
    obtain ⟨H,hH⟩ := hh
    have hbV : ∀ z ∈ parabolicBoundary J s t, g z ≤ h z := by
      intro z hz
      have hzV : z ∈ closure J ×ˢ Icc s t := by
        rcases hz with ⟨hx,ht⟩ | ⟨hx,ht⟩
        · exact ⟨hx, (show z.2 = s from ht).symm ▸ left_mem_Icc.mpr hst.le⟩
        · exact ⟨frontier_subset_closure hx,ht⟩
      by_cases hzE : z.1 ∈ E
      · have hzT : z ∈ spatialBox lo hi ×ˢ (univ : Set ℝ) := ⟨hzE,mem_univ _⟩
        have hzB : z ∈ comparisonBoundary l r s t := by
          rw [comparisonBoundary_eq_parabolicBoundary]
          rcases hz with ⟨hx,ht⟩ | ⟨hx,ht⟩
          · exact Or.inl ⟨closure_mono hJS hx,ht⟩
          · have hnS : z.1 ∉ S := fun hmem =>
              ((hJ.frontier_eq ▸ hx) : z.1 ∈ closure J \ J).2 (hJin ⟨hmem,hzE⟩)
            exact Or.inr ⟨hS.frontier_eq.symm ▸ ⟨closure_mono hJS hzV.1,hnS⟩,ht⟩
        have htest := EReal.coe_le_coe_iff.mp (hgb z hzB)
        simpa only [f, parabolicModification, Set.piecewise, if_pos hzT]
          using htest
      · have hzB : z ∈ comparisonBoundary lo hi a d := by
          rw [comparisonBoundary_eq_parabolicBoundary]
          exact Or.inr ⟨hE.frontier_eq.symm ▸ ⟨closure_mono hJE hzV.1,hzE⟩,
            Icc_subset_Icc hae.1.le hae.2.le hzV.2⟩
        rw [hb hzB]
        exact hguleC (hVCr hzV)
    have hres := continuous_local_order (ν := ν) (Λ := Λ) hJ
      ((Equation.Internal.Comparison.spatialBox_closure_isCompact _ _).isBounded.subset
        subset_closure) hst (hhc.mono hVCq) (hgc.mono hVCr)
      (hH.to_super_and_sub.1.restrict hV hVQ) (hG.to_super_and_sub.2.restrict hV hVR)
      hbV y ⟨hJin ⟨hyR.1,hyT.1⟩,hyR.2⟩
    exact EReal.coe_le_coe_iff.mpr (by
      simpa only [f, parabolicModification, Set.piecewise, if_pos hyT] using hres)
  · exact EReal.coe_le_coe_iff.mpr (by
      simpa only [f, parabolicModification, Set.piecewise, if_neg hyT] using hgule y hyR)

/-- A finite family of disjoint spatial cells can be solved with the
original data. A later paste agrees with the previous function on every
previous open cell and with the original on the remaining cell faces. -/
private theorem kks_finite_cell_comparison {n : ℕ} (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    {U : Set (BoundedLimitPoint n)} (a d : ℝ) (had : a < d)
    (htime : ∀ z ∈ U, z.2 ∈ Ioo a d) (u : BoundedLimitPoint n → ℝ)
    (huc : ContinuousOn u U)
    (hu : PParabolic.Coefficient.IsSuperparabolic p A U (fun z => (u z : EReal)))
    {ι : Type*} (S : Finset ι) (lo hi : ι → Space n) (h : ι → BoundedLimitPoint n → ℝ)
    (hdisj : ∀ i j, i ≠ j → Disjoint (spatialBox (lo i) (hi i)) (spatialBox (lo j) (hi j)))
    (hhc : ∀ j, ContinuousOn (h j) (closure (comparisonBox (lo j) (hi j) a d)))
    (hh : ∀ j, PParabolic.Coefficient.IsWeakSolution p A (comparisonBox (lo j) (hi j) a d) (h j))
    (hb : ∀ j, EqOn (h j) u (comparisonBoundary (lo j) (hi j) a d))
    (hle : ∀ j z, z ∈ U ∩ comparisonBox (lo j) (hi j) a d → h j z ≤ u z) :
    ∃ f : BoundedLimitPoint n → ℝ, ContinuousOn f U ∧
      PParabolic.Coefficient.IsSuperparabolic p A U (fun z => (f z : EReal)) ∧
      (∀ j ∈ S, EqOn f (h j) (spatialBox (lo j) (hi j) ×ˢ (univ : Set ℝ))) ∧
      (∀ z, (∀ j ∈ S, z.1 ∉ spatialBox (lo j) (hi j)) → f z = u z) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨u,huc,hu,fun _ hj => (Finset.notMem_empty _ hj).elim,fun _ _ => rfl⟩
  | insert j S hj ih =>
    obtain ⟨v,hvc,hv,hvcell,hvoutside⟩ := ih
    let E (i : ι) := spatialBox (lo i) (hi i)
    let T := E j ×ˢ (univ : Set ℝ)
    let f := parabolicModification T v (h j)
    have hNo (z : BoundedLimitPoint n) (hz : z.1 ∈ closure (E j)) :
        ∀ i ∈ S, z.1 ∉ E i := by
      intro i hiS hzi
      have hij : i ≠ j := fun e => hj (e ▸ hiS)
      obtain ⟨x, hxi, hxj⟩ := mem_closure_iff_nhds.mp hz (E i)
        ((Equation.Internal.Comparison.spatialBox_isOpen (lo i) (hi i)).mem_nhds hzi)
      exact Set.disjoint_left.mp (hdisj i j hij) hxi hxj
    have hbt : EqOn (h j) v (comparisonBoundary (lo j) (hi j) a d) := by
      intro z hz
      have hzE : z.1 ∈ closure (E j) := by
        rw [comparisonBoundary_eq_parabolicBoundary] at hz
        exact hz.elim (fun h => h.1) (fun h => frontier_subset_closure h.1)
      exact (hb j hz).trans (hvoutside z (hNo z hzE)).symm
    have hlev : ∀ z ∈ U ∩ comparisonBox (lo j) (hi j) a d, h j z ≤ v z := by
      intro z hz
      rw [hvoutside z (hNo z (subset_closure hz.2.1))]
      exact hle j z hz
    obtain ⟨hfc,hf⟩ := kks_comparison_after_cell_paste p ν Λ A (lo j) (hi j) a d had htime
      v (h j) hvc hv (hhc j) (hh j) hbt hlev
    refine ⟨f,hfc,hf,?_,?_⟩
    · intro i hiS z hz
      rcases Finset.mem_insert.mp hiS with rfl | hiS
      · have hzT : z ∈ T := hz
        simp only [f, parabolicModification, Set.piecewise, if_pos hzT]
      · have hzT : z ∉ T := fun ht => Set.disjoint_left.mp
          (hdisj i j (fun e => hj (e ▸ hiS))) hz.1 ht.1
        simpa only [f, parabolicModification, Set.piecewise, if_neg hzT] using hvcell i hiS hz
    · intro z hz
      have hzT : z ∉ T := fun ht => hz j (Finset.mem_insert_self _ _) ht.1
      simpa only [f, parabolicModification, Set.piecewise, if_neg hzT] using
        hvoutside z (fun i hiS => hz i (Finset.mem_insert_of_mem hiS))

/-- The pasted dyadic functions have a genuine weak sign once the cells
cover the domain off the finite coordinate grid. -/
private theorem kks_finite_grid_approximation {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    {U : Set (BoundedLimitPoint n)} (a d : ℝ) (had : a < d)
    (htime : ∀ z ∈ U, z.2 ∈ Ioo a d) (u : BoundedLimitPoint n → ℝ)
    (huc : ContinuousOn u U)
    (hu : PParabolic.Coefficient.IsSuperparabolic p A U (fun z => (u z : EReal)))
    (hdir : ∀ v : BoundedLimitPoint n → ℝ, ContinuousOn v U → KKSBoxSolvesOn p A U v)
    {ι : Type*} (S : Finset ι) (lo hi : ι → Space n) (h : ι → BoundedLimitPoint n → ℝ)
    (hdisj : ∀ i j, i ≠ j → Disjoint (spatialBox (lo i) (hi i)) (spatialBox (lo j) (hi j)))
    (hhc : ∀ j, ContinuousOn (h j) (closure (comparisonBox (lo j) (hi j) a d)))
    (hh : ∀ j, PParabolic.Coefficient.IsWeakSolution p A (comparisonBox (lo j) (hi j) a d) (h j))
    (hb : ∀ j, EqOn (h j) u (comparisonBoundary (lo j) (hi j) a d))
    (hle : ∀ j z, z ∈ U ∩ comparisonBox (lo j) (hi j) a d → h j z ≤ u z)
    (M : ℝ) (huM : ∀ z ∈ U, |u z| ≤ M)
    (hhM : ∀ j z, z ∈ U ∩ comparisonBox (lo j) (hi j) a d → |h j z| ≤ M)
    (planes : Finset (Fin n × ℝ))
    (hcover : ∀ z ∈ U \ ⋃ j ∈ planes, {z | z.1 j.1 = j.2},
      ∃ j ∈ S, z.1 ∈ spatialBox (lo j) (hi j)) :
    ∃ f : BoundedLimitPoint n → ℝ, ContinuousOn f U ∧
      PParabolic.Coefficient.IsWeakSupersolution p A U f ∧
      (∀ z ∈ U, |f z| ≤ M) ∧
      (∀ j ∈ S, EqOn f (h j) (spatialBox (lo j) (hi j) ×ˢ (univ : Set ℝ))) ∧
      (∀ z, (∀ j ∈ S, z.1 ∉ spatialBox (lo j) (hi j)) → f z = u z) := by
  obtain ⟨f,hfc,hf,hcells,houtside⟩ :=
    kks_finite_cell_comparison p ν Λ A a d had htime u huc hu S lo hi h hdisj hhc hh hb hle
  have hfM (z : BoundedLimitPoint n) (hz : z ∈ U) : |f z| ≤ M := by
    by_cases hmem : ∃ j ∈ S, z.1 ∈ spatialBox (lo j) (hi j)
    · obtain ⟨j,hj,hzj⟩ := hmem
      rw [hcells j hj (show z ∈ spatialBox (lo j) (hi j) ×ˢ (univ : Set ℝ) from ⟨hzj,mem_univ _⟩)]
      exact hhM j z ⟨hz,hzj,htime z hz⟩
    · exact (houtside z (fun j hj hzj => hmem ⟨j,hj,hzj⟩)).symm ▸ huM z hz
  let C : Set (BoundedLimitPoint n) := ⋃ j ∈ planes, {z | z.1 j.1 = j.2}
  let W := U \ C
  have hC : IsClosed C :=
    planes.finite_toSet.isClosed_biUnion (fun j _ =>
      isClosed_eq ((continuous_apply j.1).comp continuous_fst) continuous_const)
  have hW : IsOpen W := hu.1.sdiff hC
  have hw : PParabolic.Coefficient.IsWeakSupersolution p A W f := by
    apply kks_weak_supersolution_of_local_cover p ν Λ A hW f M (fun z hz => hfM z hz.1)
    intro z hz
    obtain ⟨j,hj,hzj⟩ := hcover z hz
    let Q := comparisonBox (lo j) (hi j) a d
    let V := W ∩ Q
    have hQ : IsOpen Q := (Equation.Internal.Comparison.spatialBox_isOpen (lo j) (hi j)).prod isOpen_Ioo
    have hV : IsOpen V := hW.inter hQ
    have hweak : PParabolic.Coefficient.IsWeakSupersolution p A V (h j) :=
      (PParabolic.Coefficient.isWeakSolution_iff_super_and_sub.mp (hh j)).1.restrict hV inter_subset_right
    have hneg : PParabolic.Coefficient.IsWeakSubsolution p A V (-h j) := by
      simpa only [neg_zero] using hweak.neg (ν := ν) (Λ := Λ)
    have hnegf := weak_subsolution_eqOn (ν := ν) (Λ := Λ) hV hneg (v := -f)
      (fun y hy => congrArg Neg.neg ((hcells j hj ⟨hy.2.1,mem_univ _⟩).symm))
    exact ⟨V,hV,⟨hz,hzj,htime z hz.1⟩,inter_subset_left,by
      simpa only [neg_neg, neg_zero] using hnegf.neg (ν := ν) (Λ := Λ)⟩
  exact ⟨f,hfc,kks_remove_coordinate_grid hn p ν Λ A hu.1 f hfc M hfM hf (hdir f hfc) planes hw,
    hfM,hcells,houtside⟩

open PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded
open FunctionSpaces.Internal.Replacement.Order (positivePartW1p exists_w10p_of_local_compactSupport)

/- These cell geometry and mesh estimates come from the dyadic grid, energy,
   and limit proofs for the p-Laplacian. They apply to the coefficient fills
   through the common box frame, zero-trace witnesses, and gradient bounds. -/

private noncomputable def innerLowerEndpoint {n : ℕ}
    (lo hi : PParabolic.Space n) (i : Fin n) : PParabolic.Space n :=
  fun j => if j = i then lo i else (lo j + hi j) / 2

private noncomputable def innerUpperEndpoint {n : ℕ}
    (lo hi : PParabolic.Space n) (i : Fin n) : PParabolic.Space n :=
  fun j => if j = i then hi i else (lo j + hi j) / 2

private theorem inner_lower_endpoint_mem_closure {n : ℕ}
    (lo hi : PParabolic.Space n) (hwidth : ∀ j, lo j < hi j) (i : Fin n) :
    innerLowerEndpoint lo hi i ∈
      closure (PParabolic.Analysis.Comparison.spatialBox lo hi) := by
  have hbox : PParabolic.Analysis.Comparison.spatialBox lo hi =
      Set.pi Set.univ (fun j : Fin n => Set.Ioo (lo j) (hi j)) := by
    ext x
    simp [PParabolic.Analysis.Comparison.spatialBox, Set.mem_pi]
  rw [hbox, closure_pi_set]
  apply Set.mem_pi.mpr
  intro j hj
  by_cases hji : j = i
  · subst j
    rw [closure_Ioo (hwidth i).ne]
    simpa [innerLowerEndpoint] using
      (show lo i ∈ Set.Icc (lo i) (hi i) from ⟨le_rfl, (hwidth i).le⟩)
  · rw [closure_Ioo (hwidth j).ne]
    have hmid : lo j ≤ (lo j + hi j) / 2 ∧ (lo j + hi j) / 2 ≤ hi j := by
      constructor <;> linarith [hwidth j]
    simpa [innerLowerEndpoint, hji] using hmid

private theorem inner_upper_endpoint_mem_closure {n : ℕ}
    (lo hi : PParabolic.Space n) (hwidth : ∀ j, lo j < hi j) (i : Fin n) :
    innerUpperEndpoint lo hi i ∈
      closure (PParabolic.Analysis.Comparison.spatialBox lo hi) := by
  have hbox : PParabolic.Analysis.Comparison.spatialBox lo hi =
      Set.pi Set.univ (fun j : Fin n => Set.Ioo (lo j) (hi j)) := by
    ext x
    simp [PParabolic.Analysis.Comparison.spatialBox, Set.mem_pi]
  rw [hbox, closure_pi_set]
  apply Set.mem_pi.mpr
  intro j hj
  by_cases hji : j = i
  · subst j
    rw [closure_Ioo (hwidth i).ne]
    simpa [innerUpperEndpoint] using
      (show hi i ∈ Set.Icc (lo i) (hi i) from ⟨(hwidth i).le, le_rfl⟩)
  · rw [closure_Ioo (hwidth j).ne]
    have hmid : lo j ≤ (lo j + hi j) / 2 ∧ (lo j + hi j) / 2 ≤ hi j := by
      constructor <;> linarith [hwidth j]
    simpa [innerUpperEndpoint, hji] using hmid

private theorem w10p_replace_representatives {n : ℕ}
    {D : Set (PParabolic.Space n)} {q : ℝ≥0∞}
    (w : PParabolic.FunctionSpaces.W10pFunction D q)
    (f : PParabolic.Space n → ℝ) (g : PParabolic.Space n → PParabolic.Space n)
    (hf : w.toW1pFunction.toFun =ᵐ[volume.restrict D] f)
    (hg : ∀ i, (fun x => w.toW1pFunction.grad x i) =ᵐ[volume.restrict D]
      (fun x => g x i)) :
    ∃ w' : PParabolic.FunctionSpaces.W10pFunction D q,
      w'.toW1pFunction.toFun = f ∧ w'.toW1pFunction.grad = g := by
  have hvalueMemLp : MemLp f q (volume.restrict D) :=
    (memLp_congr_ae hf).mp w.toW1pFunction.memLp
  have hgradMemLp : ∀ i, MemLp (fun x => g x i) q (volume.restrict D) := by
    intro i
    exact (memLp_congr_ae (hg i)).mp (w.toW1pFunction.gradMemLp i)
  have hweak : PParabolic.FunctionSpaces.HasWeakGradientOn D f g :=
    PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae
      (hu := w.toW1pFunction.hasWeakGradient) hf hg
  have hvalueApprox (m : ℕ) :
      eLpNorm (fun x => w.approx m x - f x) q (volume.restrict D) =
        eLpNorm (fun x => w.approx m x - w.toW1pFunction.toFun x) q
          (volume.restrict D) := by
    apply eLpNorm_congr_ae
    filter_upwards [hf] with x hx
    simp [hx]
  have hgradApprox (i : Fin n) (m : ℕ) :
      eLpNorm (fun x => (fderiv ℝ (w.approx m) x)
        (PParabolic.FunctionSpaces.Internal.basisVec i) - g x i) q
        (volume.restrict D) =
      eLpNorm (fun x => (fderiv ℝ (w.approx m) x)
        (PParabolic.FunctionSpaces.Internal.basisVec i) -
          w.toW1pFunction.grad x i) q (volume.restrict D) := by
    apply eLpNorm_congr_ae
    filter_upwards [hg i] with x hx
    simp [hx]
  refine ⟨{
    toW1pFunction := {
      toFun := f
      grad := g
      memLp := hvalueMemLp
      gradMemLp := hgradMemLp
      hasWeakGradient := hweak }
    approx := w.approx
    approx_smooth := w.approx_smooth
    approx_hasCompactSupport := w.approx_hasCompactSupport
    approx_support_subset := w.approx_support_subset
    tendsto_approx := ?_
    tendsto_approx_grad := ?_ }, rfl, rfl⟩
  · have hfun :
        (fun m => eLpNorm (fun x => w.approx m x - f x) q
          (volume.restrict D)) =
        (fun m => eLpNorm (fun x => w.approx m x - w.toW1pFunction.toFun x) q
          (volume.restrict D)) := funext hvalueApprox
    rw [hfun]
    exact w.tendsto_approx
  · intro i
    have hfun :
        (fun m => eLpNorm (fun x => (fderiv ℝ (w.approx m) x)
          (PParabolic.FunctionSpaces.Internal.basisVec i) - g x i) q
          (volume.restrict D)) =
        (fun m => eLpNorm (fun x => (fderiv ℝ (w.approx m) x)
          (PParabolic.FunctionSpaces.Internal.basisVec i) -
            w.toW1pFunction.grad x i) q (volume.restrict D)) := funext (hgradApprox i)
    rw [hfun]
    exact w.tendsto_approx_grad i

private theorem dyadic_cell_eq_affine {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : LocalBoxFrame U v z)
    (k : ℕ) (i : PParabolic.Analysis.DyadicCellIndex n k)
    {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀)
    (hside : ∀ j, B.outerHi j - B.outerLo j = ℓ₀) :
    dyadicCellDomain B k i =
      PParabolic.FunctionSpaces.affineCell
        (dyadicCellLo B k i)
        (ℓ₀ / ((2 ^ k : ℕ) : ℝ)) := by
  let c := dyadicCellLo B k i
  let d := ℓ₀ / ((2 ^ k : ℕ) : ℝ)
  have hd : 0 < d := div_pos hℓ₀ (by positivity)
  have hwidth : ∀ j,
      dyadicCellHi B k i j - c j = d := by
    intro j
    rw [dyadic_cell_width, hside]
  have hupper : ∀ j, dyadicCellHi B k i j = c j + d := by
    intro j
    linarith [hwidth j]
  ext x
  rw [dyadicCellDomain,
    PParabolic.FunctionSpaces.affineCell]
  change (∀ j, c j < x j ∧ x j < dyadicCellHi B k i j) ↔
    x ∈ PParabolic.Equation.LocalEnergy.Scaling.affineSpace c d ''
      PParabolic.FunctionSpaces.unitCube
  constructor
  · intro hx
    let y : PParabolic.Space n := d⁻¹ • (x - c)
    have hy : y ∈ PParabolic.FunctionSpaces.unitCube := by
      simp only [PParabolic.FunctionSpaces.unitCube, Set.mem_pi, Set.mem_univ,
        y, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      intro j _
      have hxj := hx j
      rw [hupper j] at hxj
      constructor
      · exact mul_pos (inv_pos.mpr hd) (sub_pos.mpr hxj.1)
      · have hsub : x j - c j < d := by linarith [hxj.2]
        have hdiv : (x j - c j) / d < 1 := (div_lt_one hd).2 hsub
        simpa [div_eq_mul_inv, mul_comm] using hdiv
    refine ⟨y, hy, ?_⟩
    ext j
    simp [y, PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [ne_of_gt hd]
    ring
  · rintro ⟨y, hy, rfl⟩
    intro j
    have hyj : 0 < y j ∧ y j < 1 := by
      have := (Set.mem_pi.mp (by
        simpa only [PParabolic.FunctionSpaces.unitCube] using hy)) j (Set.mem_univ j)
      simpa using this
    simp only [PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hupper j]
    constructor
    · nlinarith [mul_pos hd hyj.1]
    · have hmul := mul_lt_mul_of_pos_left hyj.2 hd
      nlinarith

private theorem ae_away_from_dyadic_cuts {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : LocalBoxFrame U v z)
    (k : ℕ) :
    ∀ᵐ y ∂(volume : Measure (PParabolic.Space n × ℝ)),
      ∀ j : Fin n, ∀ q : Fin (2 ^ k), 0 < q.val →
      y.1 j ≠ B.outerLo j + (B.outerHi j - B.outerLo j) *
        (q.val : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
  classical
  apply (ae_all_iff).2
  intro j
  apply (ae_all_iff).2
  intro q
  by_cases hq : 0 < q.val
  · have hnull := PParabolic.Analysis.volume_spacetime_coordinate_hyperplane j
      (B.outerLo j + (B.outerHi j - B.outerLo j) *
        (q.val : ℝ) / ((2 ^ k : ℕ) : ℝ))
    have hae : ∀ᵐ y : PParabolic.Space n × ℝ ∂volume,
        y.1 j ≠ B.outerLo j + (B.outerHi j - B.outerLo j) *
          (q.val : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
      rw [ae_iff]
      simpa using hnull
    filter_upwards [hae] with y hy
    intro _
    exact hy
  · filter_upwards [] with y
    exact fun hpos => (hq hpos).elim

private noncomputable def relevantCells {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : LocalBoxFrame U v z)
    (k : ℕ) : Finset (PParabolic.Analysis.DyadicCellIndex n k) :=
  Finset.univ.filter fun i =>
    closure (dyadicCellDomain B k i) ∩
      closure (PParabolic.Analysis.Comparison.spatialBox B.innerLo B.innerHi) ≠ ∅

private noncomputable def cellSlab {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : LocalBoxFrame U v z)
    (k : ℕ) (i : PParabolic.Analysis.DyadicCellIndex n k) :
    Set (PParabolic.Space n × ℝ) :=
  PParabolic.spaceTimeCylinder (dyadicCellDomain B k i)
    B.innerBottomTime B.innerTopTime

private noncomputable def selectedCellUnion {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : LocalBoxFrame U v z)
    (k : ℕ) : Set (PParabolic.Space n × ℝ) :=
  ⋃ i ∈ relevantCells B k, cellSlab B k i

private theorem cell_slabs_pairwise_disjoint {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : LocalBoxFrame U v z)
    (k : ℕ) :
    (↑(relevantCells B k) : Set
      (PParabolic.Analysis.DyadicCellIndex n k)).Pairwise
      (fun i j => Disjoint (cellSlab B k i) (cellSlab B k j)) := by
  intro i hi j hj hij
  rw [Set.disjoint_left]
  rintro ⟨x, t⟩ hx hy
  change x ∈ dyadicCellDomain B k i ∧
      t ∈ Set.Ioo B.innerBottomTime B.innerTopTime at hx
  change x ∈ dyadicCellDomain B k j ∧
      t ∈ Set.Ioo B.innerBottomTime B.innerTopTime at hy
  have hspace := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.cell_domains_disjoint_of_ne B k hij
  exact (Set.disjoint_left.mp hspace) hx.1 hy.1

private theorem cell_slabs_measurable {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : LocalBoxFrame U v z)
    (k : ℕ) (i : PParabolic.Analysis.DyadicCellIndex n k) :
    MeasurableSet (cellSlab B k i) := by
  change MeasurableSet
    (PParabolic.spaceTimeCylinder (dyadicCellDomain B k i)
      B.innerBottomTime B.innerTopTime)
  exact (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen
    (dyadicCellLo B k i)
    (dyadicCellHi B k i)).prod isOpen_Ioo |>.measurableSet

private theorem inner_slab_ae_covered {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : LocalBoxFrame U v z)
    (k : ℕ) :
    (volume : Measure (PParabolic.Space n × ℝ)).restrict
        (PParabolic.Analysis.Comparison.comparisonBox
          B.innerLo B.innerHi B.innerBottomTime B.innerTopTime) ≤
      (volume : Measure (PParabolic.Space n × ℝ)).restrict
        (selectedCellUnion B k) := by
  apply Measure.restrict_mono_ae
  filter_upwards [ae_away_from_dyadic_cuts B k] with y hcuts
  intro hy
  change y.1 ∈ PParabolic.Analysis.Comparison.spatialBox B.innerLo B.innerHi ∧
    y.2 ∈ Set.Ioo B.innerBottomTime B.innerTopTime at hy
  have hy' : y.1 ∈ PParabolic.Analysis.Comparison.spatialBox B.innerLo B.innerHi ∧
      y.2 ∈ Set.Ioo B.innerBottomTime B.innerTopTime := hy
  have hyOuter : y ∈ outerOpen B := by
    change y.1 ∈ PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi ∧
      y.2 ∈ Set.Ioo B.bottomTime B.topTime
    constructor
    · exact B.innerClosure_subset_outer (subset_closure hy'.1)
    · exact
        PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.inner_closed_time_subset_outer_open_time
          B ⟨hy'.2.1.le, hy'.2.2.le⟩
  obtain ⟨i, hyCell⟩ :=
    PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.grid_cell_exists_away_from_cuts
      B k hyOuter hcuts
  have hi : i ∈ relevantCells B k := by
    simp only [relevantCells, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hEmpty
    have hpoint : y.1 ∈ closure
        (dyadicCellDomain B k i) ∩
          closure (PParabolic.Analysis.Comparison.spatialBox B.innerLo B.innerHi) :=
      ⟨subset_closure hyCell.1, subset_closure hy'.1⟩
    rw [hEmpty] at hpoint
    exact hpoint
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, by
    change y.1 ∈ dyadicCellDomain B k i ∧
      y.2 ∈ Set.Ioo B.innerBottomTime B.innerTopTime
    exact ⟨hyCell.1, hy'.2⟩⟩⟩

private theorem selected_cell_union_subset_enclosure {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : LocalBoxFrame U v z)
    (k k₁ : ℕ) (_hk : k₁ ≤ k)
    {K : Set (PParabolic.Space n × ℝ)}
    (hcell : ∀ i : PParabolic.Analysis.DyadicCellIndex n k,
      (closure (dyadicCellDomain B k i) ∩
        closure (PParabolic.Analysis.Comparison.spatialBox B.innerLo B.innerHi) ≠ ∅) →
      closure (dyadicCellDomain B k i) ×ˢ
        Set.Icc B.innerBottomTime B.innerTopTime ⊆ K) :
    selectedCellUnion B k ⊆ K := by
  intro y hy
  change y ∈ ⋃ i ∈ relevantCells B k, cellSlab B k i at hy
  rcases Set.mem_iUnion.mp hy with ⟨i, hi⟩
  rcases Set.mem_iUnion.mp hi with ⟨hmem, hyCell⟩
  have hrel : closure (dyadicCellDomain B k i) ∩
      closure (PParabolic.Analysis.Comparison.spatialBox B.innerLo B.innerHi) ≠ ∅ := by
    simpa [relevantCells] using hmem
  have hcell' := hcell i hrel
  rcases hyCell with ⟨hyx, hyt⟩
  apply hcell'
  exact ⟨subset_closure hyx, hyt.1.le, hyt.2.le⟩

private theorem grid_integral_bound {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : LocalBoxFrame U v z)
    (k : ℕ) (K Q : Set (PParabolic.Space n × ℝ))
    (f g : PParabolic.Space n × ℝ → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hCover : (volume : Measure (PParabolic.Space n × ℝ)).restrict Q ≤
      (volume : Measure (PParabolic.Space n × ℝ)).restrict
        (selectedCellUnion B k))
    (hUnionK : selectedCellUnion B k ⊆ K)
    (hCellK : ∀ i ∈ relevantCells B k, cellSlab B k i ⊆ K)
    (hPairwise : (↑(relevantCells B k) : Set
      (PParabolic.Analysis.DyadicCellIndex n k)).Pairwise
        (fun i j => Disjoint (cellSlab B k i) (cellSlab B k j)))
    (hfInt : Integrable f (volume.restrict K))
    (hgInt : Integrable g (volume.restrict K))
    (hfNonneg : ∀ y, 0 ≤ f y)
    (hgNonneg : ∀ y, 0 ≤ g y)
    (hCellBound : ∀ i ∈ relevantCells B k,
      (∫ y in cellSlab B k i, f y) ≤
        A * (∫ y in cellSlab B k i, g y)) :
    (∫ y in Q, f y) ≤ A * (∫ y in K, g y) := by
  let S := relevantCells B k
  let V := selectedCellUnion B k
  have hFIntV : Integrable f (volume.restrict V) :=
    hfInt.mono_measure (Measure.restrict_mono hUnionK le_rfl)
  have hGIntV : Integrable g (volume.restrict V) :=
    hgInt.mono_measure (Measure.restrict_mono hUnionK le_rfl)
  have hFCellInt : ∀ i ∈ S, IntegrableOn f (cellSlab B k i) volume := by
    intro i hi
    exact hfInt.mono_measure (Measure.restrict_mono (hCellK i hi) le_rfl)
  have hGCellInt : ∀ i ∈ S, IntegrableOn g (cellSlab B k i) volume := by
    intro i hi
    exact hgInt.mono_measure (Measure.restrict_mono (hCellK i hi) le_rfl)
  have hFsum : (∫ y in V, f y) =
      ∑ i ∈ S, (∫ y in cellSlab B k i, f y) :=
    integral_biUnion_finset S
      (fun i hi => cell_slabs_measurable B k i) hPairwise hFCellInt
  have hGsum : (∫ y in V, g y) =
      ∑ i ∈ S, (∫ y in cellSlab B k i, g y) :=
    integral_biUnion_finset S
      (fun i hi => cell_slabs_measurable B k i) hPairwise hGCellInt
  have hsumBound :
      (∑ i ∈ S, (∫ y in cellSlab B k i, f y)) ≤
        A * (∑ i ∈ S, (∫ y in cellSlab B k i, g y)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => hCellBound i hi
  have hVtoK : (volume : Measure (PParabolic.Space n × ℝ)).restrict V ≤
      (volume : Measure (PParabolic.Space n × ℝ)).restrict K :=
    Measure.restrict_mono hUnionK le_rfl
  have hGleK : (∫ y in V, g y) ≤ (∫ y in K, g y) :=
    integral_mono_measure hVtoK
      (Filter.Eventually.of_forall hgNonneg) hgInt
  calc
    _ ≤ ∫ y in V, f y := integral_mono_measure hCover
      (Filter.Eventually.of_forall hfNonneg) hFIntV
    _ = ∑ i ∈ S, (∫ y in cellSlab B k i, f y) := hFsum
    _ ≤ A * (∑ i ∈ S, (∫ y in cellSlab B k i, g y)) := hsumBound
    _ = A * (∫ y in V, g y) := by rw [hGsum]
    _ ≤ A * (∫ y in K, g y) := mul_le_mul_of_nonneg_left hGleK hA

private theorem compact_cell_enclosure {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (B : LocalBoxFrame U v z) :
    ∃ ℓ₀ : ℝ, 0 < ℓ₀ ∧
      (∀ j, B.outerHi j - B.outerLo j = ℓ₀) ∧
      ∃ K : Set (PParabolic.Space n × ℝ), IsCompact K ∧
        K ⊆ outerOpen B ∧
        ∃ k₁ : ℕ, ∀ k, k₁ ≤ k →
          ∀ i : PParabolic.Analysis.DyadicCellIndex n k,
            (closure (dyadicCellDomain B k i) ∩
              closure (PParabolic.Analysis.Comparison.spatialBox B.innerLo B.innerHi) ≠ ∅) →
            closure (dyadicCellDomain B k i) ×ˢ
                Set.Icc B.innerBottomTime B.innerTopTime ⊆ K := by
  obtain ⟨ℓ₀, hℓ₀, hside⟩ := B.outer_isCube
  let inner := PParabolic.Analysis.Comparison.spatialBox B.innerLo B.innerHi
  let outer := PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi
  let midLo : PParabolic.Space n := fun i => (B.outerLo i + B.innerLo i) / 2
  let midHi : PParabolic.Space n := fun i => (B.innerHi i + B.outerHi i) / 2
  have hinnerWidth : ∀ i, B.innerLo i < B.innerHi i := B.innerPositiveWidth
  have hendpointLo i : B.outerLo i < B.innerLo i := by
    have hmem := B.innerClosure_subset_outer
      (inner_lower_endpoint_mem_closure B.innerLo B.innerHi hinnerWidth i)
    simpa [innerLowerEndpoint] using (hmem i).1
  have hendpointHi i : B.innerHi i < B.outerHi i := by
    have hmem := B.innerClosure_subset_outer
      (inner_upper_endpoint_mem_closure B.innerLo B.innerHi hinnerWidth i)
    simpa [innerUpperEndpoint] using (hmem i).2
  have hmidLoLower i : B.outerLo i < midLo i := by
    dsimp [midLo]
    linarith [hendpointLo i]
  have hmidLoUpper i : midLo i < B.innerLo i := by
    dsimp [midLo]
    linarith [hendpointLo i]
  have hmidHiLower i : B.innerHi i < midHi i := by
    dsimp [midHi]
    linarith [hendpointHi i]
  have hmidHiUpper i : midHi i < B.outerHi i := by
    dsimp [midHi]
    linarith [hendpointHi i]
  have hinnerMid : closure inner ⊆
      PParabolic.Analysis.Comparison.spatialBox midLo midHi := by
    intro x hx i
    have hcoord := PParabolic.Analysis.Comparison.coordinate_bounds_of_mem_closure_spatialBox B.innerLo B.innerHi i hx
    exact ⟨lt_of_lt_of_le (hmidLoUpper i) hcoord.1,
      lt_of_le_of_lt hcoord.2 (hmidHiLower i)⟩
  have hmidOuter : closure
      (PParabolic.Analysis.Comparison.spatialBox midLo midHi) ⊆ outer := by
    intro x hx i
    have hcoord := PParabolic.Analysis.Comparison.coordinate_bounds_of_mem_closure_spatialBox midLo midHi i hx
    exact ⟨lt_of_lt_of_le (hmidLoLower i) hcoord.1,
      lt_of_le_of_lt hcoord.2 (hmidHiUpper i)⟩
  let innerClosure := closure inner
  have hInnerCompact : IsCompact innerClosure :=
    PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact
      B.innerLo B.innerHi
  have hmidOpen : IsOpen (PParabolic.Analysis.Comparison.spatialBox midLo midHi) :=
    PParabolic.Equation.Internal.Comparison.spatialBox_isOpen midLo midHi
  obtain ⟨δ, hδ, hδinner⟩ := hInnerCompact.exists_cthickening_subset_open hmidOpen hinnerMid
  have hpow : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hev : ∀ᶠ k in atTop, ℓ₀ / δ < (2 : ℝ) ^ k :=
    hpow.eventually_gt_atTop (ℓ₀ / δ)
  obtain ⟨k₁, hk₁⟩ := Filter.eventually_atTop.1 hev
  let Kspace := closure (PParabolic.Analysis.Comparison.spatialBox midLo midHi)
  let K := Kspace ×ˢ Set.Icc B.innerBottomTime B.innerTopTime
  have hKspacecompact : IsCompact Kspace :=
    PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact midLo midHi
  have hKcompact : IsCompact K := hKspacecompact.prod isCompact_Icc
  have hKsubset : K ⊆ outerOpen B := by
    intro y hy
    rcases hy with ⟨hyx, hyt⟩
    have htime :=
      PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.inner_closed_time_subset_outer_open_time
        B hyt
    rw [outerOpen, PParabolic.Analysis.Comparison.comparisonBox]
    exact ⟨hmidOuter hyx, htime.1, htime.2⟩
  refine ⟨ℓ₀, hℓ₀, hside, K, hKcompact, hKsubset, k₁, ?_⟩
  intro k hk i hmeet
  have hpowk : ℓ₀ / δ < ((2 ^ k : ℕ) : ℝ) := by
    have hpowk := hk₁ k hk
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hpowk
  have hden : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hwidth : ℓ₀ / ((2 ^ k : ℕ) : ℝ) < δ := by
    apply (div_lt_iff₀ hden).2
    have hm := (div_lt_iff₀ hδ).mp hpowk
    nlinarith
  rcases Set.nonempty_iff_ne_empty.mpr hmeet with ⟨y, hyCell, hyInner⟩
  have hclose : ∀ x ∈ closure (dyadicCellDomain B k i),
      dist x y ≤ ℓ₀ / ((2 ^ k : ℕ) : ℝ) := by
    intro x hx
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (div_nonneg hℓ₀.le (Nat.cast_nonneg _))).2
    intro j
    have hxj := PParabolic.Analysis.Comparison.coordinate_bounds_of_mem_closure_spatialBox
      (dyadicCellLo B k i)
      (dyadicCellHi B k i) j hx
    have hyj := PParabolic.Analysis.Comparison.coordinate_bounds_of_mem_closure_spatialBox
      (dyadicCellLo B k i)
      (dyadicCellHi B k i) j hyCell
    rw [Real.norm_eq_abs, Pi.sub_apply, abs_le]
    have hjwidth := dyadic_cell_width B k i j
    rw [hside j] at hjwidth
    constructor <;> linarith
  have hcellMid : closure (dyadicCellDomain B k i) ⊆
      PParabolic.Analysis.Comparison.spatialBox midLo midHi := by
    intro x hx
    have hthick : x ∈ Metric.cthickening δ innerClosure :=
      Metric.mem_cthickening_of_dist_le x y δ innerClosure hyInner
        (le_of_lt ((hclose x hx).trans_lt hwidth))
    exact hδinner hthick
  intro y' hy'
  rcases hy' with ⟨hyx, hyt⟩
  exact ⟨subset_closure (hcellMid hyx), hyt⟩

private theorem dyadic_cell_scale_tendsto_zero {ell₀ : ℝ} :
    Tendsto (fun k : ℕ => ell₀ / ((2 ^ k : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hden : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) atTop atTop := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  simpa using tendsto_const_nhds.div_atTop hden

private theorem integral_rate_tendstoInMeasure {n : ℕ}
    (S K : Set (PParabolic.Space n × ℝ)) (p : PParabolic.Exponent)
    (k₀ k₁ : ℕ) (ell₀ C : ℝ) (f : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hKcompact : IsCompact K) (hSmeas : MeasurableSet S) (hSK : S ⊆ K)
    (hcont : ∀ k, ContinuousOn (f k) K)
    (hnonneg : ∀ k y, y ∈ S → 0 ≤ f k y)
    (hbound : ∀ k, Nat.max k₀ k₁ ≤ k →
      (∫ y in S, (f k y) ^ p.val) ≤ C * (ell₀ / ((2 ^ k : ℕ) : ℝ)) ^ p.val) :
    TendstoInMeasure (volume.restrict S) f atTop (fun _ => 0) := by
  let μ := volume.restrict S
  have hscale : Tendsto (fun k : ℕ => ell₀ / ((2 ^ k : ℕ) : ℝ)) atTop (𝓝 0) :=
    dyadic_cell_scale_tendsto_zero
  have hscalePow : Tendsto
      (fun k : ℕ => (ell₀ / ((2 ^ k : ℕ) : ℝ)) ^ p.val) atTop (𝓝 0) := by
    convert (Real.continuousAt_rpow_const 0 p.val (Or.inr p.pos.le)).tendsto.comp hscale using 1
    · funext k
      rfl
    · simp [Real.zero_rpow (ne_of_gt p.pos)]
  have hIntegralUpper : Tendsto
      (fun k : ℕ => C * (ell₀ / ((2 ^ k : ℕ) : ℝ)) ^ p.val) atTop (𝓝 0) := by
    have hC : Tendsto (fun _ : ℕ => C) atTop (𝓝 C) := tendsto_const_nhds
    simpa using hC.mul hscalePow
  let I : ℕ → ℝ := fun k => ∫ y in S, (f k y) ^ p.val
  have hI_nonneg : ∀ k, 0 ≤ I k := by
    intro k
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem hSmeas] with y hy
    exact Real.rpow_nonneg (hnonneg k y hy) _
  have hI_bound : ∀ᶠ k : ℕ in atTop,
      I k ≤ C * (ell₀ / ((2 ^ k : ℕ) : ℝ)) ^ p.val := by
    filter_upwards [eventually_atTop.2
      ⟨Nat.max k₀ k₁, fun k hk => hbound k hk⟩] with k hk
    simpa only [I] using hk
  have hrootUpper : Tendsto
      (fun k : ℕ => (C * (ell₀ / ((2 ^ k : ℕ) : ℝ)) ^ p.val) ^ p.val⁻¹)
      atTop (𝓝 0) := by
    have hpow := hIntegralUpper
    convert (Real.continuousAt_rpow_const 0 p.val⁻¹
      (Or.inr (inv_nonneg.mpr p.pos.le))).tendsto.comp hpow using 1
    · funext k
      rfl
    · exact congrArg nhds (Real.zero_rpow (ne_of_gt (inv_pos.mpr p.pos))).symm
  have hrootUpperENN : Tendsto
      (fun k : ℕ => ENNReal.ofReal
        ((C * (ell₀ / ((2 ^ k : ℕ) : ℝ)) ^ p.val) ^ p.val⁻¹)) atTop (𝓝 0) := by
    convert ENNReal.continuous_ofReal.continuousAt.tendsto.comp hrootUpper using 1
    · funext k
      rfl
    · simp
  have hAES : ∀ k, AEStronglyMeasurable (f k) μ := by
    intro k
    exact (hcont k).aestronglyMeasurable_of_subset_isCompact hKcompact hSmeas hSK
  have hLp : Tendsto (fun k : ℕ => eLpNorm (f k) p.q μ) atTop (𝓝 0) := by
    have hle : ∀ᶠ k : ℕ in atTop,
        eLpNorm (f k) p.q μ ≤ ENNReal.ofReal
          ((C * (ell₀ / ((2 ^ k : ℕ) : ℝ)) ^ p.val) ^ p.val⁻¹) := by
      filter_upwards [hI_bound] with k hk
      have hpowCont : ContinuousOn (fun y => (f k y) ^ p.val) K :=
        (Real.continuous_rpow_const p.pos.le).comp_continuousOn' (hcont k)
      have hpowInt : Integrable (fun y => (f k y) ^ p.val) μ := by
        have hIcompact : IntegrableOn (fun y => (f k y) ^ p.val) K volume :=
          ContinuousOn.integrableOn_compact hKcompact hpowCont
        exact (hIcompact.mono_set hSK).integrable
      have hnorm : (fun y => ‖f k y‖ ^ p.val) =ᵐ[μ] (fun y => (f k y) ^ p.val) := by
        filter_upwards [ae_restrict_mem hSmeas] with y hy
        rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg k y hy)]
      have hNormInt : Integrable (fun y => ‖f k y‖ ^ p.val) μ :=
        hpowInt.congr hnorm.symm
      have hmem : MemLp (f k) p.q μ := by
        apply (integrable_norm_rpow_iff (hAES k) p.q_ne_zero ENNReal.ofReal_ne_top).mp
        simpa only [p.q_toReal] using hNormInt
      rw [MemLp.eLpNorm_eq_integral_rpow_norm p.q_ne_zero ENNReal.ofReal_ne_top hmem]
      apply ENNReal.ofReal_le_ofReal
      have hIeq : (∫ y, ‖f k y‖ ^ p.val ∂μ) = I k := by
        calc
          (∫ y, ‖f k y‖ ^ p.val ∂μ) = ∫ y, (f k y) ^ p.val ∂μ :=
            integral_congr_ae hnorm
          _ = I k := rfl
      simp only [p.q_toReal]
      rw [hIeq]
      exact Real.rpow_le_rpow (hI_nonneg k) (by simpa [I] using hk)
        (inv_nonneg.mpr p.pos.le)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrootUpperENN
      (Filter.Eventually.of_forall fun _ => zero_le) hle
  have hLp' : Tendsto
      (fun k : ℕ => eLpNorm (f k - fun _ => (0 : ℝ)) p.q μ) atTop (𝓝 0) := by
    have heq : (fun k : ℕ => eLpNorm (f k - fun _ => (0 : ℝ)) p.q μ) =
        fun k => eLpNorm (f k) p.q μ := by
      funext k
      congr 1
      ext y
      simp
    rw [heq]
    exact hLp
  exact tendstoInMeasure_of_tendsto_eLpNorm p.q_ne_zero hLp'

/-- A strict negative trace puts the positive part of every available
spatial slice in the zero-trace space on the cell. -/
private theorem kks_positive_slice_zero_trace {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDc : IsCompact (closure D))
    {a b : ℝ} {r : BoundedLimitPoint n → ℝ} {G : BoundedLimitVectorField n}
    (hE : HasEnergyOn p D a b r G)
    (hr : ContinuousOn r (closure D ×ˢ Ioo a b))
    (htrace : ∀ z ∈ frontier D ×ˢ Ioo a b, r z < 0) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∃ w : FunctionSpaces.W10pFunction D p.q,
        w.toFun = (fun x => max (r (x, t)) 0) ∧
        w.grad = (fun x => (if 0 < r (x, t) then G (x, t) else 0).toVec) := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr
    (hDc.isBounded.subset subset_closure).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  filter_upwards [ae_restrict_mem (μ := volume) isOpen_Ioo.measurableSet,
    Analysis.Internal.ae_memLp_sections p hE.value_memLp,
    Analysis.Internal.ae_memLp_sections p hE.gradient_memLp, hE.weakGradient]
    with t ht hu hg hw
  let u : FunctionSpaces.W1pFunction D p.q :=
    { toFun := fun x => r (x, t)
      grad := fun x => (G (x, t)).toVec
      memLp := hu
      gradMemLp := fun i => hg.eval_piLp i
      hasWeakGradient := hw }
  let K := closure D ∩ (fun x => r (x, t)) ⁻¹' Ici 0
  have hc : ContinuousOn (fun x => r (x, t)) (closure D) :=
    hr.comp (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx, ht⟩)
  have hcK : IsCompact K :=
    hDc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici)
      inter_subset_left
  have hk : K ⊆ D := by
    intro x hx
    by_contra hn
    have hfr : x ∈ frontier D := hD.frontier_eq.symm ▸ ⟨hx.1, hn⟩
    exact (htrace (x, t) ⟨hfr, ht⟩).not_ge hx.2
  obtain ⟨w, hw, hg⟩ := exists_w10p_of_local_compactSupport p hD hcK hk
    (positivePartW1p p hD u) (fun x hx hK => max_eq_right (not_lt.mp
      (fun h => hK ⟨subset_closure hx, h.le⟩)))
  apply w10p_replace_representatives w _ _ hw
  intro i
  apply hg i |>.trans
  exact Eventually.of_forall fun x => by
    by_cases h : 0 < r (x, t) <;> simp [positivePartW1p, u, h]

/-- Apply the space-time affine Poincaré inequality to the zero-trace
positive slices, retaining the full gradient on the right. -/
private theorem kks_affine_cell_rate {n : ℕ} (p : Exponent)
    (C : ℝ) (hC : 0 ≤ C)
    (hP : ∀ (c : Space n) {ℓ : ℝ}, 0 < ℓ → ∀ a b : ℝ, a < b →
      ∀ (f : BoundedLimitPoint n → ℝ) (G : BoundedLimitPoint n → Space n),
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          ∃ w : FunctionSpaces.W10pFunction (FunctionSpaces.affineCell c ℓ) p.q,
            w.toFun = (fun x => f (x, t)) ∧ w.grad = (fun x => G (x, t))) →
        Integrable (fun t => ∫ x, ‖f (x, t)‖ ^ p.val
          ∂volume.restrict (FunctionSpaces.affineCell c ℓ)) (volume.restrict (Ioo a b)) →
        Integrable (fun t => ∫ x, ‖HilbertVec.ofVec (G (x, t))‖ ^ p.val
          ∂volume.restrict (FunctionSpaces.affineCell c ℓ)) (volume.restrict (Ioo a b)) →
        (∫ t, (∫ x, ‖f (x, t)‖ ^ p.val ∂volume.restrict (FunctionSpaces.affineCell c ℓ))
          ∂volume.restrict (Ioo a b)) ≤
        C * ℓ ^ p.val * ∫ t, (∫ x, ‖HilbertVec.ofVec (G (x, t))‖ ^ p.val
          ∂volume.restrict (FunctionSpaces.affineCell c ℓ)) ∂volume.restrict (Ioo a b))
    (c : Space n) {ℓ a b : ℝ} (hℓ : 0 < ℓ) (hab : a < b)
    {r : BoundedLimitPoint n → ℝ} {H : BoundedLimitVectorField n}
    (hDc : IsCompact (closure (FunctionSpaces.affineCell c ℓ)))
    (hE : HasEnergyOn p (FunctionSpaces.affineCell c ℓ) a b r H)
    (hr : ContinuousOn r (closure (FunctionSpaces.affineCell c ℓ) ×ˢ Ioo a b))
    (htrace : ∀ z ∈ frontier (FunctionSpaces.affineCell c ℓ) ×ˢ Ioo a b, r z < 0) :
    (∫ z in spaceTimeCylinder (FunctionSpaces.affineCell c ℓ) a b,
      (max (r z) 0) ^ p.val) ≤
    C * ℓ ^ p.val * ∫ z in spaceTimeCylinder (FunctionSpaces.affineCell c ℓ) a b, ‖H z‖ ^ p.val := by
  let D := FunctionSpaces.affineCell c ℓ
  let m := (volume.restrict D).prod (volume.restrict (Ioo a b))
  let f : BoundedLimitPoint n → ℝ := fun z => max (r z) 0
  let Hpos : BoundedLimitVectorField n := fun z => if 0 < r z then H z else 0
  let G : BoundedLimitPoint n → Space n := fun z => (Hpos z).toVec
  have hD := FunctionSpaces.affineCell_isOpen c hℓ
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr
    (hDc.isBounded.subset subset_closure).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hrLp : MemLp r p.q m := hE.value_memLp
  have hf : MemLp f p.q m := by
    simpa [f, FunctionSpaces.Internal.SobolevTruncation.centeredPositivePart] using
      FunctionSpaces.Internal.SobolevTruncation.memLp_centeredPositivePart hrLp 0
  have hg : MemLp H p.q m := hE.gradient_memLp
  have hlevel : NullMeasurableSet {z | 0 < r z} m :=
    nullMeasurableSet_lt aemeasurable_const hE.value_memLp.aestronglyMeasurable.aemeasurable
  have hgpos : MemLp Hpos p.q m := by
    refine hg.mono ?_ (Eventually.of_forall fun z => ?_)
    · have hmeas : AEStronglyMeasurable ({z | 0 < r z}.indicator H) m :=
        hg.aestronglyMeasurable.indicator₀ hlevel
      exact hmeas
    · by_cases hz : 0 < r z <;> simp [Hpos, hz]
  have hIf := hf.integrable_norm_rpow p.q_ne_zero ENNReal.ofReal_ne_top
  have hIg := hg.integrable_norm_rpow p.q_ne_zero ENNReal.ofReal_ne_top
  have hIgpos := hgpos.integrable_norm_rpow p.q_ne_zero ENNReal.ofReal_ne_top
  simp only [p.q_toReal] at hIf hIg hIgpos
  have hGeq (z : BoundedLimitPoint n) : HilbertVec.ofVec (G z) = Hpos z := by simp [G]
  have hsl := kks_positive_slice_zero_trace p hD hDc hE hr htrace
  have hpoincare := hP c hℓ a b hab f G hsl
    (by simpa only using hIf.integral_prod_right)
    (by simpa only [hGeq] using hIgpos.integral_prod_right)
  have hprod : volume.restrict (spaceTimeCylinder D a b) = m := (cylinder_measure_eq D a b).symm
  have hmono : (∫ z, ‖Hpos z‖ ^ p.val ∂m) ≤ ∫ z, ‖H z‖ ^ p.val ∂m :=
    integral_mono hIgpos hIg (fun z => Real.rpow_le_rpow (norm_nonneg _) (by
      by_cases hz : 0 < r z <;> simp [Hpos, hz]) p.pos.le)
  calc
    _ = ∫ z, ‖f z‖ ^ p.val ∂m := by
      rw [hprod]
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        change max (r z) 0 ^ p.val = ‖f z‖ ^ p.val
        rw [show ‖f z‖ = max (r z) 0 from Real.norm_of_nonneg (le_max_right (r z) 0)]
    _ ≤ C * ℓ ^ p.val * ∫ z, ‖Hpos z‖ ^ p.val ∂m := by
      rw [integral_prod_symm _ hIf, integral_prod_symm _ hIgpos]
      simpa only [hGeq] using hpoincare
    _ ≤ _ := by
      rw [hprod]
      exact mul_le_mul_of_nonneg_left hmono (mul_nonneg hC (Real.rpow_nonneg hℓ.le _))

/-- Solve each cell of a dyadic grid with the original trace and remove its
finite coordinate grid from the weak formulation by the thin-strip argument. -/
private theorem kks_dyadic_weak_family {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    {U : Set (BoundedLimitPoint n)} {u : BoundedLimitPoint n → ℝ} {z : BoundedLimitPoint n}
    (B : LocalBoxFrame U u z) (hu : ContinuousOn u U)
    (hs : PParabolic.Coefficient.IsSuperparabolic p A U (fun y => (u y : EReal)))
    (hdir : ∀ (V : Set (BoundedLimitPoint n)) (v : BoundedLimitPoint n → ℝ), ContinuousOn v V →
      KKSBoxSolvesOn p A V v) (M : ℝ) (hM : ∀ y ∈ U, |u y| ≤ M) :
    ∃ f : ℕ → BoundedLimitPoint n → ℝ,
      (∀ k, ContinuousOn (f k) (outerOpen B)) ∧
      (∀ k, PParabolic.Coefficient.IsWeakSupersolution p A (outerOpen B) (f k)) ∧
      (∀ k y, y ∈ outerOpen B → |f k y| ≤ M ∧ f k y ≤ u y) ∧
      (∀ k i y, y ∈ frontier (dyadicCellDomain B k i) ×ˢ Ioo B.bottomTime B.topTime →
        f k y = u y) := by
  classical
  have hOU : outerOpen B ⊆ U := subset_closure.trans B.outerClosed_subset_U
  have hcellclosed k (i : Analysis.DyadicCellIndex n k) :
      closure (dyadicCellOpen B k i) ⊆ U := by
    rw [dyadic_cell_closure_eq_closed]
    exact (dyadic_cell_closed_subset_outer B k i).trans B.outerClosed_subset_U
  have hsol k (i : Analysis.DyadicCellIndex n k) :=
    hdir U u hu (dyadicCellLo B k i) (dyadicCellHi B k i) B.bottomTime B.topTime
      (dyadic_cell_width_pos B k i) B.timePositive (hcellclosed k i)
  choose h hhc hh hhb using hsol
  have hle k (i : Analysis.DyadicCellIndex n k) (y : BoundedLimitPoint n)
      (hy : y ∈ dyadicCellOpen B k i) : h k i y ≤ u y := by
    apply EReal.coe_le_coe_iff.mp
    exact hs.2.2.2.2 (dyadicCellLo B k i) (dyadicCellHi B k i) B.bottomTime B.topTime
      (dyadic_cell_width_pos B k i) B.timePositive (hcellclosed k i) (h k i) (hhc k i)
      ⟨(hhc k i).mono subset_closure, hh k i⟩
      (fun x hx => (hhb k i hx).symm ▸ le_rfl) y hy
  have hfill (k : ℕ) :
      ∃ f : BoundedLimitPoint n → ℝ, ContinuousOn f (outerOpen B) ∧
        PParabolic.Coefficient.IsWeakSupersolution p A (outerOpen B) f ∧
        (∀ y ∈ outerOpen B, |f y| ≤ M ∧ f y ≤ u y) ∧
        (∀ i y, y ∈ frontier (dyadicCellDomain B k i) ×ˢ Ioo B.bottomTime B.topTime →
          f y = u y) := by
    let planes : Finset (Fin n × ℝ) :=
      (Finset.univ : Finset (Fin n × Fin (2 ^ k))).image
        (fun j => (j.1, B.outerLo j.1 + (B.outerHi j.1 - B.outerLo j.1) *
          (j.2.val : ℝ) / ((2 ^ k : ℕ) : ℝ)))
    have hcover (y : BoundedLimitPoint n) (hy : y ∈ outerOpen B \ ⋃ j ∈ planes, {y | y.1 j.1 = j.2}) :
        ∃ i ∈ (Finset.univ : Finset (Analysis.DyadicCellIndex n k)),
          y.1 ∈ dyadicCellDomain B k i := by
      obtain ⟨i, hi⟩ :=
        PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.grid_cell_exists_away_from_cuts
          B k hy.1 (fun j q _ he =>
            hy.2 (mem_iUnion.mpr ⟨_, mem_iUnion.mpr
              ⟨Finset.mem_image.mpr ⟨(j,q), Finset.mem_univ _, rfl⟩, he⟩⟩))
      exact ⟨i, Finset.mem_univ _, hi.1⟩
    have hMh (i : Analysis.DyadicCellIndex n k) (y : BoundedLimitPoint n)
        (hy : y ∈ outerOpen B ∩ dyadicCellOpen B k i) : |h k i y| ≤ M := by
      obtain ⟨G, hG⟩ := hh k i
      have hD := Equation.Internal.Comparison.spatialBox_isOpen (dyadicCellLo B k i) (dyadicCellHi B k i)
      obtain ⟨H, hH⟩ := kks_weak_subsolution_const (p := p) (ν := ν) (Λ := Λ)
        (A := A) (hD.prod isOpen_Ioo) (-M)
      have hDc := Equation.Internal.Comparison.spatialBox_closure_isCompact
        (dyadicCellLo B k i) (dyadicCellHi B k i)
      have hqcl := Equation.Internal.Comparison.comparisonBox_closure
        (dyadicCellLo B k i) (dyadicCellHi B k i) B.timePositive
      have hlow := continuous_local_order (ν := ν) (Λ := Λ) hD
        (hDc.isBounded.subset subset_closure) B.timePositive
        (hqcl ▸ hhc k i) continuousOn_const hG.to_super_and_sub.1 hH
        (fun x hx => by
          have hx' : x ∈ dyadicCellFace B k i := by
            rwa [dyadicCellFace, comparisonBoundary_eq_parabolicBoundary]
          rw [hhb k i hx']
          exact (abs_le.mp (hM x (B.outerClosed_subset_U
            (dyadic_cell_closed_subset_outer B k i
              (dyadic_cell_face_subset_closed B k i hx'))))).1)
      exact abs_le.mpr ⟨hlow y hy.2, (hle k i y hy.2).trans (le_abs_self _ |>.trans (hM y (hOU hy.1)))⟩
    obtain ⟨f, hfc, hf, hfM, hfi, hfo⟩ :=
      kks_finite_grid_approximation hn p ν Λ A B.bottomTime B.topTime B.timePositive
        (U := outerOpen B) (fun _ hy => hy.2) u (hu.mono hOU)
        (hs.restrict (outerOpen_isOpen B) hOU) (hdir (outerOpen B))
        Finset.univ (dyadicCellLo B k) (dyadicCellHi B k) (h k)
        (fun _ _ hij => cell_domains_disjoint_of_ne B k hij) (hhc k) (hh k) (hhb k)
        (fun i y hy => hle k i y hy.2) M (fun y hy => hM y (hOU hy)) hMh planes hcover
    refine ⟨f, hfc, hf, ?_, ?_⟩
    · intro y hy
      refine ⟨hfM y hy, ?_⟩
      by_cases hmem : ∃ i, y.1 ∈ dyadicCellDomain B k i
      · obtain ⟨i, hi⟩ := hmem
        rw [hfi i (Finset.mem_univ _) ⟨hi, mem_univ _⟩]
        exact hle k i y ⟨hi, hy.2⟩
      · exact (hfo y fun i _ hi => hmem ⟨i,hi⟩).le
    · intro i y hy
      apply hfo
      intro j _ hj
      by_cases hji : j = i
      · subst j
        exact ((Equation.Internal.Comparison.spatialBox_isOpen (dyadicCellLo B k i)
          (dyadicCellHi B k i)).frontier_eq ▸ hy.1).2 hj
      · obtain ⟨x, hxj, hxi⟩ := mem_closure_iff_nhds.mp (frontier_subset_closure hy.1)
          (dyadicCellDomain B k j) ((Equation.Internal.Comparison.spatialBox_isOpen
            (dyadicCellLo B k j) (dyadicCellHi B k j)).mem_nhds hj)
        exact Set.disjoint_left.mp (cell_domains_disjoint_of_ne B k hji) hxj hxi
  choose f hfc hf hfM hff using hfill
  exact ⟨f, hfc, hf, hfM, hff⟩

/-- Uniform local energy for the same-field fills gives the vanishing mesh
factor after summing the cellwise zero-trace estimates. -/
private theorem kks_dyadic_cutoff_convergence {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    {U : Set (BoundedLimitPoint n)} {u : BoundedLimitPoint n → ℝ} {z : BoundedLimitPoint n}
    (B : LocalBoxFrame U u z) (f : ℕ → BoundedLimitPoint n → ℝ) (M : ℝ)
    (hfc : ∀ k, ContinuousOn (f k) (outerOpen B))
    (hf : ∀ k, PParabolic.Coefficient.IsWeakSupersolution p A (outerOpen B) (f k))
    (hfM : ∀ k y, y ∈ outerOpen B → |f k y| ≤ M)
    (hff : ∀ k i y, y ∈ frontier (dyadicCellDomain B k i) ×ˢ Ioo B.bottomTime B.topTime →
      f k y = u y)
    (s : BoundedLimitPoint n → ℝ) (hs : ContDiff ℝ 1 s) {η : ℝ} (hη : 0 < η)
    (happ : ∀ y ∈ outerClosed B, |s y - u y| < η / 2) :
    TendstoInMeasure (volume.restrict (innerOpen B))
      (fun k y => max (s y - f k y - η) 0) atTop (fun _ => 0) := by
  obtain ⟨ℓ, hℓ, hside, K, hK, hKO, k₀, hcell⟩ := compact_cell_enclosure B
  obtain ⟨C, hC, _, _, hP⟩ := FunctionSpaces.exists_affine_cell_poincare_constant hn p
  choose G hG using hf
  let O := outerOpen B
  let I := innerOpen B
  have hO := outerOpen_isOpen B
  let m := (volume : Measure (BoundedLimitPoint n)).restrict K
  let H : BoundedLimitVectorField n := testSpatialGradient s
  have hrawH := PParabolic.Coefficient.hasEnergyOnOpen_of_coherent
    (Equation.Internal.Comparison.contDiff_local_energy_carriers p univ hs).1
    (Equation.Internal.Comparison.contDiff_local_energy_carriers p univ hs).2
  have hHm : MemLp H p.q m := (hrawH.memLp_compact isOpen_univ hK (subset_univ K)).2
  obtain ⟨L, hL, hGm⟩ := (PParabolic.Coefficient.Internal.compact_supersolution_estimates p (ν := ν) (Λ := Λ) A hO f G hG
    (fun K hKU hK => ⟨M, fun k => (ae_restrict_mem hK.measurableSet).mono
      (fun y hy => hfM k y (hKU hy))⟩) K hK hKO).1
  let D := (eLpNorm H p.q m).toReal + L
  have hD : 0 ≤ D := add_nonneg ENNReal.toReal_nonneg hL
  let g (k : ℕ) : BoundedLimitVectorField n := fun y => H y - G k y
  have hg (k : ℕ) : MemLp (g k) p.q m := hHm.sub (hGm k).1
  have hgB (k : ℕ) : eLpNorm (g k) p.q m ≤ ENNReal.ofReal D := by
    calc
      _ ≤ eLpNorm H p.q m + eLpNorm (G k) p.q m :=
        eLpNorm_sub_le p.q_one_lt.le
      _ ≤ ENNReal.ofReal D := by
        dsimp only [D]
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hL, ENNReal.ofReal_toReal hHm.eLpNorm_ne_top]
        exact add_le_add_right (hGm k).2 _
  have hpower (k : ℕ) :
      Integrable (fun y => ‖g k y‖ ^ p.val) m ∧
        (∫ y, ‖g k y‖ ^ p.val ∂m) ≤ D ^ p.val := by
    refine ⟨by simpa only [p.q_toReal] using
      (hg k).integrable_norm_rpow p.q_ne_zero ENNReal.ofReal_ne_top, ?_⟩
    have hh := hgB k
    rw [MemLp.eLpNorm_eq_integral_rpow_norm p.q_ne_zero ENNReal.ofReal_ne_top (hg k),
      p.q_toReal, ENNReal.ofReal_le_ofReal_iff hD] at hh
    have hI0 : 0 ≤ ∫ y, ‖g k y‖ ^ p.val ∂m :=
      integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) _
    have hb := Real.rpow_le_rpow (Real.rpow_nonneg hI0 _) hh p.pos.le
    rwa [← Real.rpow_mul hI0, inv_mul_cancel₀ p.pos.ne', Real.rpow_one] at hb
  let r (k : ℕ) : BoundedLimitPoint n → ℝ := fun y => s y - f k y - η
  let w (k : ℕ) : BoundedLimitPoint n → ℝ := fun y => max (r k y) 0
  have hw (k : ℕ) : ContinuousOn (w k) O := by
    have hr : ContinuousOn (r k) O :=
      (hs.continuous.continuousOn.sub (hfc k)).sub continuousOn_const
    exact (continuous_id.max (continuous_const (y := (0 : ℝ)))).comp_continuousOn hr
  apply integral_rate_tendstoInMeasure I (closure I) p k₀ k₀ ℓ (C * D ^ p.val) w
    (by
      change IsCompact (closure (comparisonBox B.innerLo B.innerHi B.innerBottomTime B.innerTopTime))
      rw [Equation.Internal.Comparison.comparisonBox_closure _ _ B.innerTimePositive]
      exact (Equation.Internal.Comparison.spatialBox_closure_isCompact _ _).prod isCompact_Icc)
    (innerOpen_isOpen B).measurableSet subset_closure (fun k => (hw k).mono B.innerClosed_subset_outerOpen)
    (fun _ _ _ => le_max_right _ _)
  intro k hk
  have hk₀ : k₀ ≤ k := le_trans (le_max_left _ _) hk
  let d : ℝ := ℓ / ((2 ^ k : ℕ) : ℝ)
  have hd : 0 < d := div_pos hℓ (by positivity)
  have hcK (i : Analysis.DyadicCellIndex n k) (hi : i ∈ relevantCells B k) :=
    hcell k hk₀ i (by simpa [relevantCells] using hi)
  have hsmall (i : Analysis.DyadicCellIndex n k) (hi : i ∈ relevantCells B k) :
      cellSlab B k i ⊆ K :=
    fun y hy => hcK i hi ⟨subset_closure hy.1, hy.2.1.le, hy.2.2.le⟩
  have hcellRate (i : Analysis.DyadicCellIndex n k) (hi : i ∈ relevantCells B k) :
      (∫ y in cellSlab B k i, (w k y) ^ p.val) ≤
        C * d ^ p.val * ∫ y in cellSlab B k i, ‖g k y‖ ^ p.val := by
    let X := dyadicCellDomain B k i
    have hX : IsOpen X := Equation.Internal.Comparison.spatialBox_isOpen _ _
    have hXc : IsCompact (closure X) := Equation.Internal.Comparison.spatialBox_closure_isCompact _ _
    have hboxK : closure X ×ˢ Icc B.innerBottomTime B.innerTopTime ⊆ K := hcK i hi
    have hboxO := hboxK.trans hKO
    have hcl := Equation.Internal.Comparison.comparisonBox_closure
      (dyadicCellLo B k i) (dyadicCellHi B k i) B.innerTimePositive
    have hEs := (Equation.Internal.Comparison.contDiff_local_energy_carriers p univ hs).2.2
      X hX B.innerBottomTime B.innerTopTime B.innerTimePositive
      (hcl.symm ▸ hXc.prod isCompact_Icc) (subset_univ _)
    have hEf := (hG k).1.rawEnergy.2.2 X hX hXc B.innerBottomTime B.innerTopTime B.innerTimePositive hboxO
    have hXb := hXc.isBounded.subset subset_closure
    have hEr : HasEnergyOn p X B.innerBottomTime B.innerTopTime (r k) (g k) := by
      simpa only [r, g, H, Pi.sub_apply, sub_eq_add_neg] using
        (Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_const_bounded hXb
          (hasEnergyOn_sub hX hXb hEs hEf) (-η))
    have hr : ContinuousOn (r k) (closure X ×ˢ Ioo B.innerBottomTime B.innerTopTime) :=
      ((hs.continuous.continuousOn.sub ((hfc k).mono
        ((prod_mono subset_rfl Ioo_subset_Icc_self).trans hboxO))).sub continuousOn_const)
    have ht (y : BoundedLimitPoint n) (hy : y ∈ frontier X ×ˢ Ioo B.innerBottomTime B.innerTopTime) :
        r k y < 0 := by
      have hyO : y ∈ O := hboxO ⟨frontier_subset_closure hy.1, hy.2.1.le, hy.2.2.le⟩
      have he := hff k i y ⟨hy.1, hyO.2⟩
      have hp := (abs_lt.mp (happ y (subset_closure hyO))).2
      dsimp [r]
      rw [he]
      linarith
    have hXeq : X = FunctionSpaces.affineCell (dyadicCellLo B k i) d :=
      dyadic_cell_eq_affine B k i hℓ hside
    change (∫ y in spaceTimeCylinder X B.innerBottomTime B.innerTopTime, max (r k y) 0 ^ p.val) ≤
      C * d ^ p.val * ∫ y in spaceTimeCylinder X B.innerBottomTime B.innerTopTime, ‖g k y‖ ^ p.val
    rw [hXeq]
    exact kks_affine_cell_rate p C hC hP _ hd B.innerTimePositive
      (hXeq ▸ hXc) (hXeq ▸ hEr) (hXeq ▸ hr) (hXeq ▸ ht)
  have hgrid := grid_integral_bound B k K I
    (fun y => (w k y) ^ p.val) (fun y => ‖g k y‖ ^ p.val) (C * d ^ p.val)
    (mul_nonneg hC (Real.rpow_nonneg hd.le _)) (inner_slab_ae_covered B k)
    (selected_cell_union_subset_enclosure B k k₀ hk₀ (hcell k hk₀)) hsmall
    (cell_slabs_pairwise_disjoint B k)
    (ContinuousOn.integrableOn_compact hK
      ((Real.continuous_rpow_const p.pos.le).comp_continuousOn' ((hw k).mono hKO)))
    (hpower k).1 (fun _ => Real.rpow_nonneg (le_max_right _ _) _)
    (fun _ => Real.rpow_nonneg (norm_nonneg _) _) hcellRate
  calc
    _ ≤ C * d ^ p.val * ∫ y in K, ‖g k y‖ ^ p.val := hgrid
    _ ≤ C * d ^ p.val * D ^ p.val :=
      mul_le_mul_of_nonneg_left (hpower k).2 (mul_nonneg hC (Real.rpow_nonneg hd.le _))
    _ = _ := by dsimp only [d]; ring

/-- For any fixed discrepancy threshold, a smooth approximation and a
strict downward shift detect the discrepancy via the cell cutoffs. -/
private theorem kks_dyadic_convergence_in_measure {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    {U : Set (BoundedLimitPoint n)} {u : BoundedLimitPoint n → ℝ} {z : BoundedLimitPoint n}
    (B : LocalBoxFrame U u z) (hu : ContinuousOn u U) (hU : IsOpen U)
    (f : ℕ → BoundedLimitPoint n → ℝ) (M : ℝ)
    (hfc : ∀ k, ContinuousOn (f k) (outerOpen B))
    (hf : ∀ k, PParabolic.Coefficient.IsWeakSupersolution p A (outerOpen B) (f k))
    (hfM : ∀ k y, y ∈ outerOpen B → |f k y| ≤ M ∧ f k y ≤ u y)
    (hff : ∀ k i y, y ∈ frontier (dyadicCellDomain B k i) ×ˢ Ioo B.bottomTime B.topTime →
      f k y = u y) :
    TendstoInMeasure (volume.restrict (innerOpen B)) f atTop u := by
  apply tendstoInMeasure_iff_norm.mpr
  intro δ hδ
  let η := δ / 2
  have hη : 0 < η := half_pos hδ
  obtain ⟨s, _, hs, _, _, _, happ⟩ :=
    Analysis.Internal.exists_contDiff_compactSupport_uniform_approx_on_compact hU
      (outerClosed_isCompact B) B.outerClosed_subset_U u hu hη
  have hc := kks_dyadic_cutoff_convergence hn p ν Λ A B f M hfc hf
    (fun k y hy => (hfM k y hy).1) hff s (hs.of_le (by simp)) hη happ
  have hsmall := tendstoInMeasure_iff_norm.mp hc (δ / 4) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsmall
    (fun _ => zero_le) (fun k => measure_mono_ae ?_)
  filter_upwards [ae_restrict_mem (μ := volume) (innerOpen_isOpen B).measurableSet] with y hy
  intro hbad
  have hyO := B.innerClosed_subset_outerOpen (subset_closure hy)
  have hle := (hfM k y hyO).2
  change δ ≤ ‖f k y - u y‖ at hbad
  rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hle)] at hbad
  have herr := (abs_lt.mp (happ y (subset_closure hyO))).1
  change δ / 4 ≤ ‖max (s y - f k y - η) 0 - 0‖
  rw [sub_zero, Real.norm_of_nonneg (le_max_right (s y - f k y - η) 0)]
  have hmax := le_max_left (s y - f k y - η) 0
  dsimp only [η] at herr hmax
  linarith only [herr, hmax, hbad]

/-- A bounded continuous comparison supersolution is weak once the same-field
continuous solves are available on all relatively compact boxes. -/
private theorem kks_weak_of_continuous_superparabolic {n : ℕ}
    (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ) (A : StructureOperator n)
    [IsResolutivityStructure p ν Λ A] {U : Set (BoundedLimitPoint n)} (u : BoundedLimitPoint n → ℝ)
    (M : ℝ) (hM : ∀ y ∈ U, |u y| ≤ M) (hu : ContinuousOn u U)
    (hs : PParabolic.Coefficient.IsSuperparabolic p A U (fun y => (u y : EReal)))
    (hdir : ∀ (V : Set (BoundedLimitPoint n)) (v : BoundedLimitPoint n → ℝ), ContinuousOn v V →
      KKSBoxSolvesOn p A V v) :
    PParabolic.Coefficient.IsWeakSupersolution p A U u := by
  apply kks_weak_supersolution_of_local_cover p ν Λ A hs.1 u M hM
  intro z hz
  obtain ⟨B⟩ := nonempty_local_box_frame hn U hs.1 u
    (fun _ _ => ⟨univ, univ_mem, M, fun y hy => hM y hy.2⟩) z hz
  obtain ⟨f, hfc, hf, hfM, hff⟩ :=
    kks_dyadic_weak_family hn p ν Λ A B hu hs hdir M hM
  have hm := kks_dyadic_convergence_in_measure hn p ν Λ A B hu hs.1 f M hfc hf hfM hff
  obtain ⟨σ, _, hlim⟩ := hm.exists_seq_tendsto_ae
  have hI := innerOpen_isOpen B
  have hIO : innerOpen B ⊆ outerOpen B := subset_closure.trans B.innerClosed_subset_outerOpen
  refine ⟨innerOpen B, hI, B.point_mem_inner, hIO.trans
    (subset_closure.trans B.outerClosed_subset_U), ?_⟩
  exact bounded_weak_supersolution_limit hn p ν Λ A (innerOpen B) hI (fun k => f (σ k)) u
    (fun k => (hf (σ k)).restrict hI hIO)
    (fun K hKI hK => ⟨M, fun k => (ae_restrict_mem hK.measurableSet).mono
      (fun y hy => (hfM (σ k) y (hIO (hKI hy))).1)⟩) hlim

/-- A one-member fitted union gives a solve on each relatively compact
comparison cylinder, including its initial and lateral trace. -/
private theorem kks_box_solves_of_fitted_dirichlet {n : ℕ} (p : Exponent)
    (A : StructureOperator n)
    (hdir : ∀ (F : FittedBoxes n) (a d : ℝ), a < d →
      ∀ g : C(parabolicBoundary F.base a d, ℝ), ∃ s : BoundedLimitPoint n → ℝ,
        ContinuousOn s (closure (spaceTimeCylinder F.base a d)) ∧
        PParabolic.Coefficient.IsWeakSolution p A (spaceTimeCylinder F.base a d) s ∧
        ∀ z : parabolicBoundary F.base a d, s z = g z)
    (U : Set (BoundedLimitPoint n)) (u : BoundedLimitPoint n → ℝ) (hu : ContinuousOn u U) :
    KKSBoxSolvesOn p A U u := by
  intro lo hi a d hwidth had hQ
  let F : FittedBoxes n :=
    ⟨1, fun _ => lo, fun _ => hi, fun _ => hwidth, by
      intro i x y hxy
      have hxy' : x.2 = y.2 := by
        cases hx : x.2 <;> cases hy : y.2 <;> simp [hx, hy] at hxy ⊢
        · exact ((hwidth i).ne hxy).elim
        · exact ((hwidth i).ne hxy.symm).elim
      exact Prod.ext (Subsingleton.elim _ _) hxy'⟩
  have hbase : F.base = spatialBox lo hi := by
    change (⋃ _ : Fin 1, spatialBox lo hi) = spatialBox lo hi
    rw [iUnion_const]
  have hQF : spaceTimeCylinder F.base a d = comparisonBox lo hi a d := by
    rw [hbase]
    rfl
  have hb : ∀ y ∈ parabolicBoundary F.base a d, y ∈ U := by
    intro y hy
    apply hQ
    rw [Equation.Internal.Comparison.comparisonBox_closure _ _ had]
    rw [hbase] at hy
    rcases hy with ⟨hx, ht⟩ | ⟨hx, ht⟩
    · exact ⟨hx, (show y.2 = a from ht).symm ▸ left_mem_Icc.mpr had.le⟩
    · exact ⟨frontier_subset_closure hx, ht⟩
  let g : C(parabolicBoundary F.base a d, ℝ) :=
    ⟨fun y => u y, continuousOn_iff_continuous_domRestrict.mp (hu.mono hb)⟩
  obtain ⟨s, hsc, hs, hsg⟩ := hdir F a d had g
  refine ⟨s, hQF ▸ hsc, hQF ▸ hs, ?_⟩
  intro y hy
  exact hsg ⟨y, by simpa only [hbase, comparisonBoundary_eq_parabolicBoundary] using hy⟩

/-- The increasing common-top replacement orbit of a continuous lower obstacle
has a continuous weak supersolution limit that is homogeneous off contact. -/
theorem kks_lower_obstacle_replacements {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (F : FittedBoxes n) (hF : 0 < F.count) (b c : ℝ) (hbc : b < c)
    (ψ : Space n × ℝ → ℝ) (hψ : ContinuousOn ψ (closure (spaceTimeCylinder F.base b c))) :
    ∃ u : Space n × ℝ → ℝ,
      (∃ (B : ℕ → CommonTopBox F.base b c) (h w : ℕ → Space n × ℝ → ℝ),
        (w 0 = ψ ∧ RecurrentBoxSchedule B ∧
          (∀ j, ContinuousOn (w j) (closure (spaceTimeCylinder F.base b c))) ∧
          (∀ j, let Q := comparisonBox (B j).lo (B j).hi (B j).bottom c
                ContinuousOn (h j) (closure Q) ∧
                PParabolic.Coefficient.IsWeakSolution p A Q (h j) ∧
                EqOn (h j) (w j) (comparisonBoundary (B j).lo (B j).hi (B j).bottom c) ∧
                w (j + 1) = parabolicModification
                  (spatialBox (B j).lo (B j).hi ×ˢ Ioc (B j).bottom c)
                  (w j) (fun z => max (w j z) (h j z))) ∧
          (∃ M : ℝ, ∀ j z, z ∈ spaceTimeCylinder F.base b c → |w j z| ≤ M) ∧
          (∀ z ∈ spaceTimeCylinder F.base b c,
            Monotone (fun j => w j z) ∧ Tendsto (fun j => w j z) atTop (𝓝 (u z))))) ∧
      LowerSemicontinuousOn u (spaceTimeCylinder F.base b c) ∧
      PParabolic.Coefficient.IsWeakSupersolution p A (spaceTimeCylinder F.base b c) u ∧
      (∀ z ∈ spaceTimeCylinder F.base b c, ψ z ≤ u z) ∧
      ContinuousOn u (spaceTimeCylinder F.base b c) ∧
      PParabolic.Coefficient.IsWeakSolution p A
        (spaceTimeCylinder F.base b c ∩ {z | ψ z < u z}) u := by
  obtain ⟨B,hB⟩ := exists_recurrent_common_top_schedule F hF hbc
  have hmod := homogeneous_modulus_for_field hn p ν Λ A
  have hbox := kks_box_solves_of_fitted_dirichlet p A
    (exists_continuous_fitted_dirichlet hn p ν Λ A)
  have hsolve (Q : CommonTopBox F.base b c) (g : BoundedLimitPoint n → ℝ)
      (hg : ContinuousOn g (closure (spaceTimeCylinder F.base b c))) :
      ∃ s : BoundedLimitPoint n → ℝ, ContinuousOn s (closure (comparisonBox Q.lo Q.hi Q.bottom c)) ∧
        PParabolic.Coefficient.IsWeakSolution p A (comparisonBox Q.lo Q.hi Q.bottom c) s ∧
        EqOn s g (comparisonBoundary Q.lo Q.hi Q.bottom c) :=
    hbox _ g hg Q.lo Q.hi Q.bottom c Q.spatialStrict Q.bottom_mem.2
      (kks_step_closure_subset Q hbc)
  obtain ⟨u, ⟨h,w,h0,hw,hs,⟨M,hM⟩,hlim⟩,husc,hle⟩ :=
    kks_orbit_with_fixed_schedule p ν Λ A F b c hbc B ψ hψ hsolve
  have hD : IsOpen F.base := isOpen_iUnion fun i =>
    Equation.Internal.Comparison.spatialBox_isOpen (F.lo i) (F.hi i)
  have hc := kks_limit_continuous hn p ν Λ A hmod F hbc B hB h w ψ u h0 hψ hs
    (fun z hz => (hlim z hz).2) hsolve
  have hcomp := kks_superparabolic_of_orbit p ν Λ A hD B hB h w u hw hs hlim husc
  have hub (z : BoundedLimitPoint n) (hz : z ∈ spaceTimeCylinder F.base b c) : |u z| ≤ M :=
    le_of_tendsto (hlim z hz).2.abs (Eventually.of_forall fun j => hM j z hz)
  exact ⟨u, ⟨B,h,w,h0,hB,hw,hs,⟨M,hM⟩,hlim⟩,husc,
    kks_weak_of_continuous_superparabolic hn p ν Λ A u M hub hc hcomp
      hbox, hle, hc,
    kks_limit_noncontact hn p ν Λ A hmod hD hbc B hB h w ψ u h0 hψ hw hs M hM hlim⟩

/-- The KKS lower-obstacle orbit converges to an interior weak supersolution
that is continuous in the cylinder and solves the equation off contact. -/
theorem lower_obstacle_kks_interior_limit {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (F : FittedBoxes n) (hF : 0 < F.count) (b c : ℝ) (hbc : b < c)
    (ψ : Space n × ℝ → ℝ) (hψ : ContinuousOn ψ (closure (spaceTimeCylinder F.base b c))) :
    ∃ u : Space n × ℝ → ℝ,
      (∃ (B : ℕ → CommonTopBox F.base b c) (h w : ℕ → Space n × ℝ → ℝ),
        (w 0 = ψ ∧ RecurrentBoxSchedule B ∧
          (∀ j, ContinuousOn (w j) (closure (spaceTimeCylinder F.base b c))) ∧
          (∀ j, let Q := comparisonBox (B j).lo (B j).hi (B j).bottom c
                ContinuousOn (h j) (closure Q) ∧
                PParabolic.Coefficient.IsWeakSolution p A Q (h j) ∧
                EqOn (h j) (w j) (comparisonBoundary (B j).lo (B j).hi (B j).bottom c) ∧
                w (j + 1) = parabolicModification
                  (spatialBox (B j).lo (B j).hi ×ˢ Ioc (B j).bottom c)
                  (w j) (fun z => max (w j z) (h j z))) ∧
          (∃ M : ℝ, ∀ j z, z ∈ spaceTimeCylinder F.base b c → |w j z| ≤ M) ∧
          (∀ z ∈ spaceTimeCylinder F.base b c,
            Monotone (fun j => w j z) ∧ Tendsto (fun j => w j z) atTop (𝓝 (u z))))) ∧
      LowerSemicontinuousOn u (spaceTimeCylinder F.base b c) ∧
      PParabolic.Coefficient.IsWeakSupersolution p A (spaceTimeCylinder F.base b c) u ∧
      (∀ z ∈ spaceTimeCylinder F.base b c, ψ z ≤ u z) ∧
      ContinuousOn u (spaceTimeCylinder F.base b c) ∧
      PParabolic.Coefficient.IsWeakSolution p A
        (spaceTimeCylinder F.base b c ∩ {z | ψ z < u z}) u :=
  kks_lower_obstacle_replacements hn p ν Λ A F hF b c hbc ψ hψ

private theorem obstacle_cylinder_closure {n : ℕ} (D : Set (Space n)) {a d : ℝ}
    (had : a < d) :
    closure (spaceTimeCylinder D a d) = closure D ×ˢ Icc a d := by
  change closure (D ×ˢ Ioo a d) = _
  rw [closure_prod_eq, closure_Ioo had.ne]

private theorem obstacle_boundary_subset {n : ℕ} (D : Set (Space n)) {a d : ℝ}
    (had : a < d) : parabolicBoundary D a d ⊆ closure D ×ˢ Icc a d := by
  rintro y (⟨hy, ht⟩ | ⟨hy, ht⟩)
  · exact ⟨hy, (show y.2 = a from ht).symm ▸ left_mem_Icc.mpr had.le⟩
  · exact ⟨frontier_subset_closure hy, ht⟩

private theorem kks_orbit_le_barrier {n : ℕ} (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    {D E : Set (Space n)} (hE : IsOpen E) {b c a d : ℝ}
    (had : a < d) (hdc : d ≤ c) (B : ℕ → CommonTopBox D b c)
    (h w : ℕ → BoundedLimitPoint n → ℝ)
    (hstep : ∀ j, let Q := comparisonBox (B j).lo (B j).hi (B j).bottom c
      ContinuousOn (h j) (closure Q) ∧ PParabolic.Coefficient.IsWeakSolution p A Q (h j) ∧
        EqOn (h j) (w j) (comparisonBoundary (B j).lo (B j).hi (B j).bottom c) ∧
        w (j + 1) = parabolicModification
          (spatialBox (B j).lo (B j).hi ×ˢ Ioc (B j).bottom c)
          (w j) (fun z => max (w j z) (h j z)))
    (H : BoundedLimitPoint n → ℝ) (hHc : ContinuousOn H (closure (spaceTimeCylinder E a d)))
    (hH : PParabolic.Coefficient.IsWeakSupersolution p A (spaceTimeCylinder E a d) H)
    (h₀ : ∀ z ∈ closure E ×ˢ Icc a d, z.1 ∈ D → w 0 z ≤ H z)
    (hb : ∀ j z, z ∈ parabolicBoundary E a d → z.1 ∈ D → w j z ≤ H z) :
    ∀ j z, z ∈ closure E ×ˢ Icc a d → z.1 ∈ D → w j z ≤ H z := by
  classical
  obtain ⟨G, hG⟩ := hH
  rw [obstacle_cylinder_closure E had] at hHc
  intro j
  induction j with
  | zero => exact h₀
  | succ j ih =>
    intro z hz hzD
    let S := spatialBox (B j).lo (B j).hi
    let s := (B j).bottom
    let Q := comparisonBox (B j).lo (B j).hi s c
    let P := S ×ˢ Ioc s c
    by_cases hzP : z ∈ P
    · by_cases hzB : z ∈ parabolicBoundary E a d
      · exact hb (j + 1) z hzB hzD
      have hzE : z.1 ∈ E := by
        by_contra hn
        exact hzB (Or.inr ⟨hE.frontier_eq.symm ▸ ⟨hz.1, hn⟩, hz.2⟩)
      have haz : a < z.2 := by
        refine lt_of_le_of_ne hz.2.1 ?_
        intro he
        exact hzB (Or.inl ⟨hz.1, he.symm⟩)
      let J := S ∩ E
      let l := max s a
      have hlz : l < z.2 := max_lt_iff.mpr ⟨hzP.2.1, haz⟩
      have hld := hlz.trans_le hz.2.2
      have hS : IsOpen S := Equation.Internal.Comparison.spatialBox_isOpen _ _
      have hJ : IsOpen J := hS.inter hE
      have hJb : Bornology.IsBounded J :=
        ((Equation.Internal.Comparison.spatialBox_closure_isCompact (B j).lo (B j).hi).isBounded.subset
          subset_closure).subset inter_subset_left
      have hJcS : closure J ⊆ closure S := closure_mono inter_subset_left
      have hJcE : closure J ⊆ closure E := closure_mono inter_subset_right
      have hCS : closure J ×ˢ Icc l d ⊆ closure Q := by
        rw [show Q = comparisonBox (B j).lo (B j).hi s c from rfl,
          Equation.Internal.Comparison.comparisonBox_closure _ _ (B j).bottom_mem.2]
        exact prod_mono hJcS (Icc_subset_Icc (le_max_left _ _) hdc)
      have hCE : closure J ×ˢ Icc l d ⊆ closure E ×ˢ Icc a d :=
        prod_mono hJcE (Icc_subset_Icc_left (le_max_right _ _))
      have hVO : IsOpen (spaceTimeCylinder J l d) := hJ.prod isOpen_Ioo
      have hVS : spaceTimeCylinder J l d ⊆ Q :=
        prod_mono inter_subset_left (Ioo_subset_Ioo (le_max_left _ _) hdc)
      have hVE : spaceTimeCylinder J l d ⊆ spaceTimeCylinder E a d :=
        prod_mono inter_subset_right (Ioo_subset_Ioo_left (le_max_right _ _))
      obtain ⟨L, hL⟩ := (hstep j).2.1
      have hB (y : BoundedLimitPoint n) (hy : y ∈ parabolicBoundary J l d) : h j y ≤ H y := by
        have hyC := obstacle_boundary_subset J hld hy
        have hyD : y.1 ∈ D := (B j).compactInside (hJcS hyC.1)
        have hfaces :
            y ∈ parabolicBoundary S s c ∨ y ∈ parabolicBoundary E a d := by
          rcases hy with ⟨hx, ht⟩ | ⟨hx, ht⟩
          · have ht' : y.2 = l := ht
            by_cases hsa : a ≤ s
            · exact Or.inl (Or.inl ⟨hJcS hx, ht'.trans (max_eq_left hsa)⟩)
            · exact Or.inr (Or.inl ⟨hJcE hx, ht'.trans (max_eq_right (le_of_not_ge hsa))⟩)
          · have hnotJ : y.1 ∉ J := ((hJ.frontier_eq ▸ hx) : y.1 ∈ closure J \ J).2
            by_cases hyS : y.1 ∈ S
            · exact Or.inr (Or.inr ⟨hE.frontier_eq.symm ▸
                ⟨hJcE hyC.1, fun he => hnotJ ⟨hyS, he⟩⟩, (hCE hyC).2⟩)
            · exact Or.inl (Or.inr ⟨hS.frontier_eq.symm ▸ ⟨hJcS hyC.1, hyS⟩,
                Icc_subset_Icc (le_max_left _ _) hdc ht⟩)
        rcases hfaces with hs | he
        · rw [(hstep j).2.2.1 (comparisonBoundary_eq_parabolicBoundary _ _ _ _ ▸ hs)]
          exact ih y (hCE hyC) hyD
        · by_cases hs : y ∈ parabolicBoundary S s c
          · rw [(hstep j).2.2.1 (comparisonBoundary_eq_parabolicBoundary _ _ _ _ ▸ hs)]
            exact hb j y he hyD
          · have hyP : y ∈ P := by
              have hyS : y.1 ∈ S := by
                by_contra hn
                exact hs (Or.inr ⟨hS.frontier_eq.symm ▸ ⟨hJcS hyC.1, hn⟩,
                  Icc_subset_Icc (le_max_left _ _) hdc hyC.2⟩)
              have hsy : s < y.2 := by
                refine lt_of_le_of_ne ((le_max_left s a).trans hyC.2.1) ?_
                intro heq
                exact hs (Or.inl ⟨hJcS hyC.1, heq.symm⟩)
              exact ⟨hyS, hsy, hyC.2.2.trans hdc⟩
            have hk := hb (j + 1) y he hyD
            rw [(hstep j).2.2.2] at hk
            change parabolicModification P (w j) (fun x => max (w j x) (h j x)) y ≤ H y at hk
            simp only [parabolicModification, Set.piecewise, if_pos hyP] at hk
            exact (le_max_right _ _).trans hk
      have hle := continuous_local_order (ν := ν) (Λ := Λ) hJ hJb hld
        (hHc.mono hCE) ((hstep j).1.mono hCS)
        (hG.restrict hVO hVE) (hL.to_super_and_sub.2.restrict hVO hVS) hB
      have hleC := le_on_closure hle
        ((hstep j).1.mono (by rwa [obstacle_cylinder_closure J hld]))
        (hHc.mono (by rwa [obstacle_cylinder_closure J hld]))
      rw [(hstep j).2.2.2]
      change parabolicModification P (w j) (fun y => max (w j y) (h j y)) z ≤ H z
      simp only [parabolicModification, Set.piecewise, if_pos hzP]
      exact max_le (ih z hz hzD)
        (hleC (by rw [obstacle_cylinder_closure J hld]; exact
          ⟨subset_closure ⟨hzP.1, hzE⟩, hlz.le, hz.2.2⟩))
    · rw [(hstep j).2.2.2]
      change parabolicModification P (w j) (fun y => max (w j y) (h j y)) z ≤ H z
      simpa only [parabolicModification, Set.piecewise, if_neg hzP] using ih z hz hzD

private theorem kks_orbit_boundary {n : ℕ} {D : Set (Space n)} {b c : ℝ}
    (hD : IsOpen D) (B : ℕ → CommonTopBox D b c) (h w : ℕ → BoundedLimitPoint n → ℝ)
    (hs : ∀ j, w (j + 1) = parabolicModification
      (spatialBox (B j).lo (B j).hi ×ˢ Ioc (B j).bottom c)
      (w j) (fun z => max (w j z) (h j z))) :
    ∀ j, EqOn (w j) (w 0) (parabolicBoundary D b c) := by
  intro j
  induction j with
  | zero => exact fun _ _ => rfl
  | succ j ih =>
    intro y hy
    rw [hs j]
    have hn : y ∉ spatialBox (B j).lo (B j).hi ×ˢ Ioc (B j).bottom c := by
      intro hp
      rcases hy with ⟨_, ht⟩ | ⟨hx, _⟩
      · exact (not_lt_of_ge ((show y.2 = b from ht).symm ▸ (B j).bottom_mem.1.le)) hp.2.1
      · exact ((hD.frontier_eq ▸ hx) : y.1 ∈ closure D \ D).2
          ((B j).compactInside (subset_closure hp.1))
    simpa only [parabolicModification, Set.piecewise, if_neg hn] using ih hy

private theorem kks_fitted_open {n : ℕ} (F : FittedBoxes n) : IsOpen F.base :=
  isOpen_iUnion fun i => Equation.Internal.Comparison.spatialBox_isOpen (F.lo i) (F.hi i)

private theorem kks_fitted_compact_closure {n : ℕ} (F : FittedBoxes n) :
    IsCompact (closure F.base) := by
  rw [FittedBoxes.base, closure_iUnion_of_finite]
  exact isCompact_iUnion fun i =>
    Equation.Internal.Comparison.spatialBox_closure_isCompact (F.lo i) (F.hi i)

private theorem kks_shrunk_face {n : ℕ} (x : Space n) (i : Fin n) (r s : ℝ)
    (hs : 0 < s) :
    ∀ᶠ y in 𝓝 x, (r < y i ↔ x i + s * (r - x i) < y i) ∧
      (y i < r ↔ y i < x i + s * (r - x i)) := by
  rcases lt_trichotomy r (x i) with h | h | h
  · have h' : x i + s * (r - x i) < x i := by
      linarith only [mul_neg_of_pos_of_neg hs (sub_neg.mpr h)]
    filter_upwards [
      (isOpen_lt continuous_const (continuous_apply i)).mem_nhds h,
      (isOpen_lt continuous_const (continuous_apply i)).mem_nhds h'] with y hy hy'
    exact ⟨iff_of_true hy hy', iff_of_false (not_lt_of_gt hy) (not_lt_of_gt hy')⟩
  · simp [h]
  · have h' : x i < x i + s * (r - x i) := by
      linarith only [mul_pos hs (sub_pos.mpr h)]
    filter_upwards [
      (isOpen_lt (continuous_apply i) continuous_const).mem_nhds h,
      (isOpen_lt (continuous_apply i) continuous_const).mem_nhds h'] with y hy hy'
    exact ⟨iff_of_false (not_lt_of_gt hy) (not_lt_of_gt hy'), iff_of_true hy hy'⟩

/-- A homothety about a spatial boundary point preserves the local fitted
geometry and confines the comparison solve to a prescribed neighborhood. -/
private theorem kks_fitted_near {n : ℕ} (F : FittedBoxes n) (x : Space n)
    (r : ℝ) (hr : 0 < r) :
    ∃ E : FittedBoxes n, closure E.base ⊆ Metric.closedBall x r ∧
      ∀ᶠ y in 𝓝 x, y ∈ E.base ↔ y ∈ F.base := by
  obtain ⟨R, hR⟩ := (kks_fitted_compact_closure F).isBounded.subset_ball_lt 0 x
  let s := r / R
  have hs : 0 < s := div_pos hr hR.1
  let f (y : Space n) : Space n := x + s • (y - x)
  have hf (y : Space n) (i : Fin n) : f y i = x i + s * (y i - x i) := rfl
  let E : FittedBoxes n :=
    ⟨F.count, fun j => f (F.lo j), fun j => f (F.hi j), fun j i => by
      rw [hf, hf]
      exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right (F.strict j i) _) hs) _,
      fun i j k heq => by
        apply F.distinct i
        have hdist :
            x i + s * ((if j.2 then F.hi j.1 i else F.lo j.1 i) - x i) =
              x i + s * ((if k.2 then F.hi k.1 i else F.lo k.1 i) - x i) := by
          cases hj : j.2 <;> cases hk : k.2 <;> simpa [hj, hk, hf] using heq
        exact sub_left_injective (mul_left_cancel₀ hs.ne' (add_left_cancel hdist))⟩
  refine ⟨E, ?_, ?_⟩
  · apply closure_minimal _ Metric.isClosed_closedBall
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    let v : Space n := fun i => x i + (y i - x i) / s
    have hv (i : Fin n) : f v i = y i := by
      rw [hf]
      dsimp [v]
      field_simp
      ring
    have hvF : v ∈ F.base := by
      apply mem_iUnion.mpr
      refine ⟨j, fun i => ?_⟩
      have hh := hj i
      change f (F.lo j) i < y i ∧ y i < f (F.hi j) i at hh
      rw [← hv i, hf, hf, hf] at hh
      constructor
      · have hl := lt_of_mul_lt_mul_left (lt_of_add_lt_add_left hh.1) hs.le
        linarith only [hl]
      · have hu := lt_of_mul_lt_mul_left (lt_of_add_lt_add_left hh.2) hs.le
        linarith only [hu]
    have hvd : dist v x < R := hR.2 (subset_closure hvF)
    have hyf : y = f v := funext fun i => (hv i).symm
    rw [Metric.mem_closedBall, hyf]
    calc
      dist (f v) x = s * dist v x := by
        rw [show f v = x + s • (v - x) from rfl, dist_self_add_left,
          norm_smul, Real.norm_eq_abs, abs_of_pos hs, dist_eq_norm]
      _ ≤ s * R := mul_le_mul_of_nonneg_left hvd.le hs.le
      _ = r := div_mul_cancel₀ r hR.1.ne'
  · have hlo := Filter.eventually_all.mpr fun j : Fin F.count =>
      Filter.eventually_all.mpr fun i => kks_shrunk_face x i (F.lo j i) s hs
    have hhi := Filter.eventually_all.mpr fun j : Fin F.count =>
      Filter.eventually_all.mpr fun i => kks_shrunk_face x i (F.hi j i) s hs
    filter_upwards [hlo, hhi] with y hlo hhi
    simp only [FittedBoxes.base, mem_iUnion]
    exact exists_congr fun j => forall_congr' fun i =>
      ((hlo j i).1.symm).and (hhi j i).2.symm
/-- Initial barriers use a uniform strict margin on a short bottom collar.
Lateral barriers are homogeneous solves on a shrunk fitted cylinder, with
large data on its artificial boundary. Both bound the original orbit. -/
private theorem kks_limit_boundary {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (F : FittedBoxes n) {b c : ℝ} (hbc : b < c)
    (ψ u : BoundedLimitPoint n → ℝ) (hψ : ContinuousOn ψ (closure (spaceTimeCylinder F.base b c)))
    (B : ℕ → CommonTopBox F.base b c) (h w : ℕ → BoundedLimitPoint n → ℝ)
    (hseed : w 0 = ψ) (hw : ∀ j, ContinuousOn (w j) (closure (spaceTimeCylinder F.base b c)))
    (hstep : ∀ j, let Q := comparisonBox (B j).lo (B j).hi (B j).bottom c
      ContinuousOn (h j) (closure Q) ∧ PParabolic.Coefficient.IsWeakSolution p A Q (h j) ∧
        EqOn (h j) (w j) (comparisonBoundary (B j).lo (B j).hi (B j).bottom c) ∧
        w (j + 1) = parabolicModification
          (spatialBox (B j).lo (B j).hi ×ˢ Ioc (B j).bottom c)
          (w j) (fun z => max (w j z) (h j z)))
    (M : ℝ) (hM : ∀ j z, z ∈ spaceTimeCylinder F.base b c → |w j z| ≤ M)
    (hlim : ∀ z ∈ spaceTimeCylinder F.base b c, Tendsto (fun j => w j z) atTop (𝓝 (u z)))
    (hlo : ∀ z ∈ spaceTimeCylinder F.base b c, ψ z ≤ u z) :
    ∀ z ∈ parabolicBoundary F.base b c, z.2 < c →
      Tendsto u (𝓝[spaceTimeCylinder F.base b c] z) (𝓝 (ψ z)) := by
  let D := F.base
  let U := spaceTimeCylinder D b c
  have hD : IsOpen D := kks_fitted_open F
  have hDb := (kks_fitted_compact_closure F).isBounded.subset subset_closure
  have htrace : ∀ j, EqOn (w j) ψ (parabolicBoundary D b c) := by
    rw [← hseed]
    exact kks_orbit_boundary hD B h w (fun j => (hstep j).2.2.2)
  have hwM (j : ℕ) (y : BoundedLimitPoint n) (hy : y ∈ closure D ×ˢ Icc b c) : w j y ≤ M :=
    le_on_closure (fun x hx => le_of_abs_le (hM j x hx)) (hw j) continuousOn_const
      ((obstacle_cylinder_closure D hbc).symm ▸ hy)
  intro z hz hzc
  have hzC : z ∈ closure U :=
    (obstacle_cylinder_closure D hbc).symm ▸ obstacle_boundary_subset D hbc hz
  have hψT := (hψ z hzC).mono subset_closure
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro l hl
    filter_upwards [(tendsto_order.mp hψT).1 l hl, self_mem_nhdsWithin] with y hy hyU
    exact hy.trans_le (hlo y hyU)
  · intro m hm
    let ε := (m - ψ z) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hm)
    have hεm : ψ z + ε < m := by dsimp [ε]; linarith only [hm]
    have use_barrier {E : Set (Space n)} {a d : ℝ} (hE : IsOpen E)
        (had : a < d) (hdc : d ≤ c) (H : BoundedLimitPoint n → ℝ)
        (hHc : ContinuousOn H (closure (spaceTimeCylinder E a d)))
        (hH : PParabolic.Coefficient.IsWeakSupersolution p A (spaceTimeCylinder E a d) H)
        (hHψ : ∀ y ∈ closure E ×ˢ Icc a d, y.1 ∈ D → ψ y ≤ H y)
        (hHb : ∀ j y, y ∈ parabolicBoundary E a d → y.1 ∈ D → w j y ≤ H y)
        (hzH : z ∈ closure (spaceTimeCylinder E a d)) (hHm : H z < m)
        (hnear : spaceTimeCylinder E a d ∈ 𝓝[U] z) :
        ∀ᶠ y in 𝓝[U] z, u y < m := by
      have hupper := kks_orbit_le_barrier p ν Λ A hE had hdc B h w hstep H hHc hH
        (fun y hy hyD => hseed.symm ▸ hHψ y hy hyD) hHb
      have hTH : Tendsto H (𝓝[U] z) (𝓝 (H z)) :=
        (hHc z hzH).mono_left (nhdsWithin_le_of_mem
          (mem_of_superset hnear subset_closure))
      filter_upwards [hnear, self_mem_nhdsWithin, (tendsto_order.mp hTH).2 m hHm]
        with y hy hyU hym
      exact lt_of_le_of_lt (le_of_tendsto (hlim y hyU) (Eventually.of_forall fun j =>
        hupper j y ⟨subset_closure hy.1, Ioo_subset_Icc_self hy.2⟩ hyU.1)) hym
    by_cases hzb : z.2 = b
    · let g : C(parabolicBoundary D b c, ℝ) :=
        ⟨fun y => ψ y, continuousOn_iff_continuous_domRestrict.mp
          (hψ.mono ((obstacle_cylinder_closure D hbc).symm ▸ obstacle_boundary_subset D hbc))⟩
      obtain ⟨V, hVc, hV, hVg⟩ := exists_continuous_fitted_dirichlet hn p ν Λ A F b c hbc g
      have hVdata (y : BoundedLimitPoint n) (hy : y ∈ parabolicBoundary D b c) : V y = ψ y :=
        hVg ⟨y, hy⟩
      obtain ⟨d, hbd, hdc, hgap⟩ :=
        Supersolutions.Internal.Comparison.exists_positive_discrepancy_bottom_gap D hD hDb b c
          hbc ψ V (obstacle_cylinder_closure D hbc ▸ hψ)
          (obstacle_cylinder_closure D hbc ▸ hVc)
          (fun y hy => (hVdata y hy).symm.le) ε hε
      let H : BoundedLimitPoint n → ℝ := fun y => V y + ε
      have hclosed : closure (spaceTimeCylinder D b d) ⊆ closure U := by
        rw [obstacle_cylinder_closure D hbd, obstacle_cylinder_closure D hbc]
        exact prod_mono subset_rfl (Icc_subset_Icc_right hdc.le)
      have hopen : spaceTimeCylinder D b d ⊆ U :=
        prod_mono subset_rfl (Ioo_subset_Ioo_right hdc.le)
      obtain ⟨G, hG⟩ := hV
      have hHs : PParabolic.Coefficient.IsWeakSupersolution p A (spaceTimeCylinder D b d) H :=
        ⟨G, (hG.to_super_and_sub.1.add_const ε).restrict (hD.prod isOpen_Ioo) hopen⟩
      have hHψ (y : BoundedLimitPoint n) (hy : y ∈ closure D ×ˢ Icc b d) : ψ y ≤ H y := by
        have hsmall := hgap y hy
        dsimp [H]
        linarith only [hsmall]
      refine use_barrier hD hbd hdc.le H ((hVc.mono hclosed).add continuousOn_const)
        hHs (fun y hy _ => hHψ y hy) ?_ ?_ ?_ ?_
      · intro j y hy _
        have hyB : y ∈ parabolicBoundary D b c :=
          hy.elim Or.inl (fun h => Or.inr ⟨h.1, Icc_subset_Icc_right hdc.le h.2⟩)
        rw [htrace j hyB]
        exact hHψ y (obstacle_boundary_subset D hbd hy)
      · rw [obstacle_cylinder_closure D hbd]
        exact ⟨(obstacle_boundary_subset D hbc hz).1, hzb.symm ▸ left_mem_Icc.mpr hbd.le⟩
      · simpa only [H, hVdata z hz] using hεm
      · have ht : ∀ᶠ y : BoundedLimitPoint n in 𝓝 z, y.2 < d :=
          (isOpen_lt continuous_snd continuous_const).mem_nhds (show z.2 < d by rw [hzb]; exact hbd)
        filter_upwards [ht.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y ht hy
        exact ⟨hy.1, hy.2.1, ht⟩
    · have hzs : z.1 ∈ frontier D := by
        rcases hz with ⟨_, ht⟩ | ⟨hx, _⟩
        · exact (hzb ht).elim
        · exact hx
      have hbz : b < z.2 := lt_of_le_of_ne (obstacle_boundary_subset D hbc hz).2.1
        (Ne.symm hzb)
      obtain ⟨r₀, hr₀, hnearψ⟩ := Metric.continuousWithinAt_iff.mp (hψ z hzC) ε hε
      let r := min (r₀ / 2) (min ((z.2 - b) / 2) ((c - z.2) / 2))
      have hr : 0 < r := lt_min (half_pos hr₀)
        (lt_min (half_pos (sub_pos.mpr hbz)) (half_pos (sub_pos.mpr hzc)))
      have hr₀' : r < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
      let a := z.2 - r
      let d := z.2 + r
      have hba : b ≤ a := by
        have h := (min_le_right (r₀ / 2) _).trans (min_le_left ((z.2 - b) / 2) ((c - z.2) / 2))
        dsimp [a]
        linarith only [h, hbz]
      have hdc : d ≤ c := by
        have h := (min_le_right (r₀ / 2) _).trans (min_le_right ((z.2 - b) / 2) ((c - z.2) / 2))
        dsimp [d]
        linarith only [h, hzc]
      have haz : a < z.2 := sub_lt_self _ hr
      have hzd : z.2 < d := lt_add_of_pos_right _ hr
      have had := haz.trans hzd
      obtain ⟨E, hEr, hED⟩ := kks_fitted_near F z.1 r hr
      have hE := kks_fitted_open E
      have hzE : z.1 ∈ frontier E.base := by
        rw [hE.frontier_eq]
        refine ⟨?_, ?_⟩
        · rw [mem_closure_iff_nhds]
          intro V hV
          obtain ⟨y, ⟨hyV, hyED⟩, hyD⟩ :=
            mem_closure_iff_nhds.mp (frontier_subset_closure hzs) _
              (inter_mem hV hED)
          exact ⟨y, hyV, hyED.mpr hyD⟩
        · exact fun hzE => ((hD.frontier_eq ▸ hzs) : z.1 ∈ closure D \ D).2
            ((mem_of_mem_nhds hED).mp hzE)
      obtain ⟨ρ, hρ, hρED⟩ := Metric.mem_nhds_iff.mp hED
      let δ := min ρ r
      have hδ := lt_min hρ hr
      let k := ψ z + ε
      let N := max M k
      let gFun (y : BoundedLimitPoint n) := k + (N - k) * min 1 (dist y z / δ)
      have hgC : Continuous gFun :=
        continuous_const.add (continuous_const.mul
          (continuous_const.min ((continuous_id.dist continuous_const).div_const δ)))
      have hkg (y : BoundedLimitPoint n) : k ≤ gFun y := by
        have h0 : 0 ≤ min 1 (dist y z / δ) :=
          le_min zero_le_one (div_nonneg dist_nonneg hδ.le)
        exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (le_max_right M k)) h0)
      have hgM (y : BoundedLimitPoint n) (hy : δ ≤ dist y z) : M ≤ gFun y := by
        have heq : gFun y = N := by
          have hratio : 1 ≤ dist y z / δ := (le_div_iff₀ hδ).mpr (by rwa [one_mul])
          simp only [gFun, min_eq_left hratio, mul_one, add_sub_cancel]
        exact heq.symm ▸ le_max_left M k
      obtain ⟨H, hHc, hH, hHg⟩ := exists_continuous_fitted_dirichlet hn p ν Λ A E a d had
        ⟨fun y => gFun y, hgC.comp continuous_subtype_val⟩
      have hHdata (y : BoundedLimitPoint n) (hy : y ∈ parabolicBoundary E.base a d) : H y = gFun y :=
        hHg ⟨y, hy⟩
      have hkH := continuous_weak_cylinder_order hn p ν Λ A E a d had H (fun _ => k)
        hHc continuousOn_const (by
          obtain ⟨G, hG⟩ := hH
          exact ⟨G, hG.to_super_and_sub.1⟩)
        (kks_weak_subsolution_const (ν := ν) (Λ := Λ) (hE.prod isOpen_Ioo) k)
        (fun y hy => (hHdata y hy).symm ▸ hkg y)
      have hHψ (y : BoundedLimitPoint n) (hy : y ∈ closure E.base ×ˢ Icc a d) (hyD : y.1 ∈ D) :
          ψ y ≤ H y := by
        have hyC : y ∈ closure U := (obstacle_cylinder_closure D hbc).symm ▸
          ⟨subset_closure hyD, hba.trans hy.2.1, hy.2.2.trans hdc⟩
        have hyt : dist y.2 z.2 ≤ r := by
          rw [Real.dist_eq, abs_le]
          exact ⟨by linarith only [show z.2 - r ≤ y.2 from hy.2.1],
            by linarith only [show y.2 ≤ z.2 + r from hy.2.2]⟩
        have hyz : dist y z < r₀ := by
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨(hEr hy.1).trans_lt hr₀', hyt.trans_lt hr₀'⟩
        have hsmall := (abs_lt.mp (by simpa only [Real.dist_eq] using hnearψ hyC hyz)).2
        exact (show ψ y ≤ k by dsimp [k]; linarith only [hsmall]).trans
          (hkH y ((obstacle_cylinder_closure E.base had).symm ▸ hy))
      have hHb (j : ℕ) (y : BoundedLimitPoint n) (hy : y ∈ parabolicBoundary E.base a d)
          (hyD : y.1 ∈ D) : w j y ≤ H y := by
        have hyt := (obstacle_boundary_subset E.base had hy).2
        have hyfar : δ ≤ dist y z := by
          rw [Prod.dist_eq]
          rcases hy with ⟨_, ht⟩ | ⟨hx, _⟩
          · refine (min_le_right _ _).trans (le_max_of_le_right ?_)
            rw [show y.2 = a from ht, Real.dist_eq, show a - z.2 = -r by dsimp [a]; ring,
              abs_neg, abs_of_pos hr]
          · refine (min_le_left _ _).trans (le_max_of_le_left ?_)
            by_contra! hclose
            exact ((hE.frontier_eq ▸ hx) : y.1 ∈ closure E.base \ E.base).2
              ((hρED hclose).mpr hyD)
        rw [hHdata y hy]
        exact (hwM j y ⟨subset_closure hyD, hba.trans hyt.1, hyt.2.trans hdc⟩).trans
          (hgM y hyfar)
      have hzB : z ∈ parabolicBoundary E.base a d := Or.inr ⟨hzE, haz.le, hzd.le⟩
      refine use_barrier hE had hdc H hHc (by
        obtain ⟨G, hG⟩ := hH
        exact ⟨G, hG.to_super_and_sub.1⟩) hHψ hHb
        ((obstacle_cylinder_closure E.base had).symm ▸ obstacle_boundary_subset E.base had hzB)
        ?_ ?_
      · rw [hHdata z hzB]
        simpa [gFun, k] using hεm
      · have hx : ∀ᶠ y : BoundedLimitPoint n in 𝓝 z, y.1 ∈ E.base ↔ y.1 ∈ D :=
          continuous_fst.continuousAt.eventually hED
        have ht : ∀ᶠ y : BoundedLimitPoint n in 𝓝 z, y.2 ∈ Ioo a d :=
          continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds ⟨haz, hzd⟩)
        filter_upwards [hx.filter_mono nhdsWithin_le_nhds, ht.filter_mono nhdsWithin_le_nhds,
          self_mem_nhdsWithin] with y hx ht hy
        exact ⟨hx.mpr hy.1, ht⟩
/-- A common-top obstacle construction past the terminal time attains the
original parabolic data and solves the homogeneous equation off contact. -/
theorem lower_obstacle_kks_boundary_attainment {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (F : FittedBoxes n) (hF : 0 < F.count) (b c : ℝ) (hbc : b < c)
    (ψ : Space n × ℝ → ℝ) (hψ : ContinuousOn ψ (closure (spaceTimeCylinder F.base b c))) :
    ∃ (c' : ℝ) (ψ' u : Space n × ℝ → ℝ), c < c' ∧
      ContinuousOn ψ' (closure (spaceTimeCylinder F.base b c')) ∧
      EqOn ψ' ψ (closure (spaceTimeCylinder F.base b c)) ∧
      (∃ (B : ℕ → CommonTopBox F.base b c') (h w : ℕ → Space n × ℝ → ℝ),
        (w 0 = ψ' ∧ RecurrentBoxSchedule B ∧
          (∀ j, ContinuousOn (w j) (closure (spaceTimeCylinder F.base b c'))) ∧
          (∀ j, let Q := comparisonBox (B j).lo (B j).hi (B j).bottom c'
                ContinuousOn (h j) (closure Q) ∧
                PParabolic.Coefficient.IsWeakSolution p A Q (h j) ∧
                EqOn (h j) (w j) (comparisonBoundary (B j).lo (B j).hi (B j).bottom c') ∧
                w (j + 1) = parabolicModification
                  (spatialBox (B j).lo (B j).hi ×ˢ Ioc (B j).bottom c')
                  (w j) (fun z => max (w j z) (h j z))) ∧
          (∃ M : ℝ, ∀ j z, z ∈ spaceTimeCylinder F.base b c' → |w j z| ≤ M) ∧
          (∀ z ∈ spaceTimeCylinder F.base b c',
            Monotone (fun j => w j z) ∧ Tendsto (fun j => w j z) atTop (𝓝 (u z))))) ∧
      ContinuousOn u (closure (spaceTimeCylinder F.base b c)) ∧
      PParabolic.Coefficient.IsWeakSupersolution p A (spaceTimeCylinder F.base b c) u ∧
      (∀ z ∈ spaceTimeCylinder F.base b c, ψ z ≤ u z) ∧
      EqOn u ψ (parabolicBoundary F.base b c) ∧
      PParabolic.Coefficient.IsWeakSolution p A
        (spaceTimeCylinder F.base b c ∩ {z | ψ z < u z}) u := by
  classical
  let c' := c + 1
  have hcc' : c < c' := lt_add_of_pos_right _ zero_lt_one
  have hbc' := hbc.trans hcc'
  let D := F.base
  let U := spaceTimeCylinder D b c
  let U' := spaceTimeCylinder D b c'
  have hD := kks_fitted_open F
  have hU : IsOpen U := hD.prod isOpen_Ioo
  have hU' : IsOpen U' := hD.prod isOpen_Ioo
  have hUU' : U ⊆ U' := prod_mono subset_rfl (Ioo_subset_Ioo_right hcc'.le)
  let r (z : BoundedLimitPoint n) : BoundedLimitPoint n := (z.1, min z.2 c)
  let ψ' := ψ ∘ r
  have hr : Continuous r := continuous_fst.prodMk (continuous_snd.min continuous_const)
  have hψ' : ContinuousOn ψ' (closure U') := by
    refine hψ.comp hr.continuousOn ?_
    rw [obstacle_cylinder_closure D hbc', obstacle_cylinder_closure D hbc]
    exact fun z hz => ⟨hz.1, le_min hz.2.1 hbc.le, min_le_right _ _⟩
  have hψeq : EqOn ψ' ψ (closure U) := by
    intro z hz
    have hz' := (obstacle_cylinder_closure D hbc ▸ hz)
    change ψ (z.1, min z.2 c) = ψ z
    rw [min_eq_left hz'.2.2]
  obtain ⟨v, ⟨B, h, w, hseed, hB, hw, hstep, ⟨M, hM⟩, hlim⟩, _, hvS, hψv, hvc, hvW⟩ :=
    lower_obstacle_kks_interior_limit hn p ν Λ A F hF b c' hbc' ψ' hψ'
  have htrace := kks_limit_boundary hn p ν Λ A F hbc' ψ' v hψ' B h w hseed hw hstep
    M hM (fun z hz => (hlim z hz).2) hψv
  let u := U'.piecewise v ψ'
  have huv : EqOn u v U' := fun z hz => piecewise_eq_of_mem _ _ _ hz
  have huψ : EqOn u ψ' U'ᶜ := fun z hz => piecewise_eq_of_notMem _ _ _ hz
  have huc' : ContinuousOn u U' := hvc.congr huv
  have huc : ContinuousOn u (closure U) := by
    intro z hz
    by_cases hzU' : z ∈ U'
    · exact Tendsto.mono_left (huc' z hzU')
        (nhdsWithin_le_of_mem (mem_nhdsWithin_of_mem_nhds (hU'.mem_nhds hzU')))
    · have hzC := obstacle_cylinder_closure D hbc ▸ hz
      have hzBc : z ∈ parabolicBoundary D b c' := by
        by_cases hzb : z.2 = b
        · exact Or.inl ⟨hzC.1, hzb⟩
        · have hzD : z.1 ∉ D := fun h =>
            hzU' ⟨h, lt_of_le_of_ne hzC.2.1 (Ne.symm hzb), hzC.2.2.trans_lt hcc'⟩
          exact Or.inr ⟨hD.frontier_eq.symm ▸ ⟨hzC.1, hzD⟩,
            Icc_subset_Icc_right hcc'.le hzC.2⟩
      have hleft : ContinuousWithinAt u U' z := by
        change Tendsto u (𝓝[U'] z) (𝓝 (u z))
        rw [huψ hzU']
        exact (htrace z hzBc (hzC.2.2.trans_lt hcc')).congr'
          (mem_of_superset self_mem_nhdsWithin fun y hy => (huv hy).symm)
      have hright : ContinuousWithinAt u (closure U \ U') z :=
        (hψ' z (closure_mono hUU' hz)).congr_mono
          (fun y hy => huψ hy.2) (fun _ hy => closure_mono hUU' hy.1) (huψ hzU')
      exact (hleft.union hright).mono (by
        intro y hy
        by_cases hyU' : y ∈ U'
        · exact Or.inl hyU'
        · exact Or.inr ⟨hy, hyU'⟩)
  have huS : PParabolic.Coefficient.IsWeakSupersolution p A U u := by
    obtain ⟨G, hG⟩ := hvS.restrict hU hUU'
    have hae : v =ᵐ[volume.restrict U] u :=
      (ae_restrict_mem hU.measurableSet).mono fun _ hz => (huv (hUU' hz)).symm
    have hraw := Equation.LocalEnergy.Weak.raw_energy_congr_ae_open hG.1.rawEnergy hae
    refine ⟨G, WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hU hraw MemLp.zero, fun φ hφ => ?_⟩
    refine (hG.2 φ hφ).trans_eq (integral_congr_ae ?_)
    filter_upwards [hae] with z hz
    simp only [weakIntegrand, hz]
  have huW : PParabolic.Coefficient.IsWeakSolution p A (U ∩ {z | ψ z < u z}) u := by
    let V := U ∩ {z | ψ z < u z}
    have hdiff := (huc'.mono hUU').sub (hψ.mono subset_closure)
    have hVe : V = U ∩ (fun z => u z - ψ z) ⁻¹' Ioi 0 := by
      ext z
      simp only [V, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ioi, sub_pos]
    have hV : IsOpen V := hVe ▸ hdiff.isOpen_inter_preimage hU isOpen_Ioi
    have hVV' : V ⊆ U' ∩ {z | ψ' z < v z} := by
      intro z hz
      have hzU' := hUU' hz.1
      refine ⟨hzU', ?_⟩
      simpa only [mem_ofPred_eq, hψeq (subset_closure hz.1), huv hzU'] using hz.2
    obtain ⟨G, hG⟩ := hvW.restrict hV hVV'
    have hae : v =ᵐ[volume.restrict V] u :=
      (ae_restrict_mem hV.measurableSet).mono fun _ hz => (huv (hVV' hz).1).symm
    have hraw := Equation.LocalEnergy.Weak.raw_energy_congr_ae_open hG.1.rawEnergy hae
    refine ⟨G, WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hV hraw MemLp.zero, fun φ => ?_⟩
    refine (integral_congr_ae ?_).trans (hG.2 φ)
    filter_upwards [hae] with z hz
    simp only [weakIntegrand, hz]
  refine ⟨c', ψ', u, hcc', hψ', hψeq, ⟨B, h, w, hseed, hB, hw, hstep, ⟨M, hM⟩, ?_⟩,
    huc, huS, ?_, ?_, huW⟩
  · intro z hz
    rw [huv hz]
    exact hlim z hz
  · intro z hz
    rw [← hψeq (subset_closure hz), huv (hUU' hz)]
    exact hψv z (hUU' hz)
  · intro z hz
    have hzU' : z ∉ U' := by
      rintro hz'
      rcases hz with ⟨_, ht⟩ | ⟨hx, _⟩
      · exact hz'.2.1.ne (Eq.symm ht)
      · exact ((hD.frontier_eq ▸ hx) : z.1 ∈ closure D \ D).2 hz'.1
    exact (huψ hzU').trans (hψeq ((obstacle_cylinder_closure D hbc).symm ▸
      obstacle_boundary_subset D hbc hz))

/-- The KKS lower obstacle solution on the closed fitted cylinder. -/
theorem continuous_lower_obstacle_kks_route {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (F : FittedBoxes n) (b c : ℝ) (hbc : b < c)
    (ψ : Space n × ℝ → ℝ) (hψ : ContinuousOn ψ (closure (spaceTimeCylinder F.base b c))) :
    ∃ u : Space n × ℝ → ℝ, ContinuousOn u (closure (spaceTimeCylinder F.base b c)) ∧
      PParabolic.Coefficient.IsWeakSupersolution p A (spaceTimeCylinder F.base b c) u ∧
      (∀ z ∈ spaceTimeCylinder F.base b c, ψ z ≤ u z) ∧
      EqOn u ψ (parabolicBoundary F.base b c) ∧
      PParabolic.Coefficient.IsWeakSolution p A
        (spaceTimeCylinder F.base b c ∩ {z | ψ z < u z}) u := by
  by_cases hF : 0 < F.count
  · obtain ⟨_, _, u, _, _, _, _, hu⟩ :=
      lower_obstacle_kks_boundary_attainment hn p ν Λ A F hF b c hbc ψ hψ
    exact ⟨u, hu⟩
  · have hbase : F.base = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨j, _⟩ := mem_iUnion.mp hx
      exact (Nat.not_lt_zero (n := j.val)) (Nat.eq_zero_of_not_pos hF ▸ j.isLt)
    rw [hbase]
    simp only [spaceTimeCylinder, empty_prod, closure_empty, empty_inter, parabolicBoundary,
      frontier_empty, union_empty]
    have hsuper := PParabolic.Coefficient.Internal.weakSupersolution_const (p := p) (ν := ν) (Λ := Λ) (A := A)
      (isOpen_empty : IsOpen (∅ : Set (Space n × ℝ))) 0
    refine ⟨fun _ => 0, continuousOn_const, hsuper, fun _ hz => hz.elim, fun _ hz => hz.elim, ?_⟩
    obtain ⟨G, hG⟩ := hsuper
    exact ⟨G, hG.1, fun _ => by simp only [setIntegral_empty]⟩

/-- A continuous lower obstacle solution with the prescribed parabolic boundary trace. -/
theorem exists_continuous_lower_obstacle {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (F : FittedBoxes n) (b c : ℝ) (hbc : b < c)
    (ψ : (Space n × ℝ → ℝ)) (hψ : ContinuousOn ψ (closure (spaceTimeCylinder F.base b c))) :
    ∃ u : (Space n × ℝ → ℝ), ContinuousOn u (closure (spaceTimeCylinder F.base b c)) ∧
      PParabolic.Coefficient.IsWeakSupersolution p A (spaceTimeCylinder F.base b c) u ∧
      (∀ z ∈ (spaceTimeCylinder F.base b c), ψ z ≤ u z) ∧
      EqOn u ψ (parabolicBoundary F.base b c) ∧
      PParabolic.Coefficient.IsWeakSolution p A
        ((spaceTimeCylinder F.base b c) ∩ {z | ψ z < u z}) u :=
  continuous_lower_obstacle_kks_route hn p ν Λ A F b c hbc ψ hψ

/-- A continuous upper obstacle solution with the prescribed parabolic boundary trace. -/
theorem exists_continuous_upper_obstacle {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (F : FittedBoxes n) (b c : ℝ) (hbc : b < c)
    (ψ : (Space n × ℝ → ℝ)) (hψ : ContinuousOn ψ (closure (spaceTimeCylinder F.base b c))) :
    ∃ u : (Space n × ℝ → ℝ), ContinuousOn u (closure (spaceTimeCylinder F.base b c)) ∧
      PParabolic.Coefficient.IsWeakSubsolution p A (spaceTimeCylinder F.base b c) u ∧
      (∀ z ∈ (spaceTimeCylinder F.base b c), u z ≤ ψ z) ∧
      EqOn u ψ (parabolicBoundary F.base b c) ∧
      PParabolic.Coefficient.IsWeakSolution p A
        ((spaceTimeCylinder F.base b c) ∩ {z | u z < ψ z}) u := by
  obtain ⟨w, hwc, hws, horder, htrace, hsol⟩ :=
    exists_continuous_lower_obstacle hn p ν Λ A F b c hbc (-ψ) hψ.neg
  refine ⟨-w, hwc.neg, ?_, ?_, ?_, ?_⟩
  · simpa only [neg_zero] using hws.neg (ν := ν) (Λ := Λ)
  · intro z hz
    simpa only [Pi.neg_apply, neg_neg] using neg_le_neg (horder z hz)
  · intro z hz
    simpa only [Pi.neg_apply, neg_neg] using congrArg (fun r : ℝ => -r) (htrace hz)
  · have hstrict : {z | (-ψ) z < w z} = {z | (-w) z < ψ z} := by
      ext z
      change -ψ z < w z ↔ -w z < ψ z
      exact ⟨fun h => by simpa only [neg_neg] using neg_lt_neg h,
        fun h => by simpa only [neg_neg] using neg_lt_neg h⟩
    rw [← hstrict]
    simpa only [neg_zero] using hsol.neg (ν := ν) (Λ := Λ)

set_option linter.unusedVariables false in
/-- The upper obstacle construction supplies an ordered initial Schwarz subsolution. -/
theorem exists_schwarz_seed {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (F : FittedBoxes n) (b c : ℝ) (hbc : b < c) (Θ : PerronDomain n)
    (hc : closure (spaceTimeCylinder F.base b c) ⊆ Θ.carrier)
    (u : Space n × ℝ → EReal) (h : (Space n × ℝ → ℝ))
    (hu : PParabolic.Coefficient.IsSuperparabolic p A Θ.carrier u)
    (hbu : BoundedCompetitor Θ.carrier u)
    (hh : ContinuousOn h (closure (spaceTimeCylinder F.base b c)))
    (hsol : PParabolic.Coefficient.IsWeakSolution p A (spaceTimeCylinder F.base b c) h)
    (hb : ∀ z ∈ (parabolicBoundary F.base b c), (h z : EReal) ≤ u z) (δ : ℝ) (hδ : 0 < δ) :
    ∃ v₀ : (Space n × ℝ → ℝ), ContinuousOn v₀ (closure (spaceTimeCylinder F.base b c)) ∧
      PParabolic.Coefficient.IsWeakSubsolution p A (spaceTimeCylinder F.base b c) v₀ ∧
      (∀ z ∈ (closure (spaceTimeCylinder F.base b c)), (v₀ z : EReal) ≤ u z) ∧
      ∀ z ∈ (parabolicBoundary F.base b c), h z - δ ≤ v₀ z := by
  let K := closure (spaceTimeCylinder F.base b c)
  let B := parabolicBoundary F.base b c
  let bad : Set (Space n × ℝ) := {z ∈ K | u z ≤ ((h z - δ : ℝ) : EReal)}
  have hK : IsClosed K := isClosed_closure
  have hB : IsClosed B :=
    (isClosed_closure.prod isClosed_singleton).union (isClosed_frontier.prod isClosed_Icc)
  have hepi : IsClosed {q : (Space n × ℝ) × EReal | q.1 ∈ K ∧ u q.1 ≤ q.2} :=
    (lowerSemicontinuousOn_iff_isClosed_epigraph hK).mp (hu.2.1.mono hc)
  have hshift : ContinuousOn (fun z => h z - δ) K := hh.sub continuousOn_const
  have hgraph : ContinuousOn (fun z => (z, ((h z - δ : ℝ) : EReal))) K :=
    continuousOn_id.prodMk (continuous_coe_real_ereal.comp_continuousOn hshift)
  have hbad : IsClosed bad := by
    convert hgraph.preimage_isClosed_of_isClosed hK hepi using 1
    ext z
    change (z ∈ K ∧ u z ≤ ((h z - δ : ℝ) : EReal)) ↔
      z ∈ K ∧ z ∈ K ∧ u z ≤ ((h z - δ : ℝ) : EReal)
    simp only [← and_assoc, and_self]
  have hdisj : Disjoint bad B := by
    refine disjoint_left.mpr fun z hzbad hzB => ?_
    have hgap : ((h z - δ : ℝ) : EReal) < (h z : EReal) :=
      EReal.coe_lt_coe_iff.mpr (sub_lt_self _ hδ)
    exact (hgap.trans_le (hb z hzB)).not_ge hzbad.2
  obtain ⟨g, hg₀, hg₁, hg⟩ := exists_continuous_zero_one_of_isClosed hbad hB hdisj
  obtain ⟨M, hM⟩ := hbu
  let ψ : Space n × ℝ → ℝ := fun z => -M + (max (-M) (h z - δ) - (-M)) * g z
  have hmax : ContinuousOn (fun z => max (-M) (h z - δ)) K :=
    continuous_max.comp_continuousOn (continuousOn_const.prodMk hshift)
  have hψ : ContinuousOn ψ K :=
    continuousOn_const.add ((hmax.sub continuousOn_const).mul g.continuous.continuousOn)
  have hψu : ∀ z ∈ K, (ψ z : EReal) ≤ u z := by
    intro z hz
    have hlow : ((-M : ℝ) : EReal) ≤ u z := (hM z (hc hz)).1
    by_cases hzbad : z ∈ bad
    · have hzero : g z = 0 := hg₀ hzbad
      simpa only [ψ, hzero, mul_zero, add_zero] using hlow
    · have hhigh : ((h z - δ : ℝ) : EReal) ≤ u z :=
        (lt_of_not_ge (fun hle => hzbad ⟨hz, hle⟩)).le
      have hcap : ((max (-M) (h z - δ) : ℝ) : EReal) ≤ u z := by
        rcases le_total (-M) (h z - δ) with hle | hle
        · simpa only [max_eq_right hle] using hhigh
        · simpa only [max_eq_left hle] using hlow
      apply (EReal.coe_le_coe ?_).trans hcap
      calc
        ψ z ≤ -M + (max (-M) (h z - δ) - (-M)) :=
          add_le_add_right (mul_le_of_le_one_right (sub_nonneg.mpr (le_max_left _ _)) (hg z).2) _
        _ = max (-M) (h z - δ) := by ring
  obtain ⟨v₀, hv₀, hsub, hle, htrace, _⟩ :=
    exists_continuous_upper_obstacle hn p ν Λ A F b c hbc ψ hψ
  refine ⟨v₀, hv₀, hsub, fun z hz => (EReal.coe_le_coe (le_on_closure hle hv₀ hψ hz)).trans
    (hψu z hz), fun z hz => ?_⟩
  have hone : g z = 1 := hg₁ hz
  calc
    h z - δ ≤ max (-M) (h z - δ) := le_max_right _ _
    _ = ψ z := by
      simp only [ψ, hone, mul_one]
      ring
    _ = v₀ z := (htrace hz).symm

-- Recurrence is part of the orbit hypotheses and is used at the limit step.
set_option linter.unusedVariables false in
/-- Schwarz replacements increase, stay below the superparabolic competitor before
the terminal time, and retain the seed's parabolic boundary values. -/
theorem schwarz_iterates_order {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (F : FittedBoxes n) (b c : ℝ) (hbc : b < c) (Θ : PerronDomain n)
    (hc : closure (spaceTimeCylinder F.base b c) ⊆ Θ.carrier)
    (v : ℕ → (Space n × ℝ → ℝ)) (ι : ℕ → Fin F.count) (h : ℕ → (Space n × ℝ → ℝ))
    (hcovers : ∀ i : Fin F.count, ∀ j : ℕ, ∃ k ≥ j, ι k = i)
    (hh : ∀ j, ContinuousOn (h j) (closure (comparisonBox (F.lo (ι j)) (F.hi (ι j)) b c)) ∧
      PParabolic.Coefficient.IsWeakSolution p A (comparisonBox (F.lo (ι j)) (F.hi (ι j)) b c) (h j) ∧
      EqOn (h j) (v j) (comparisonBoundary (F.lo (ι j)) (F.hi (ι j)) b c))
    (hstep : ∀ j, v (j+1) = parabolicModification
      (spatialBox (F.lo (ι j)) (F.hi (ι j)) ×ˢ Ioc b c) (v j) (h j))
    (u : Space n × ℝ → EReal) (hu : PParabolic.Coefficient.IsSuperparabolic p A Θ.carrier u)
    (hv₀ : ContinuousOn (v 0) (closure (spaceTimeCylinder F.base b c)))
    (hw₀ : PParabolic.Coefficient.IsWeakSubsolution p A (spaceTimeCylinder F.base b c) (v 0))
    (hv₀u : ∀ z ∈ (closure (spaceTimeCylinder F.base b c)), (v 0 z : EReal) ≤ u z) :
    (∀ z ∈ (spaceTimeCylinder F.base b c), Monotone (fun j => v j z) ∧
      ∀ j, (v j z : EReal) ≤ u z) ∧
    ∀ j, EqOn (v j) (v 0) (parabolicBoundary F.base b c) := by
  let U := spaceTimeCylinder F.base b c
  let B := parabolicBoundary F.base b c
  have hmodify (j : ℕ) (hv : ContinuousOn (v j) (closure U))
      (hw : PParabolic.Coefficient.IsWeakSubsolution p A U (v j)) :
      ContinuousOn (v (j + 1)) (closure U) ∧
        PParabolic.Coefficient.IsWeakSubsolution p A U (v (j + 1)) ∧
        (∀ z ∈ U, v j z ≤ v (j + 1) z) ∧ EqOn (v (j + 1)) (v j) B := by
    rw [hstep j]
    exact schwarz_single_modification hn p ν Λ A F b c hbc (v j) (h j) hv hw (ι j)
      (hh j).1 (hh j).2.1 (hh j).2.2
  have hvalid (j : ℕ) :
      ContinuousOn (v j) (closure U) ∧ PParabolic.Coefficient.IsWeakSubsolution p A U (v j) := by
    induction j with
    | zero => exact ⟨hv₀, hw₀⟩
    | succ j ih =>
      obtain ⟨hv, hw, _, _⟩ := hmodify j ih.1 ih.2
      exact ⟨hv, hw⟩
  have hbound (j : ℕ) : ∀ z ∈ closure U, z.2 < c → (v j z : EReal) ≤ u z := by
    induction j with
    | zero => exact fun z hz _ => hv₀u z hz
    | succ j ih =>
      intro z hz hzc
      let S := spatialBox (F.lo (ι j)) (F.hi (ι j))
      let Q (t : ℝ) := comparisonBox (F.lo (ι j)) (F.hi (ι j)) b t
      let P := S ×ˢ Ioc b c
      rw [hstep j]
      change (parabolicModification P (v j) (h j) z : EReal) ≤ u z
      by_cases hzP : z ∈ P
      · simp only [parabolicModification, Set.piecewise, if_pos hzP]
        obtain ⟨t, hzt, htc⟩ := exists_between hzc
        have hbt : b < t := hzP.2.1.trans hzt
        have hQt : Q t ⊆ Q c := fun _ hy => ⟨hy.1, Ioo_subset_Ioo_right htc.le hy.2⟩
        have hSU : S ⊆ F.base := subset_iUnion (fun i => spatialBox (F.lo i) (F.hi i)) (ι j)
        have hQU : Q c ⊆ U := fun _ hy => ⟨hSU hy.1, hy.2⟩
        have hclU : closure (Q t) ⊆ closure U := closure_mono (hQt.trans hQU)
        have hS : IsOpen S := Equation.Internal.Comparison.spatialBox_isOpen _ _
        have hcont : ContinuousOn (h j) (closure (Q t)) := (hh j).1.mono (closure_mono hQt)
        have hsol := (hh j).2.1.restrict (hS.prod isOpen_Ioo) hQt
        refine hu.2.2.2.2 _ _ b t (F.strict (ι j)) hbt (hclU.trans hc) (h j) hcont
          ⟨hcont.mono subset_closure, hsol⟩
          (fun y hy => ?_) z ⟨hzP.1, hzP.2.1, hzt⟩
        have hybd : y ∈ comparisonBoundary (F.lo (ι j)) (F.hi (ι j)) b c := by
          rw [comparisonBoundary_eq_parabolicBoundary] at hy ⊢
          rcases hy with hy | hy
          · exact Or.inl hy
          · exact Or.inr ⟨hy.1, Icc_subset_Icc_right htc.le hy.2⟩
        have hycl : y ∈ closure (Q t) :=
          Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box _ _ _ _ hbt hy
        have hyt : y.2 ≤ t := by
          rw [show closure (Q t) = closure S ×ˢ Icc b t from
            Equation.Internal.Comparison.comparisonBox_closure _ _ hbt] at hycl
          exact hycl.2.2
        rw [(hh j).2.2 hybd]
        exact ih y (hclU hycl) (hyt.trans_lt htc)
      · simpa only [parabolicModification, Set.piecewise, if_neg hzP] using ih z hz hzc
  constructor
  · intro z hz
    refine ⟨monotone_nat_of_le_succ (fun j => ?_), fun j => hbound j z (subset_closure hz) hz.2.2⟩
    exact (hmodify j (hvalid j).1 (hvalid j).2).2.2.1 z hz
  · intro j
    induction j with
    | zero => exact fun _ _ => rfl
    | succ j ih => exact (hmodify j (hvalid j).1 (hvalid j).2).2.2.2.trans ih

/-- The ordered Schwarz iterates converge locally uniformly to a weak solution
that attains the seed's parabolic boundary data before the terminal time. -/
theorem schwarz_homogeneous_limit {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (F : FittedBoxes n) (b c : ℝ) (hbc : b < c)
    (v : ℕ → Space n × ℝ → ℝ) (ι : ℕ → Fin F.count) (h : ℕ → Space n × ℝ → ℝ)
    (hcovers : ∀ i : Fin F.count, ∀ j : ℕ, ∃ k ≥ j, ι k = i)
    (hh : ∀ j, ContinuousOn (h j) (closure (comparisonBox (F.lo (ι j)) (F.hi (ι j)) b c)) ∧
      PParabolic.Coefficient.IsWeakSolution p A (comparisonBox (F.lo (ι j)) (F.hi (ι j)) b c) (h j) ∧
      EqOn (h j) (v j) (comparisonBoundary (F.lo (ι j)) (F.hi (ι j)) b c))
    (hstep : ∀ j, v (j+1) = parabolicModification
      (spatialBox (F.lo (ι j)) (F.hi (ι j)) ×ˢ Ioc b c) (v j) (h j))
    (hbound : ∃ M : ℝ, ∀ j z, z ∈ spaceTimeCylinder F.base b c → |v j z| ≤ M)
    (hmono : ∀ z ∈ spaceTimeCylinder F.base b c, Monotone (fun j => v j z))
    (hdata : ∀ j, EqOn (v j) (v 0) (parabolicBoundary F.base b c))
    (hv₀ : ContinuousOn (v 0) (closure (spaceTimeCylinder F.base b c)))
    (hw₀ : PParabolic.Coefficient.IsWeakSubsolution p A (spaceTimeCylinder F.base b c) (v 0)) :
    ∃ w : Space n × ℝ → ℝ, TendstoLocallyUniformlyOn v w atTop (spaceTimeCylinder F.base b c) ∧
      ContinuousOn w (spaceTimeCylinder F.base b c) ∧
      PParabolic.Coefficient.IsWeakSolution p A (spaceTimeCylinder F.base b c) w ∧
      ∀ z ∈ parabolicBoundary F.base b c, z.2 < c →
        Tendsto w (𝓝[spaceTimeCylinder F.base b c] z) (𝓝 (v 0 z)) :=
  kkp_schwarz_alternating_limit hn p ν Λ A F b c hbc v ι h hcovers hh hstep
    hbound hmono hdata hv₀ hw₀

end PParabolic.Coefficient.Internal
