/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Source
public import PParabolic.Coefficient.Wiener.SourceObjects
public import PParabolic.Regularity.Coefficient.Harnack.Tests
public import PParabolic.Regularity.Continuity.ZeroSetPoincareOnCube
public import PParabolic.Coefficient.Comparison.StoppedCylinders

public import PParabolic.Coefficient.Wiener.Interior
import PParabolic.Coefficient.Penalty.Basic
import PParabolic.Analysis.ZeroDistributionalDerivative
import PParabolic.Equation.Weak.Testing.TestDerivatives

/-!
# Singular receiving estimates for measurable coefficients

This module proves the DGV integral Harnack inequality, local upper estimate, and expansion of
positivity in the singular range. It combines them to obtain a lower bound on the receiving band
from an initial mass bound.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff InnerProductSpace

namespace PParabolic.Coefficient.Internal

open FunctionSpaces (spatialMeasure)

open Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure testTimeDerivative testSpatialGradient)
open Equation.Internal.LocalEnergy.Weak (exists_joint_finite_smooth_partition
  exists_point_interior_cylinder)
open Equation.Internal.LocalEnergy.Weak.Renormalized (nonlinearGradient memLp_testSpatialGradient_C1)

/-- The regularized positive sign test on a cylinder, adapted from the deficit test in
`PParabolic.Regularity.Coefficient.Harnack.Plateau`. -/
private theorem integral_positive_part_nonpos {n : ℕ} {p : Exponent}
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {a c e : ℝ} (hae : a < e) (hec : e < c)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    (hu : PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder D a c) u G)
    (hE : HasEnergyOn p D a c u G)
    {φ : Space n × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ spaceTimeCylinder D a e) (hφ0 : ∀ z, 0 ≤ φ z) :
    (∫ z, weakIntegrand A (fun z => max (u z) 0) (fun z => if 0 < u z then G z else 0)
      φ z ∂cylinderMeasure D a e) ≤ 0 := by
  let μ := cylinderMeasure D a e
  have hμ : μ ≤ volume := by
    rw [show μ = volume.restrict (spaceTimeCylinder D a e) from Measure.prod_restrict D (Ioo a e)]
    exact Measure.restrict_le_self
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a e)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((spatialMeasure D).prod (volume.restrict (Ioo a e))))
  have hsub : μ ≤ cylinderMeasure D a c :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_right hec.le) le_rfl)
  let ε (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hepos (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have helim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let N (j : ℕ) (r : ℝ) := Real.smoothTransition (r / ε j)
  let J (j : ℕ) (r : ℝ) := ∫ t in (0 : ℝ)..r, N j t
  let F : Space n × ℝ → HilbertVec n := fun z => A z (G z)
  let dφ := testSpatialGradient φ
  let dₜφ := testTimeDerivative φ
  have hN (j : ℕ) : ContDiff ℝ 1 (N j) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.div_const _)
  have hN0 (j : ℕ) (r : ℝ) : 0 ≤ N j r := Real.smoothTransition.nonneg _
  have hN1 (j : ℕ) (r : ℝ) : N j r ≤ 1 := Real.smoothTransition.le_one _
  have hder (j : ℕ) (r : ℝ) : HasDerivAt (J j) (N j r) r :=
    intervalIntegral.integral_hasDerivAt_right
      ((hN j).continuous.intervalIntegrable _ _)
      ((hN j).continuous.stronglyMeasurableAtFilter volume (𝓝 r)) (hN j).continuous.continuousAt
  have hJ (j : ℕ) : ContDiff ℝ 1 (J j) := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun r => (hder j r).differentiableAt, ?_⟩
    rw [show deriv (J j) = N j from funext (fun r => (hder j r).deriv)]
    exact (hN j).continuous
  have hNₘ (j : ℕ) : Monotone (N j) :=
    fun r s hrs => Real.smoothTransition.monotone (div_le_div_of_nonneg_right hrs (hepos j).le)
  obtain ⟨L, hL0, hL⟩ := Analysis.exists_nonneg_bound_abs_deriv_smoothTransition
  have hNder (j : ℕ) (r : ℝ) : |deriv (N j) r| ≤ L / ε j := by
    have hdiff : Differentiable ℝ Real.smoothTransition :=
      (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp)
    have h := (hdiff (r / ε j)).hasDerivAt.comp r
      ((hasDerivAt_id r).div_const (ε j))
    change HasDerivAt (N j) (deriv Real.smoothTransition (r / ε j) * (1 / ε j)) r at h
    rw [h.deriv, abs_mul, abs_of_pos (one_div_pos.mpr (hepos j)), ← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_right (hL _) (hepos j).le
  have hUm := hE.value_memLp.mono_measure hsub
  have hGm := hE.gradient_memLp.mono_measure hsub
  have hFm := (Propagation.memLp_flux_on_cylinder p (ν := ν) (Λ := Λ) A hE.gradient_memLp).mono_measure hsub
  have hφ1 := hφ.of_le (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
  have hi := Analysis.Internal.integrable_dual_inner p hFm
    (memLp_testSpatialGradient_C1 hφ1 hcφ p.q μ)
  have hdt : MemLp dₜφ ⊤ μ :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcφ.fderiv_apply ℝ (0,1))
  let S (j : ℕ) (z : Space n × ℝ) := N j (u z) * inner ℝ (F z) (dφ z)
  let B (j : ℕ) (z : Space n × ℝ) := φ z * deriv (N j) (u z) * inner ℝ (F z) (G z)
  have hS (j : ℕ) : Integrable (S j) μ := hi.norm.mono'
    (((hN j).continuous.comp_aestronglyMeasurable hUm.aestronglyMeasurable).mul hi.1)
    (Eventually.of_forall fun z => by
      dsimp only [S]
      rw [norm_mul, Real.norm_of_nonneg (hN0 j _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hN1 j _))
  have hB (j : ℕ) : Integrable (B j) μ := by
    have hm := FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound hUm.aestronglyMeasurable hGm (hN j) (hNder j)
    have hf := Analysis.Internal.integrable_dual_inner p hFm
      ((hφ.continuous.memLp_of_hasCompactSupport hcφ : MemLp φ ⊤ μ).smul hm)
    apply hf.congr
    filter_upwards with z
    change inner ℝ (F z) (φ z • (deriv (N j) (u z) • G z)) = B j z
    rw [smul_smul, inner_smul_right]
  have hB0 (j : ℕ) : 0 ≤ ∫ z, B j z ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_mono hμ (IsPStructure.coercive (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))]
      with z hz
    exact mul_nonneg (mul_nonneg (hφ0 _) ((hNₘ j).deriv_nonneg))
      ((mul_nonneg (IsPStructure.ν_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)).le (Real.rpow_nonneg (norm_nonneg _) _)).trans (hz (G z)))
  have hsign (j : ℕ) : -(∫ z, J j (u z) * dₜφ z ∂μ) + ∫ z, S j z ∂μ ≤ 0 := by
    have h := Harnack.Internal.renormalized_sub_nonpos_of_bounded_multiplier ho hb le_rfl hae hec (ν := ν) (Λ := Λ)
      hu hE hφ1 hcφ hsφ hφ0 (hN j) (hJ j) (hder j) (hN0 j) (hN1 j) (hNder j)
    have heq : (fun z => inner ℝ (F z) (nonlinearGradient φ (N j) u G z)) = B j + S j := by
      funext z
      simp only [nonlinearGradient, inner_add_right, inner_smul_right, Pi.add_apply, B, S, dφ]
    rw [heq] at h
    change -(∫ z, J j (u z) * dₜφ z ∂μ) + (∫ z, B j z + S j z ∂μ) ≤ 0 at h
    rw [integral_add (hB j) (hS j)] at h
    linarith only [h, hB0 j]
  have hJlim (r : ℝ) : Tendsto (fun j => J j r) atTop (𝓝 (max r 0)) := by
    have hbelow : Tendsto (fun j => max r 0 - ε j) atTop (𝓝 (max r 0)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := max r 0)).sub helim
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hbelow tendsto_const_nhds
    · exact fun j => (Harnack.Internal.integral_smoothTransition_bounds (hepos j) r).2.2
    · exact fun j => (Harnack.Internal.integral_smoothTransition_bounds (hepos j) r).2.1
  have hNlim (r : ℝ) : Tendsto (fun j => N j r) atTop (𝓝 (if 0 < r then 1 else 0)) := by
    by_cases hr : 0 < r
    · rw [if_pos hr]
      apply tendsto_const_nhds.congr'
      filter_upwards [helim.eventually (gt_mem_nhds hr)] with j hj
      exact (Real.smoothTransition.one_of_one_le ((le_div_iff₀ (hepos j)).2
        (by simpa only [one_mul] using hj.le))).symm
    · rw [if_neg hr]
      exact tendsto_const_nhds.congr fun j =>
        (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (le_of_not_gt hr) (hepos j).le)).symm
  have ht := tendsto_integral_filter_of_dominated_convergence
    (fun z => ‖u z‖ * ‖dₜφ z‖)
    (Eventually.of_forall fun j => ((hJ j).continuous.comp_aestronglyMeasurable hUm.aestronglyMeasurable).mul hdt.aestronglyMeasurable)
    (Eventually.of_forall fun j => Eventually.of_forall fun z => by
      change ‖J j (u z) * dₜφ z‖ ≤ _
      have hJ0 : 0 ≤ J j (u z) := (Harnack.Internal.integral_smoothTransition_bounds (hepos j) (u z)).1
      rw [norm_mul, Real.norm_of_nonneg hJ0]
      exact mul_le_mul_of_nonneg_right
        ((Harnack.Internal.integral_smoothTransition_bounds (hepos j) (u z)).2.1.trans
          (max_le (by exact le_abs_self _) (norm_nonneg _))) (norm_nonneg _))
    ((hUm.integrable p.q_one_lt.le).norm.mul_of_top_left hdt.norm)
    (Eventually.of_forall fun z => (hJlim (u z)).mul tendsto_const_nhds)
  have hs := tendsto_integral_filter_of_dominated_convergence
    (fun z => ‖inner ℝ (F z) (dφ z)‖) (Eventually.of_forall fun j => (hS j).1)
    (Eventually.of_forall fun j => Eventually.of_forall fun z => by
      dsimp only [S]
      rw [norm_mul, Real.norm_of_nonneg (hN0 j _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hN1 j _))
    hi.norm (Eventually.of_forall fun z => (hNlim (u z)).mul tendsto_const_nhds)
  have hlimit := le_of_tendsto (ht.neg.add hs) (Eventually.of_forall hsign)
  have hIt : Integrable (fun z => -(max (u z) 0 * dₜφ z)) μ := by
    apply ((hUm.integrable p.q_one_lt.le).norm.mul_of_top_left hdt.norm).mono'
    · exact (((continuous_id.max continuous_const).comp_aestronglyMeasurable hUm.aestronglyMeasurable).mul hdt.aestronglyMeasurable).neg
    · filter_upwards with z
      simp only [norm_neg, norm_mul, Real.norm_of_nonneg (le_max_right (u z) 0)]
      exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (norm_nonneg _)) (norm_nonneg _)
  have hIs : Integrable (fun z => (if 0 < u z then 1 else 0) * inner ℝ (F z) (dφ z)) μ := by
    have hm := hUm.aestronglyMeasurable.aemeasurable
    have hmask : AEMeasurable (fun z => if 0 < u z then (1 : ℝ) else 0) μ := by
      have hs : MeasurableSet {z | 0 < hm.mk u z} :=
        measurableSet_lt measurable_const hm.measurable_mk
      refine ((measurable_const (a := (1 : ℝ))).indicator hs).aemeasurable.congr ?_
      filter_upwards [hm.ae_eq_mk] with z hz
      by_cases h : 0 < u z <;> simp [← hz, h]
    apply hi.norm.mono' (hmask.aestronglyMeasurable.mul hi.1)
    filter_upwards with z
    by_cases hz : 0 < u z <;> simp [hz]
  have heq :
      weakIntegrand A (fun z => max (u z) 0) (fun z => if 0 < u z then G z else 0) φ =ᵐ[μ]
        fun z => -(max (u z) 0 * dₜφ z) +
          (if 0 < u z then 1 else 0) * inner ℝ (F z) (dφ z) := by
    filter_upwards [ae_mono hμ (ae_flux_zero p (ν := ν) (Λ := Λ) A)] with z hz
    by_cases hh : 0 < u z <;> simp [weakIntegrand, F, dₜφ, dφ, hh, hz, neg_mul]
  rw [integral_congr_ae heq, integral_add hIt hIs, integral_neg]
  exact hlimit

private theorem weak_integrand_sum_test {n : ℕ} {ι : Type*} [Fintype ι]
    {A : StructureOperator n} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (ψ : ι → Space n × ℝ → ℝ) (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) :
    weakIntegrand A u G (∑ i, ψ i) = ∑ i, weakIntegrand A u G (ψ i) := by
  classical
  have h (s : Finset ι) :
      weakIntegrand A u G (∑ i ∈ s, ψ i) = ∑ i ∈ s, weakIntegrand A u G (ψ i) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      funext z
      exact PParabolic.Coefficient.weakIntegrand_eq_zero_of_notMem_tsupport (by simp)
    | insert i s hi ih =>
      have hs : ContDiff ℝ ∞ (∑ j ∈ s, ψ j) := by
        have heq : (∑ j ∈ s, ψ j) = fun z => ∑ j ∈ s, ψ j z := by
          funext z
          exact Finset.sum_apply z s ψ
        rw [heq]
        exact ContDiff.sum (s := s) fun j _ => hψ j
      rw [Finset.sum_insert hi, Finset.sum_insert hi, weakIntegrand_add_test (hψ i) hs, ih]
  exact h Finset.univ

/-- Localize the positive sign test to cylinders with room at the top. -/
private theorem positive_part_is_weak_subsolution_with {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    {A : StructureOperator n} [IsPStructure p ν Λ A]
    {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : PParabolic.Coefficient.IsWeakSubsolutionWith p A U u G) :
    PParabolic.Coefficient.IsWeakSubsolutionWith p A U (fun z => max (u z) 0) (fun z => if 0 < u z then G z else 0) := by
  classical
  let v : Space n × ℝ → ℝ := fun z => max (u z) 0
  let H : Space n × ℝ → HilbertVec n := fun z => if 0 < u z then G z else 0
  have hE : Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v H := by
    simpa only [v, H, Pi.neg_apply, zero_sub, neg_neg,
      neg_lt_zero] using ((hu.neg (ν := ν) (Λ := Λ)).1.rawEnergy.lower_positivePart 0)
  have hd : WeakData p A U v H 0 :=
    WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hu.1.isOpen hE MemLp.zero
  refine ⟨hd, ?_⟩
  intro φ hφ
  simp only [Pi.zero_apply, zero_mul, integral_zero]
  choose D a b hD hc hab hQ hmem using exists_point_interior_cylinder hd.isOpen
  let e (z : U) : ℝ := (z.val.2 + b z) / 2
  have hae (z : U) : a z < e z := by
    have hz := (hmem z).2
    dsimp [e]
    linarith only [hz.1, hz.2]
  have heb (z : U) : e z < b z := by
    have hz := (hmem z).2.2
    dsimp [e]
    linarith only [hz]
  let V (z : U) := spaceTimeCylinder (D z) (a z) (e z)
  have hopen (z : U) : IsOpen (V z) := (hD z).prod isOpen_Ioo
  have hroom (z : U) : spaceTimeCylinder (D z) (a z) (b z) ⊆ U :=
    (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans (hQ z)
  have hsmall (z : U) : V z ⊆ spaceTimeCylinder (D z) (a z) (b z) :=
    Set.prod_mono subset_rfl (Ioo_subset_Ioo_right (heb z).le)
  have hbounded (z : U) : Bornology.IsBounded (V z) :=
    ((hc z).prod isCompact_Icc).isBounded.subset
      (Set.prod_mono subset_closure Ioo_subset_Icc_self)
  have hcover : tsupport φ.val ⊆ ⋃ z : U, V z := by
    intro z hz
    let j : U := ⟨z, φ.property.2.2 hz⟩
    have hm := hmem j
    refine mem_iUnion.mpr ⟨j, hm.1, hm.2.1, ?_⟩
    have htop : z.2 < b j := hm.2.2
    dsimp [e, j] at *
    linarith only [htop]
  obtain ⟨s, hs⟩ := φ.property.2.1.elim_finite_subcover V hopen hcover
  let I := {z : U // z ∈ s}
  have hsI : tsupport φ.val ⊆ ⋃ i : I, V i.val := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hs hz)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hzi⟩
  obtain ⟨χ, hχ, hcχ, hsχ, hχ0, hχ1⟩ :=
    exists_joint_finite_smooth_partition φ.property.2.1
      (fun i : I => V i.val) (fun i => hopen i.val) (fun i => hbounded i.val) hsI
  let ψ : I → Space n × ℝ → ℝ := fun i z => χ i z * φ.val z
  have hψ (i : I) : ContDiff ℝ ∞ (ψ i) := (hχ i).mul φ.property.1
  have hsum : (∑ i, ψ i) = φ.val := by
    funext z
    simp only [Finset.sum_apply, ψ, ← Finset.sum_mul]
    by_cases hz : z ∈ tsupport φ.val
    · rw [hχ1 z hz, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  let Φ (i : I) : Analysis.smoothTestSubmodule (V i.val) :=
    ⟨ψ i, hψ i, (hcχ i).mul_right, tsupport_mul_subset_left.trans (hsχ i)⟩
  have hsub (i : I) : V i.val ⊆ U := (hsmall i.val).trans (hroom i.val)
  have htest (i : I) : (∫ z in U, weakIntegrand A v H (ψ i) z) ≤ 0 := by
    let j := i.val
    have hWin := hu.restrict ((hD j).prod isOpen_Ioo) (hroom j)
    have hFull := hu.1.rawEnergy.2.2 (D j) (hD j) (hc j) (a j) (b j) (hab j) (hQ j)
    have hsign := integral_positive_part_nonpos (hD j) ((hc j).isBounded.subset subset_closure)
      (hae j) (heb j) (ν := ν) (Λ := Λ) hWin hFull (hψ i) (Φ i).property.2.1
      (Φ i).property.2.2 (fun z => mul_nonneg (hχ0 i z) (hφ z))
    rw [show cylinderMeasure (D j) (a j) (e j) = volume.restrict (V j)
      from Measure.prod_restrict _ _] at hsign
    exact integral_weakIntegrand_of_subset (hsub i) (Φ i) ▸ hsign
  have hint (i : I) : Integrable (weakIntegrand A v H (ψ i)) (volume.restrict U) :=
    hd.integrableTests (smoothTestOfSubset (hsub i) (Φ i))
  change (∫ z in U, weakIntegrand A v H φ.val z) ≤ 0
  rw [← hsum, weak_integrand_sum_test ψ hψ]
  simp only [Finset.sum_apply]
  rw [integral_finsetSum _ (fun i _ => hint i)]
  exact Finset.sum_nonpos (fun i _ => htest i)

set_option linter.unusedVariables false in
/-- Both DGV level truncations satisfy the homogeneous weak subsolution inequality
for the original coefficient field. The positive sign test uses only the local spatial
energy and weak equation, so the Wiener range and time path remain interface hypotheses. -/
theorem _root_.PParabolic.Coefficient.Internal.dgv_structural_truncations {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (hsing : p.val < 2)
    (ν Λ : ℝ) (A : StructureOperator n) [IsPStructure p ν Λ A]
    (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ)
    (hu : PParabolic.Coefficient.IsWeakSolution p A U u)
    (hpos : ∀ᵐ z ∂(volume.restrict U), 0 ≤ u z) (hL2 : HasLocalL2Path U u) :
    ∀ k : ℝ, PParabolic.Coefficient.IsWeakSubsolution p A U (fun z => max (u z - k) 0) ∧
      PParabolic.Coefficient.IsWeakSubsolution p A U (fun z => max (k - u z) 0) := by
  obtain ⟨G, hG⟩ := hu
  intro k
  have hupper := ((hG.to_super_and_sub).2.add_const (-k))
  have hlower : PParabolic.Coefficient.IsWeakSubsolutionWith p A U (fun z => k - u z) (-G) := by
    simpa only [neg_zero] using ((hG.const_sub (ν := ν) (Λ := Λ) k).to_super_and_sub).2
  have hplus := positive_part_is_weak_subsolution_with (ν := ν) (Λ := Λ) hupper
  have hminus := positive_part_is_weak_subsolution_with (ν := ν) (Λ := Λ) hlower
  exact ⟨⟨_, by simpa only [sub_eq_add_neg, Pi.add_apply] using hplus⟩, ⟨_, hminus⟩⟩

open FunctionSpaces (ValueLp)
open FunctionSpaces.Evolution (HPath ClosedTime Time timeMeasure)

private theorem renormalized_solution_identity {n : ℕ} {p : Exponent}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {a c s t : ℝ} (has : a ≤ s) (hst : s < t) (htc : t < c)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a c) u G)
    (hE : HasEnergyOn p D a c u G)
    {φ : Space n × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ spaceTimeCylinder D s t) (hφ0 : ∀ z, 0 ≤ φ z)
    {N J : ℝ → ℝ} (hN : ContDiff ℝ 1 N) (hJ : ContDiff ℝ 1 J)
    (hNJ : ∀ r, HasDerivAt J (N r) r) (hN0 : ∀ r, 0 ≤ N r) (hN1 : ∀ r, N r ≤ 1)
    {L : ℝ} (hL : ∀ r, |deriv N r| ≤ L) :
    (∫ z, J (u z) * testTimeDerivative φ z ∂cylinderMeasure D s t) =
      ∫ z, inner ℝ (A z (G z)) (nonlinearGradient φ N u G z) ∂cylinderMeasure D s t := by
  let μ := cylinderMeasure D s t
  have hμ : μ ≤ volume := by
    rw [show μ = volume.restrict (spaceTimeCylinder D s t) from Measure.prod_restrict _ _]
    exact Measure.restrict_le_self
  have hsub := Harnack.Internal.renormalized_sub_nonpos_of_bounded_multiplier hD hb has hst htc
    (ν := ν) (Λ := Λ) hu.to_super_and_sub.2 hE hφ hcφ hsφ hφ0 hN hJ hNJ hN0 hN1 hL
  let Nr : ℝ → ℝ := fun r => N (-r)
  let Jr : ℝ → ℝ := -(fun r => J (-r))
  have hNr : ContDiff ℝ 1 Nr := hN.comp contDiff_id.neg
  have hJr : ContDiff ℝ 1 Jr := (hJ.comp contDiff_id.neg).neg
  have hneg (r : ℝ) : HasDerivAt (fun x : ℝ => -x) (-1) r := (hasDerivAt_id r).neg
  have hNr' (r : ℝ) : HasDerivAt Nr (-deriv N (-r)) r := by
    have h : HasDerivAt N (deriv N (-r)) (-r) := (hN.differentiable (by simp) (-r)).hasDerivAt
    simpa only [Nr, Function.comp_def, mul_neg, mul_one] using h.comp r (hneg r)
  have hJr' (r : ℝ) : HasDerivAt Jr (Nr r) r := by
    simpa only [Jr, Nr, Function.comp_def, Pi.neg_apply, mul_neg, mul_one, neg_neg] using
      ((hNJ (-r)).comp r (hneg r)).neg
  have hur : PParabolic.Coefficient.IsWeakSubsolutionWith p A (spaceTimeCylinder D a c) (-u) (-G) := by
    simpa only [neg_zero] using ((hu.neg (ν := ν) (Λ := Λ)).to_super_and_sub).2
  have hr := Harnack.Internal.renormalized_sub_nonpos_of_bounded_multiplier hD hb has hst htc
    (ν := ν) (Λ := Λ) hur (HasEnergyOn.Internal.neg_value_gradient hE) hφ hcφ hsφ hφ0 hNr hJr hJr'
    (fun r => hN0 (-r)) (fun r => hN1 (-r)) (fun r => by rw [(hNr' r).deriv, abs_neg]; exact hL (-r))
  have ht : (fun z => Jr ((-u) z) * testTimeDerivative φ z) =
      fun z => -(J (u z) * testTimeDerivative φ z) := by
    funext z
    simp only [Jr, Pi.neg_apply, neg_neg, neg_mul]
  have hf : (fun z => inner ℝ (A z ((-G) z)) (nonlinearGradient φ Nr (-u) (-G) z))
      =ᵐ[μ] fun z => -(inner ℝ (A z (G z)) (nonlinearGradient φ N u G z)) := by
    filter_upwards [ae_mono hμ (IsPStructure.odd (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))] with z hz
    simp only [Pi.neg_apply, hz (G z), inner_neg_left, nonlinearGradient, (hNr' (-u z)).deriv,
      Nr, neg_neg, mul_neg, neg_smul, smul_neg]
  rw [ht, integral_neg, integral_congr_ae hf, integral_neg] at hr
  linarith only [hsub, hr]

/-- Lipschitz moments of the identified slices are continuous on the full time interval. -/
private theorem continuousOn_slice_moment {n : ℕ} {D : Set (Space n)} {s t : ℝ}
    {u : Space n × ℝ → ℝ} (P : HPath D s t) (hP : ∀ τ, IsIdentifiedSlice u P τ)
    {J : ℝ → ℝ} {K : NNReal} (hJ : LipschitzWith K J) (hJ0 : J 0 = 0)
    {η : Space n → ℝ} (hη : MemLp η 2 (spatialMeasure D)) :
    ContinuousOn (fun τ => ∫ x in D, η x * J (u (x, τ))) (Icc s t) := by
  let W := hη.toLp η
  let T : ValueLp D → ValueLp D := hJ.compLp hJ0
  rw [continuousOn_iff_continuous_domRestrict]
  apply ((continuous_const.inner ((hJ.continuous_compLp hJ0).comp P.continuous))
    : Continuous (fun τ : ClosedTime s t => inner ℝ W (T (P τ)))).congr
  intro τ
  change inner ℝ W (T (P τ)) = ∫ x in D, η x * J (u (x, τ))
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hη.coeFn_toLp, hJ.coeFn_compLp hJ0 (P τ), hP τ] with x h₁ h₂ h₃
  change inner ℝ (W x) (T (P τ) x) = _
  rw [h₁, h₂, Function.comp_apply, ← h₃, Real.inner_apply, mul_comm]

/-- The nonnegative cone in the spatial L² space is closed, so positivity holds
on every slice identified by the continuous path. -/
private theorem nonneg_identified_slices {n : ℕ} {D : Set (Space n)} {s t : ℝ}
    (hb : Bornology.IsBounded D) (hst : s < t)
    {u : Space n × ℝ → ℝ} (P : HPath D s t) (hP : ∀ τ, IsIdentifiedSlice u P τ)
    (hu : ∀ᵐ z ∂cylinderMeasure D s t, 0 ≤ u z) :
    ∀ τ : ClosedTime s t, ∀ᵐ x ∂spatialMeasure D, 0 ≤ u (x, τ) := by
  let μx := spatialMeasure D
  let μt := volume.restrict (Ioo s t)
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hswap : ∀ᵐ z ∂μt.prod μx, 0 ≤ u z.swap :=
    (Measure.measurePreserving_swap (μ := μt) (ν := μx)).quasiMeasurePreserving.ae hu
  have hgood : ∀ᵐ τ ∂timeMeasure s t, ∀ᵐ x ∂μx, 0 ≤ u (x,τ.val) := by
    have h : ∀ᵐ r ∂volume.restrict (Ioo s t), ∀ᵐ x ∂μx, 0 ≤ u (x,r) :=
      Measure.ae_ae_of_ae_prod hswap
    rw [← map_comap_subtype_coe measurableSet_Ioo] at h
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).ae_map_iff.mp h
  let Q : HPath D s t := ⟨fun τ => Lp.posPart (P τ), Lp.continuous_posPart.comp P.continuous⟩
  have hEQ : P = Q := by
    apply FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hst
    filter_upwards [hgood] with τ hτ
    apply Lp.ext
    have hτ' := hP (Time.toClosed τ)
    filter_upwards [Lp.coeFn_posPart (P (Time.toClosed τ)), hτ', hτ] with x hp hx hn
    change (P (Time.toClosed τ)) x = Lp.posPart (P (Time.toClosed τ)) x
    rw [hp, ← hx]
    exact (max_eq_left hn).symm
  intro τ
  have hτ : P τ = Lp.posPart (P τ) := congrArg (fun R : HPath D s t => R τ) hEQ
  filter_upwards [Lp.coeFn_posPart (P τ), hP τ] with x hp hx
  rw [hx, congrArg (fun v : ValueLp D => v x) hτ, hp]
  exact le_max_right _ _

/-- A continuous scalar moment with signed compact-test identity equals its
distributional primitive on the closed interval. -/
private theorem scalar_cutoff_balance {s t : ℝ} (hst : s < t) {M F : ℝ → ℝ}
    (hM : ContinuousOn M (Icc s t)) (hF : IntegrableOn F (Ioo s t))
    (hweak : ∀ {θ : ℝ → ℝ}, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioo s t →
      (∀ r, 0 ≤ θ r) → (∫ r in Ioo s t, M r * deriv θ r) = ∫ r in Ioo s t, F r * θ r) :
    M t - M s = -(∫ r in Ioo s t, F r) := by
  let μ := volume.restrict (Ioo s t)
  have hMi : Integrable M μ := hM.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have htst (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (hcθ : HasCompactSupport θ)
      (hsθ : tsupport θ ⊆ Ioo s t) :
      (∫ r, M r * deriv θ r ∂μ) = ∫ r, F r * θ r ∂μ := by
    obtain ⟨χ, hχ, hcχ, hsχ, hχ01, hχ1⟩ :=
      Analysis.Internal.exists_smooth_compact_cutoff hcθ isOpen_Ioo hsθ
    obtain ⟨C, hC⟩ := hcθ.exists_bound_of_continuous hθ.continuous
    let ψ : ℝ → ℝ := fun r => |C| * χ r
    have hψ : ContDiff ℝ ∞ ψ := contDiff_const.mul hχ
    have hcψ : HasCompactSupport ψ := hcχ.mul_left
    have hsψ : tsupport ψ ⊆ Ioo s t := tsupport_mul_subset_right.trans hsχ
    have hψ0 (r : ℝ) : 0 ≤ ψ r := mul_nonneg (abs_nonneg _) (hχ01 r).1
    have hθψ0 (r : ℝ) : 0 ≤ (θ + ψ) r := by
      by_cases hr : r ∈ tsupport θ
      · have hr' := (eventually_nhdsSet_iff_forall.mp hχ1 r hr).self_of_nhds
        have hbound := neg_abs_le (θ r)
        have hcr := hC r
        simp only [Real.norm_eq_abs] at hcr
        change 0 ≤ θ r + |C| * χ r
        rw [hr', mul_one]
        linarith only [hbound, hcr, le_abs_self C]
      · change 0 ≤ θ r + ψ r
        rw [image_eq_zero_of_notMem_tsupport hr, zero_add]
        exact hψ0 r
    have hθd : MemLp (deriv θ) ⊤ μ := (hθ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hcθ.deriv (μ := μ)
    have hψd : MemLp (deriv ψ) ⊤ μ := (hψ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hcψ.deriv (μ := μ)
    have hθm : MemLp θ ⊤ μ := hθ.continuous.memLp_of_hasCompactSupport hcθ (μ := μ)
    have hψm : MemLp ψ ⊤ μ := hψ.continuous.memLp_of_hasCompactSupport hcψ (μ := μ)
    have h := hweak (hθ.add hψ) (hcθ.add hcψ)
      ((tsupport_add θ ψ).trans (union_subset hsθ hsψ)) hθψ0
    have hder : deriv (θ + ψ) = fun r => deriv θ r + deriv ψ r :=
      funext (fun _ => deriv_add (hθ.differentiable (by simp)).differentiableAt
        (hψ.differentiable (by simp)).differentiableAt)
    change (∫ r, M r * deriv (θ + ψ) r ∂μ) = ∫ r, F r * (θ r + ψ r) ∂μ at h
    rw [hder] at h
    simp only [mul_add] at h
    rw [integral_add (f := fun r => M r * deriv θ r) (g := fun r => M r * deriv ψ r)
      (hMi.mul_of_top_left hθd) (hMi.mul_of_top_left hψd),
      integral_add (f := fun r => F r * θ r) (g := fun r => F r * ψ r)
        (hF.mul_of_top_left hθm) (hF.mul_of_top_left hψm)] at h
    linarith only [h, hweak hψ hcψ hsψ hψ0]
  let P : ℝ → ℝ := fun r => ∫ q in s..r, F q
  have hPi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le).mpr hF
  have hPc : ContinuousOn P (Icc s t) := by
    simpa only [uIcc_of_le hst.le] using intervalIntegral.continuousOn_primitive_interval' hPi left_mem_uIcc
  have hPint : Integrable P μ := hPc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  let W := (Ioo s t).indicator (M + P)
  have hW : Integrable W := (integrable_indicator_iff measurableSet_Ioo).2 (hMi.add hPint)
  obtain ⟨k, hk⟩ := Analysis.Internal.Analysis.ae_eq_const_of_integral_deriv_smul_eq_zero
    hst hW.locallyIntegrable (fun θ hθ hcθ hsθ => by
      have hdθ : MemLp (deriv θ) ⊤ μ := (hθ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hcθ.deriv (μ := μ)
      have heq : (fun r => deriv θ r • W r) =
          (Ioo s t).indicator (fun r => (M r + P r) * deriv θ r) := by
        funext r
        by_cases hr : r ∈ Ioo s t
        · simp only [W, hr, indicator_of_mem, smul_eq_mul, Pi.add_apply, mul_comm]
        · change deriv θ r • (Ioo s t).indicator (M + P) r =
              (Ioo s t).indicator (fun r => (M r + P r) * deriv θ r) r
          rw [indicator_of_notMem hr, indicator_of_notMem hr, smul_zero]
      rw [heq, integral_indicator measurableSet_Ioo]
      simp only [add_mul]
      rw [integral_add (f := fun r => M r * deriv θ r) (g := fun r => P r * deriv θ r)
        (hMi.mul_of_top_left hdθ) (hPint.mul_of_top_left hdθ),
        htst θ hθ hcθ hsθ,
        Regularity.Internal.LocalEnergy.Power.integral_primitive_mul_deriv hst hF hθ hsθ, add_neg_cancel])
  have hk' : (M + P) =ᵐ[volume.restrict (Icc s t)] fun _ => k := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    apply (ae_restrict_iff' measurableSet_Ioo).2
    filter_upwards [hk] with r hr hri
    simpa only [W, indicator_of_mem hri] using hr hri
  have hEq := Measure.eqOn_Icc_of_ae_eq volume hst.ne hk' (hM.add hPc) continuousOn_const
  have he₁ := hEq (left_mem_Icc.mpr hst.le)
  have he₂ := hEq (right_mem_Icc.mpr hst.le)
  change M s + (∫ r in s..s, F r) = k at he₁
  change M t + (∫ r in s..t, F r) = k at he₂
  rw [intervalIntegral.integral_same, add_zero] at he₁
  rw [intervalIntegral.integral_of_le hst.le, integral_Ioc_eq_integral_Ioo] at he₂
  linarith only [he₁, he₂]

open FunctionSpaces (smoothSpatialGradient)
open Equation.Internal.LocalEnergy.Weak.Trace (productTest contDiff_productTest
  hasCompactSupport_productTest tsupport_productTest productTest_timeDerivative
  productTest_spatialGradient)

/-- The renormalized balance between the prescribed slices of the local path,
using the signed flux of the same coefficient solution. -/
private theorem renormalized_cutoff_balance {n : ℕ} {p : Exponent}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {a c s t : ℝ} (has : a ≤ s) (hst : s < t) (htc : t < c)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a c) u G)
    (hE : HasEnergyOn p D a c u G)
    (P : HPath D s t) (hP : ∀ τ, IsIdentifiedSlice u P τ)
    {η : Space n → ℝ} (hη : ContDiff ℝ ∞ η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ D) (hη0 : ∀ x, 0 ≤ η x)
    {N J : ℝ → ℝ} (hN : ContDiff ℝ 1 N) (hJ : ContDiff ℝ 1 J)
    (hder : ∀ r, HasDerivAt J (N r) r) (hJ0 : J 0 = 0)
    (hN0 : ∀ r, 0 ≤ N r) (hN1 : ∀ r, N r ≤ 1) {L : ℝ} (hL : ∀ r, |deriv N r| ≤ L) :
    let F := fun z : Space n × ℝ => inner ℝ (A z (G z))
      ((η z.1 * deriv N (u z)) • G z + N (u z) • smoothSpatialGradient η z.1)
    Integrable F (cylinderMeasure D s t) ∧
      (∫ x in D, η x * J (u (x,t))) - (∫ x in D, η x * J (u (x,s))) =
        -(∫ z, F z ∂cylinderMeasure D s t) := by
  intro F
  let μx := spatialMeasure D
  let μt := volume.restrict (Ioo s t)
  let μ := cylinderMeasure D s t
  let M := fun b => ∫ x in D, η x * J (u (x,b))
  let f := fun b => ∫ x in D, F (x,b)
  let W := fun z : Space n × ℝ => η z.1 * J (u z)
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (μx.prod μt))
  have hsub : μ ≤ cylinderMeasure D a c :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo has htc.le) le_rfl)
  have hUm := hE.value_memLp.mono_measure hsub
  have hGm := hE.gradient_memLp.mono_measure hsub
  have hηm : MemLp (fun z : Space n × ℝ => η z.1) ⊤ μ :=
    (hη.continuous.memLp_of_hasCompactSupport hcη : MemLp η ⊤ μx).comp_fst μt
  have hdηc := FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient
    (hη.of_le (by simp))
  have hdηm : MemLp (fun z : Space n × ℝ => smoothSpatialGradient η z.1) ⊤ μ :=
    (hdηc.memLp_of_hasCompactSupport
      (FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient hcη) : 
        MemLp (smoothSpatialGradient η) ⊤ μx).comp_fst μt
  have hJN (r : ℝ) : |deriv J r| ≤ 1 := by rw [(hder r).deriv, abs_of_nonneg (hN0 r)]; exact hN1 r
  have hJU := FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp hUm hJ hJN
  have hWi : Integrable W μ := by
    apply (hJU.integrable p.q_one_lt.le).mul_of_top_left hηm |>.congr
    exact Eventually.of_forall fun z => mul_comm _ _
  have hNU := FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp hUm hN hL
  have hG₁ : MemLp (fun z => η z.1 • (deriv N (u z) • G z)) p.q μ :=
    hηm.smul (FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound hUm.aestronglyMeasurable hGm hN hL)
  have hG₂ : MemLp (fun z => N (u z) • smoothSpatialGradient η z.1) p.q μ := hNU.smul hdηm
  have hFi : Integrable F μ := by
    apply (Analysis.Internal.integrable_dual_inner p
      (Propagation.memLp_flux_on_cylinder p (ν := ν) (Λ := Λ) A hGm)
      (hG₁.add hG₂)).congr
    exact Eventually.of_forall fun z => by simp only [F, Pi.add_apply, smul_smul]
  have hMc : ContinuousOn M (Icc s t) := continuousOn_slice_moment P hP
    (FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hJ hJN) hJ0
    (hη.continuous.memLp_of_hasCompactSupport hcη)
  refine ⟨hFi, ?_⟩
  have hfi : IntegrableOn f (Ioo s t) := hFi.integral_prod_right
  have h := scalar_cutoff_balance hst hMc hfi ?_
  · change M t - M s = -(∫ z, F z ∂μx.prod μt)
    rw [integral_prod_symm _ hFi]
    exact h
  · intro θ hθ hcθ hsθ hθ0
    let ψ := productTest η θ
    have hψ := contDiff_productTest hη hθ
    have hcψ := hasCompactSupport_productTest hcη hcθ
    have hsψ : tsupport ψ ⊆ spaceTimeCylinder D s t := fun z hz =>
      ⟨hsη (tsupport_productTest hz).1, hsθ (tsupport_productTest hz).2⟩
    have hs := renormalized_solution_identity hD hb has hst htc (ν := ν) (Λ := Λ) hu hE
      (hψ.of_le (by simp)) hcψ hsψ (fun z => mul_nonneg (hη0 _) (hθ0 _)) hN hJ hder hN0 hN1 hL
    have h₁ (z : Space n × ℝ) : J (u z) * testTimeDerivative ψ z = W z * deriv θ z.2 := by
      rw [productTest_timeDerivative hη hθ]
      dsimp only [W]
      ring
    have h₂ (z : Space n × ℝ) : inner ℝ (A z (G z)) (nonlinearGradient ψ N u G z) = F z * θ z.2 := by
      unfold nonlinearGradient ψ
      rw [productTest_spatialGradient hη hθ]
      change inner ℝ (A z (G z))
        ((η z.1 * θ z.2 * deriv N (u z)) • G z + N (u z) • (θ z.2 • smoothSpatialGradient η z.1)) = _
      simp only [F, inner_add_right, real_inner_smul_right]
      ring
    change (∫ z, J (u z) * testTimeDerivative ψ z ∂μ) =
      (∫ z, inner ℝ (A z (G z)) (nonlinearGradient ψ N u G z) ∂μ) at hs
    simp_rw [h₁, h₂] at hs
    have hFubini (Z : Space n × ℝ → ℝ) (g : ℝ → ℝ) (hz : Integrable Z μ)
        (hg : MemLp g ⊤ μt) :
        (∫ z, Z z * g z.2 ∂μ) = ∫ b, (∫ x, Z (x,b) ∂μx) * g b ∂μt := by
      change (∫ z, Z z * g z.2 ∂μx.prod μt) = _
      have hi : Integrable (fun z => Z z * g z.2) (μx.prod μt) := hz.mul_of_top_left (hg.comp_snd μx)
      rw [integral_prod_symm _ hi]
      simp_rw [integral_mul_const]
    rw [hFubini W (deriv θ) hWi
      ((hθ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hcθ.deriv),
      hFubini F θ hFi (hθ.continuous.memLp_of_hasCompactSupport hcθ)] at hs
    exact hs

/-- The normalized DGV multiplier on the full nonnegative range. Its bounded
smooth extension permits the same test for unbounded weak solutions. -/
private theorem exists_negative_power_multiplier {e : ℝ} (he : e < 0) (he₁ : -1 < e) :
    ∃ (B : ℝ) (N J : ℝ → ℝ) (L : ℝ), 0 < B ∧
      ContDiff ℝ 1 N ∧ ContDiff ℝ 1 J ∧ (∀ r, HasDerivAt J (N r) r) ∧ J 0 = 0 ∧
      (∀ r, 0 ≤ N r ∧ N r ≤ 1 ∧ |deriv N r| ≤ L) ∧
      ∀ r, 0 ≤ r → N r = (r + 1)^e/B ∧ deriv N r = e*(r + 1)^(e - 1)/B ∧
        J r = ((r + 1)^(e + 1) - 1)/((e + 1)*B) := by
  let χ (r : ℝ) := Real.smoothTransition (2 + 4*r)
  let V (r : ℝ) := 1/2 + (r + 1/2)*χ r
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hV : ContDiff ℝ ∞ V :=
    contDiff_const.add ((contDiff_id.add contDiff_const).mul hχ)
  have hVlb (r : ℝ) : 1/2 ≤ V r := by
    rcases le_or_gt r (-1/2) with hr | hr
    · have hzero : χ r = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      simp [V, hzero]
    · exact le_add_of_nonneg_right (mul_nonneg (by linarith) (Real.smoothTransition.nonneg _))
  have hVpos (r : ℝ) : 0 < V r := (by norm_num : (0 : ℝ) < 1/2).trans_le (hVlb r)
  have hVe (r : ℝ) (hr : 0 ≤ r) : V =ᶠ[𝓝 r] fun x => x+1 := by
    filter_upwards [lt_mem_nhds (show -1/4 < r by linarith)] with x hx
    have hh : χ x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp only [V, hh, mul_one]
    ring
  have hVc (r : ℝ) (hr : r < -1/2) : V =ᶠ[𝓝 r] fun _ => 1/2 := by
    filter_upwards [gt_mem_nhds hr] with x hx
    have hh : χ x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [V, hh]
  let B : ℝ := (1/2 : ℝ)^e
  have hB : 0 < B := Real.rpow_pos_of_pos (by norm_num) _
  let N (r : ℝ) := (V r)^e/B
  have hN : ContDiff ℝ 1 N :=
    ((hV.of_le (by simp)).rpow_const_of_ne fun r => (hVpos r).ne').div_const B
  have hN0 (r : ℝ) : 0 ≤ N r := div_nonneg (Real.rpow_nonneg (hVpos r).le _) hB.le
  have hN1 (r : ℝ) : N r ≤ 1 :=
    (div_le_one hB).2 (Real.rpow_le_rpow_of_nonpos (by norm_num) (hVlb r) he.le)
  have hNd (r : ℝ) (hr : 0 ≤ r) :
      HasDerivAt N (e*(r + 1)^(e - 1)/B) r ∧ N r = (r + 1)^e/B := by
    have heq : N =ᶠ[𝓝 r] fun x => (x + 1)^e/B :=
      (hVe r hr).mono (fun x hx => by dsimp [N]; rw [hx])
    have hd := (((hasDerivAt_id r).add_const 1).rpow_const (p := e)
      (Or.inl (show r + 1 ≠ 0 by linarith))).div_const B
    exact ⟨(by simpa only [id_eq, one_mul] using hd.congr_of_eventuallyEq heq), heq.eq_of_nhds⟩
  have hcder : Continuous (deriv N) := hN.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1/2 : ℝ)) (b := 0)).exists_bound_of_continuousOn
    hcder.continuousOn
  let L : ℝ := max C (|e|/B)
  have hL (r : ℝ) : |deriv N r| ≤ L := by
    rcases lt_or_ge r (-1/2) with hr | hr
    · have heq : N =ᶠ[𝓝 r] fun _ => (1/2 : ℝ)^e/B :=
        (hVc r hr).mono (fun x hx => by dsimp [N]; rw [hx])
      rw [heq.deriv_eq, deriv_const, abs_zero]
      exact (div_nonneg (abs_nonneg _) hB.le).trans (le_max_right _ _)
    · rcases le_or_gt r 0 with hr' | hr'
      · exact (by simpa only [Real.norm_eq_abs] using hC r ⟨hr, hr'⟩ : |deriv N r| ≤ C).trans
          (le_max_left _ _)
      · rw [(hNd r hr'.le).1.deriv, abs_div, abs_of_pos hB, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ r + 1) _)]
        have hh : (r+1)^(e-1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
        exact (div_le_div_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) hh) hB.le).trans
          (le_max_right _ _)
  let J (r : ℝ) := ∫ q in (0 : ℝ)..r, N q
  have hJ' (r : ℝ) : HasDerivAt J (N r) r :=
    intervalIntegral.integral_hasDerivAt_right (hN.continuous.intervalIntegrable _ _)
      (hN.continuous.stronglyMeasurableAtFilter volume (𝓝 r)) hN.continuous.continuousAt
  have hJ : ContDiff ℝ 1 J := by
    refine contDiff_one_iff_deriv.mpr ⟨fun r => (hJ' r).differentiableAt, ?_⟩
    rw [show deriv J = N from funext (fun r => (hJ' r).deriv)]
    exact hN.continuous
  refine ⟨B, N, J, L, hB, hN, hJ, hJ', intervalIntegral.integral_same,
    fun r => ⟨hN0 r, hN1 r, hL r⟩, ?_⟩
  intro r hr
  refine ⟨(hNd r hr).2, (hNd r hr).1.deriv, ?_⟩
  let Q (x : ℝ) := ((x + 1)^(e + 1) - 1)/((e + 1)*B)
  have hQ (x : ℝ) (hx : 0 ≤ x) : HasDerivAt Q (N x) x := by
    have hd := ((((hasDerivAt_id x).add_const 1).rpow_const (p := e+1)
      (Or.inl (show x + 1 ≠ 0 by linarith))).sub_const 1).div_const ((e+1)*B)
    have hd' : HasDerivAt Q (1 * (e+1) * (x+1)^(e+1-1) / ((e+1)*B)) x := hd
    have halg : 1 * (e+1) * (x+1)^(e+1-1) / ((e+1)*B) = N x := by
      rw [(hNd x hx).2, one_mul, add_sub_cancel_right]
      field_simp [hB.ne', (show (e+1) ≠ 0 by linarith)]
    rwa [halg] at hd'
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hQ x (by rw [uIcc_of_le hr] at hx; exact hx.1))
    (hN.continuous.intervalIntegrable 0 r)
  change J r = Q r
  simpa only [Q, zero_add, Real.one_rpow, sub_self, zero_div, sub_zero] using heq

/-- The spatial Young estimate for the squared cutoff in the normalized
DGV negative-power test. -/
private theorem exists_negative_power_cutoff_bound (p : Exponent) (hp : p.val < 2)
    {ν Λ e : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) (he : e < 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (F G D : HilbertVec n) {v ξ : ℝ},
      0 < v → 0 ≤ ξ → ξ ≤ 1 →
      ν * ‖G‖^p.val ≤ inner ℝ F G → ‖F‖ ≤ Λ * ‖G‖^(p.val - 1) →
      (ν * (-e) / 2) * (ξ^2 * v^(e - 1) * ‖G‖^p.val)
          - C * (v^(e + p.val - 1) * ‖D‖^p.val) ≤
        -inner ℝ F ((ξ^2 * e * v^(e - 1)) • G + (2 * ξ * v^e) • D) := by
  let k := ν * (-e)
  have hk : 0 < k := mul_pos hν (neg_pos.mpr he)
  let q := p.dual
  have hc := Real.HolderConjugate.conjExponent p.one_lt
  have hqp : q.conjugate = p.val := hc.symm.conjugate_eq.symm
  have hqe : (p.val - 1) * q.val = p.val := hc.sub_one_mul_conj
  obtain ⟨C, hC, hY⟩ := Existence.Internal.exists_scaled_young_constant q (2*Λ/k) (by positivity)
  refine ⟨k*C, mul_nonneg hk.le hC, ?_⟩
  intro n F G D v ξ hv hξ0 hξ1 hcoer hgrowth
  rcases hξ0.eq_or_lt with hξzero | hξ
  · subst ξ
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, mul_zero, zero_smul, add_zero,
      inner_zero_right, neg_zero, zero_sub, neg_nonpos]
    positivity
  let X := ξ^(2/p.val) * v^((e - 1)/p.val) * ‖G‖
  let Y := v^((e + p.val - 1)/p.val) * ‖D‖
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hY₀ : 0 ≤ Y := by dsimp [Y]; positivity
  have hXp : X^p.val = ξ^2 * v^(e - 1) * ‖G‖^p.val := by
    rw [show X = (ξ^(2/p.val) * v^((e - 1)/p.val)) * ‖G‖ from rfl,
      Real.mul_rpow (by positivity) (norm_nonneg _), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hξ0, ← Real.rpow_mul hv.le,
      div_mul_cancel₀ _ p.pos.ne', div_mul_cancel₀ _ p.pos.ne', Real.rpow_two]
  have hYp : Y^p.val = v^(e+p.val-1) * ‖D‖^p.val := by
    rw [show Y = v^((e+p.val-1)/p.val) * ‖D‖ from rfl,
      Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.rpow_mul hv.le,
      div_mul_cancel₀ _ p.pos.ne']
  have hXq : (X^(p.val-1))^q.val = X^p.val := by rw [← Real.rpow_mul hX, hqe]
  have hy := mul_le_mul_of_nonneg_left (hY Y (X^(p.val-1)) hY₀ (Real.rpow_nonneg hX _)) hk.le
  rw [hXq, hqp, hXp, hYp] at hy
  have hLeft : k * (Y * (2*Λ/k) * X^(p.val-1)) = 2*Λ * (Y * X^(p.val-1)) := by
    field_simp
  rw [hLeft] at hy
  have hpow : ξ * v^e * ‖G‖^(p.val-1) * ‖D‖ ≤ Y * X^(p.val-1) := by
    rw [show X = (ξ^(2/p.val) * v^((e-1)/p.val)) * ‖G‖ from rfl, show Y = v^((e+p.val-1)/p.val) * ‖D‖ from rfl,
      Real.mul_rpow (by positivity) (norm_nonneg _), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hξ0, ← Real.rpow_mul hv.le]
    have hξexp : (2/p.val)*(p.val-1) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ p.pos]
      linarith
    have hcξ := Real.rpow_le_rpow_of_exponent_ge hξ hξ1 hξexp
    rw [Real.rpow_one] at hcξ
    have hvexp : (e+p.val-1)/p.val + ((e-1)/p.val)*(p.val-1) = e := by
      field_simp [p.pos.ne']; ring
    calc
      _ ≤ ξ^((2/p.val)*(p.val-1)) * v^e * ‖G‖^(p.val-1) * ‖D‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcξ (by positivity)) (by positivity)) (norm_nonneg _)
      _ = _ := by conv_lhs => rw [← hvexp, Real.rpow_add hv]
                  ring
  have hD := (abs_real_inner_le_norm F D).trans (mul_le_mul_of_nonneg_right hgrowth (norm_nonneg _))
  have hcross : (2*ξ*v^e) * inner ℝ F D ≤ 2*Λ * (Y * X^(p.val-1)) := calc
    _ ≤ (2*ξ*v^e) * ((Λ*‖G‖^(p.val-1))*‖D‖) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hD) (by positivity)
    _ = 2*Λ * (ξ*v^e*‖G‖^(p.val-1)*‖D‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hweight : 0 ≤ ξ^2*(-e)*v^(e-1) :=
    mul_nonneg (mul_nonneg (sq_nonneg ξ) (neg_pos.mpr he).le) (Real.rpow_nonneg hv.le _)
  have hmain := mul_le_mul_of_nonneg_left hcoer hweight
  simp only [inner_add_right, real_inner_smul_right]
  dsimp only [k] at hy
  nlinarith only [hy, hcross, hmain]

private theorem aestronglyMeasurable_shifted_power {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {u : X → ℝ} (hu : AEStronglyMeasurable u μ) (b : ℝ) :
    AEStronglyMeasurable (fun x => (max (u x + 1) 1)^b) μ := by
  have hc : Continuous (fun r : ℝ => (max r 1)^b) := by
    refine continuous_iff_continuousAt.mpr fun r => ?_
    have hpos : 0 < max r 1 := zero_lt_one.trans_le (le_max_right _ _)
    have hm : Continuous (fun x : ℝ => max x 1) := continuous_id.max continuous_const
    have hr : ContinuousAt (fun x : ℝ => x^b) (max r 1) :=
      Real.continuousAt_rpow_const (max r 1) b (Or.inl hpos.ne')
    exact hr.comp (x := r) hm.continuousAt
  exact hc.comp_aestronglyMeasurable (hu.add_const 1)

private theorem integrable_shifted_sublinear_power {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {u : X → ℝ} (hu : Integrable u μ)
    {b : ℝ} (hb : b ≤ 1) :
    Integrable (fun x => (max (u x + 1) 1)^b) μ := by
  apply ((integrable_const 1).add hu.abs).mono'
  · exact aestronglyMeasurable_shifted_power hu.1 b
  · filter_upwards with x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (le_max_right _ _)) _)]
    calc
      _ ≤ (max (u x + 1) 1)^((1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (le_max_right _ _) hb
      _ ≤ _ := by
        rw [Real.rpow_one]
        change max (u x + 1) 1 ≤ 1 + |u x|
        exact max_le (by linarith only [le_abs_self (u x)])
          (le_add_of_nonneg_right (abs_nonneg _))

/-- The weighted Caccioppoli estimate after shifting the normalized solution
by one. The endpoint term uses the literal top slice. -/
private theorem exists_dgv_weighted_caccioppoli (p : Exponent) (hp : p.val < 2)
    {ν Λ e : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) (he : e < 0) (he₁ : -1 < e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (A : StructureOperator n) [IsPStructure p ν Λ A]
      {D : Set (Space n)} {a c s t : ℝ} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n},
      IsOpen D → Bornology.IsBounded D → a ≤ s → s < t → t < c →
      PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a c) u G →
      HasEnergyOn p D a c u G →
      (P : HPath D s t) → (∀ τ, IsIdentifiedSlice u P τ) →
      (∀ᵐ z ∂cylinderMeasure D s t, 0 ≤ u z) →
      ∀ {ξ : Space n → ℝ}, ContDiff ℝ ∞ ξ → HasCompactSupport ξ → tsupport ξ ⊆ D →
      (∀ x, 0 ≤ ξ x ∧ ξ x ≤ 1) →
      let v := fun z => max (u z + 1) 1
      let E := fun z => ξ z.1 ^ 2 * v z ^ (e-1) * ‖G z‖ ^ p.val
      let X := fun z => v z ^ (e+p.val-1) * ‖smoothSpatialGradient ξ z.1‖ ^ p.val
      Integrable E (cylinderMeasure D s t) ∧ Integrable X (cylinderMeasure D s t) ∧
        (ν * (-e) / 2) * (∫ z, E z ∂cylinderMeasure D s t) ≤
          (∫ x in D, v (x,t)^(e+1))/(e+1) + C * (∫ z, X z ∂cylinderMeasure D s t) := by
  obtain ⟨C, hC, hY⟩ := exists_negative_power_cutoff_bound p hp hν hΛ he
  refine ⟨C, hC, ?_⟩
  intro n A _ D a c s t u G hD hb has hst htc hu hE P hP hnonneg ξ hξ hcξ hsξ hξ01 v E X
  obtain ⟨B, N, J, L, hB, hN, hJ, hder, hJ0, hbN, hvalues⟩ :=
    exists_negative_power_multiplier he he₁
  let μx := spatialMeasure D
  let μt := volume.restrict (Ioo s t)
  let μ := cylinderMeasure D s t
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (μx.prod μt))
  have hμ : μ ≤ volume := by
    rw [show μ = volume.restrict (spaceTimeCylinder D s t) from Measure.prod_restrict _ _]
    exact Measure.restrict_le_self
  have hsub : μ ≤ cylinderMeasure D a c :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo has htc.le) le_rfl)
  have hum := (hE.value_memLp.mono_measure hsub).integrable p.q_one_lt.le
  have hv (z : Space n × ℝ) : 1 ≤ v z := le_max_right _ _
  have hv0 (z : Space n × ℝ) : 0 < v z := zero_lt_one.trans_le (hv z)
  have hG := hE.gradient_memLp.mono_measure hsub
  have hGpow : Integrable (fun z => ‖G z‖ ^ p.val) μ := by
    simpa only [p.q_toReal] using hG.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hweight : MemLp (fun z => ξ z.1^2 * v z^(e-1)) ⊤ μ := by
    refine memLp_top_of_bound ?_ 1 ?_
    · exact ((hξ.continuous.comp continuous_fst).aestronglyMeasurable.pow 2).mul
        (aestronglyMeasurable_shifted_power hum.1 (e-1))
    · filter_upwards with z
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_one₀ (pow_le_one₀ (hξ01 z.1).1 (hξ01 z.1).2) (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos (hv z) (by linarith))
  have hEi : Integrable E μ := hGpow.mul_of_top_right hweight
  have hXi : Integrable X μ := by
    have hg : Continuous (smoothSpatialGradient ξ) :=
      FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hξ.of_le (by simp))
    have hgC := FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient hcξ
    have hgm : MemLp (fun x => ‖smoothSpatialGradient ξ x‖^p.val) ⊤ μx :=
      ((Real.continuous_rpow_const p.pos.le).comp hg.norm).memLp_of_hasCompactSupport
        (hgC.norm.rpow_const p.pos.ne')
    exact (integrable_shifted_sublinear_power hum (show e+p.val-1 ≤ 1 by linarith)).mul_of_top_left
      (hgm.comp_fst μt)
  let η : Space n → ℝ := ξ * ξ
  have hη : ContDiff ℝ ∞ η := hξ.mul hξ
  have hcη : HasCompactSupport η := hcξ.mul_left
  have hsη : tsupport η ⊆ D := tsupport_mul_subset_right.trans hsξ
  have hη0 (x : Space n) : 0 ≤ η x := mul_nonneg (hξ01 x).1 (hξ01 x).1
  have hηg (x : Space n) : smoothSpatialGradient η x = (2 * ξ x) • smoothSpatialGradient ξ x := by
    rw [FunctionSpaces.Internal.smoothSpatialGradient_mul (hξ.differentiable (by simp))
      (hξ.differentiable (by simp)), ← add_smul, two_mul]
  let F := fun z : Space n × ℝ => inner ℝ (A z (G z))
    ((η z.1 * deriv N (u z)) • G z + N (u z) • smoothSpatialGradient η z.1)
  obtain ⟨hFi, hbal⟩ := renormalized_cutoff_balance hD hb has hst htc (ν := ν) (Λ := Λ)
    hu hE P hP hη hcη hsη hη0 hN hJ hder hJ0 (fun r => (hbN r).1) (fun r => (hbN r).2.1)
    (fun r => (hbN r).2.2)
  have hbound : ∀ᵐ z ∂μ, (ν * (-e) / 2) * E z - C * X z ≤ -B * F z := by
    filter_upwards [hnonneg, ae_mono hμ (IsPStructure.coercive (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)),
      ae_mono hμ (IsPStructure.growth (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))] with z hnz hc hg
    have hu1 : v z = u z + 1 := max_eq_left (le_add_of_nonneg_left hnz)
    have h := hY (A z (G z)) (G z) (smoothSpatialGradient ξ z.1)
      (hv0 z) (hξ01 z.1).1 (hξ01 z.1).2 (hc _) (hg _)
    change _ ≤ -B * inner ℝ (A z (G z))
      ((η z.1 * deriv N (u z)) • G z + N (u z) • smoothSpatialGradient η z.1)
    rw [hηg, (hvalues _ hnz).1, (hvalues _ hnz).2.1, ← hu1]
    simp only [inner_add_right, real_inner_smul_right]
    change _ ≤ -B * ((ξ z.1 * ξ z.1 * (e * v z^(e-1)/B)) * inner ℝ (A z (G z)) (G z) +
      (v z^e/B) * ((2*ξ z.1) * inner ℝ (A z (G z)) (smoothSpatialGradient ξ z.1)))
    simp only [inner_add_right, real_inner_smul_right] at h
    convert h using 1
    field_simp [hB.ne']
  have hI := integral_mono_ae
    (f := fun z => (ν * (-e) / 2) * E z - C * X z) (g := fun z => -B * F z)
    ((hEi.const_mul _).sub (hXi.const_mul _)) (hFi.const_mul _) hbound
  rw [integral_sub (hEi.const_mul _) (hXi.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul] at hI
  have hpos := nonneg_identified_slices hb hst P hP hnonneg
  have hj0 : 0 ≤ ∫ x in D, η x * J (u (x,s)) := by
    apply integral_nonneg_of_ae
    filter_upwards [hpos ⟨s, left_mem_Icc.mpr hst.le⟩] with x hx
    have hpow : 1 ≤ (u (x,s)+1)^(e+1) := Real.one_le_rpow (by linarith) (by linarith)
    rw [(hvalues _ hx).2.2]
    exact mul_nonneg (hη0 _) (div_nonneg (sub_nonneg.mpr hpow) (mul_nonneg (by linarith) hB.le))
  let τ : ClosedTime s t := ⟨t, right_mem_Icc.mpr hst.le⟩
  have hslice : MemLp (fun x => u (x,t)) 2 μx := (Lp.memLp (P τ)).ae_eq (hP τ).symm
  have htop : B * (∫ x in D, η x * J (u (x,t))) ≤ (∫ x in D, v (x,t)^(e+1))/(e+1) := by
    rw [← integral_const_mul, div_eq_mul_inv, ← integral_mul_const]
    apply integral_mono_ae
    · have hJLip := FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hJ
        (A := 1) (fun r => by rw [(hder r).deriv, abs_of_nonneg (hbN r).1]; exact (hbN r).2.1)
      have hJi : Integrable (fun x => J (u (x,t))) μx :=
        (hJLip.comp_memLp hJ0 hslice).integrable (by norm_num)
      have hηm : MemLp η ⊤ μx := hη.continuous.memLp_of_hasCompactSupport hcη
      exact (hJi.mul_of_top_right hηm).const_mul B
    · exact (integrable_shifted_sublinear_power (hslice.integrable (by norm_num)) (by linarith)).mul_const _
    · filter_upwards [hpos τ] with x hx
      change 0 ≤ u (x,t) at hx
      have hv1 : v (x,t) = u (x,t)+1 := max_eq_left (le_add_of_nonneg_left hx)
      have hη1 : η x ≤ 1 :=
        mul_le_one₀ (hξ01 x).2 (hξ01 x).1 (hξ01 x).2
      have hpow : 1 ≤ (u (x,t)+1)^(e+1) := Real.one_le_rpow (by linarith) (by linarith)
      rw [(hvalues _ hx).2.2, hv1]
      rw [← div_eq_mul_inv]
      have heplus : 0 < e+1 := by linarith
      have htopalg : η x * ((u (x,t)+1)^(e+1) - 1) ≤ (u (x,t)+1)^(e+1) :=
        (mul_le_of_le_one_left (by linarith) hη1).trans (sub_le_self _ zero_le_one)
      apply (le_div_iff₀ heplus).2
      calc
        _ = η x * ((u (x,t)+1)^(e+1) - 1) := by field_simp [heplus.ne', hB.ne']
        _ ≤ _ := htopalg
  refine ⟨hEi, hXi, ?_⟩
  linarith only [hI, mul_nonneg hB.le hj0, congrArg (B * ·) hbal, htop]

/-- Hölder in Appendix A with the complementary powers as integrable inputs. -/
private theorem integral_rpow_product_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p q : ℝ} (hpq : p.HolderConjugate q) (E V : X → ℝ)
    (hE : Integrable E μ) (hV : Integrable V μ) (hE0 : ∀ x, 0 ≤ E x) (hV0 : ∀ x, 0 ≤ V x) :
    (∫ x, E x^(1/q) * V x^(1/p) ∂μ) ≤
      (∫ x, E x ∂μ)^(1/q) * (∫ x, V x ∂μ)^(1/p) := by
  have hm {a : ℝ} (ha : 0 < a) {f : X → ℝ} (hf : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x) :
      MemLp (fun x => f x^(1/a)) (ENNReal.ofReal a) μ := by
    have h := (memLp_one_iff_integrable.mpr hf).norm_rpow_div (q := ENNReal.ofReal a⁻¹) (Or.inl one_ne_zero) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (inv_nonneg.mpr ha.le),
      ENNReal.ofReal_inv_of_pos ha, div_eq_mul_inv, inv_inv, one_mul] at h
    have haeq (x : X) : ‖f x‖ = f x := Real.norm_of_nonneg (hf0 x)
    simpa only [one_div, haeq] using h
  have heq {a : ℝ} (ha : 0 < a) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
      (fun x => (f x^(1/a))^a) = f := by
    funext x
    rw [← Real.rpow_mul (hf x), one_div_mul_cancel ha.ne', Real.rpow_one]
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq.symm
    (f := fun x => E x^(1/q)) (g := fun x => V x^(1/p))
    (ae_of_all _ (fun x => Real.rpow_nonneg (hE0 x) _))
    (ae_of_all _ (fun x => Real.rpow_nonneg (hV0 x) _))
    (hm hpq.symm.pos hE hE0) (hm hpq.pos hV hV0)
  rw [heq hpq.symm.pos E hE0, heq hpq.pos V hV0] at h
  exact h

/-- The Hölder complement of the DGV weighted gradient is the moment
with exponent two minus two divided by p. -/
private theorem dgv_gradient_holder {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (p : Exponent) {ξ v g : X → ℝ} (hξ : ∀ x, 0 ≤ ξ x) (hv : ∀ x, 0 < v x)
    (hg : ∀ x, 0 ≤ g x)
    (hE : Integrable (fun x => ξ x^2 * v x^(-(2/p.val)) * g x^p.val) μ)
    (hV : Integrable (fun x => v x^(2-2/p.val)) μ) :
    (∫ x, ξ x^(2/p.conjugate) * g x^(p.val-1) ∂μ) ≤
      (∫ x, ξ x^2 * v x^(-(2/p.val)) * g x^p.val ∂μ)^(1/p.conjugate) *
        (∫ x, v x^(2-2/p.val) ∂μ)^(1/p.val) := by
  have hc : p.val.HolderConjugate p.conjugate := Real.HolderConjugate.conjExponent p.one_lt
  let E := fun x => ξ x^2 * v x^(-(2/p.val)) * g x^p.val
  let V := fun x => v x^(2-2/p.val)
  have he (x : X) : 0 ≤ E x :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hv x).le _)) (Real.rpow_nonneg (hg x) _)
  have hV0 (x : X) : 0 ≤ V x := Real.rpow_nonneg (hv x).le _
  have h := integral_rpow_product_le hc E V hE hV he hV0
  have hq : 0 < p.conjugate := hc.symm.pos
  have hexp : p.val * (1/p.conjugate) = p.val-1 := by
    have hq' := hc.sub_one_mul_conj
    field_simp [hq.ne']
    linarith only [hq']
  have hvexp : -(2/p.val)*(1/p.conjugate) + (2-2/p.val)*(1/p.val) = 0 := by
    have hrec : 1/p.conjugate = (p.val-1)/p.val := by
      field_simp [hq.ne', p.pos.ne']
      linarith only [hc.sub_one_mul_conj]
    rw [hrec]
    field_simp [p.pos.ne']
    ring
  convert h using 1
  apply integral_congr_ae
  filter_upwards with x
  dsimp only [E, V]
  rw [Real.mul_rpow (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hv x).le _)) (Real.rpow_nonneg (hg x) _),
    Real.mul_rpow (sq_nonneg _) (Real.rpow_nonneg (hv x).le _), ← Real.rpow_two,
    ← Real.rpow_mul (hξ x), ← Real.rpow_mul (hv x).le, ← Real.rpow_mul (hg x),
    ← Real.rpow_mul (hv x).le, hexp]
  rw [show (2 : ℝ)*(1/p.conjugate) = 2/p.conjugate by ring]
  calc
    _ = ξ x^(2/p.conjugate) * g x^(p.val-1) *
        v x^(-(2/p.val)*(1/p.conjugate) + (2-2/p.val)*(1/p.val)) := by rw [hvexp, Real.rpow_zero, mul_one]
    _ = _ := by rw [Real.rpow_add (hv x)]; ring

/-- The flux moment needed in the mass balance, with the cutoff retained
until the plateau is specified. -/
private theorem exists_dgv_gradient_bound (p : Exponent) (hp : p.val < 2)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (A : StructureOperator n) [IsPStructure p ν Λ A]
      {D : Set (Space n)} {a c s t : ℝ} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n},
      IsOpen D → Bornology.IsBounded D → a ≤ s → s < t → t < c →
      PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a c) u G →
      HasEnergyOn p D a c u G →
      (P : HPath D s t) → (∀ τ, IsIdentifiedSlice u P τ) →
      (∀ᵐ z ∂cylinderMeasure D s t, 0 ≤ u z) →
      ∀ {ξ : Space n → ℝ}, ContDiff ℝ ∞ ξ → HasCompactSupport ξ → tsupport ξ ⊆ D →
      (∀ x, 0 ≤ ξ x ∧ ξ x ≤ 1) →
      ∀ K : ℝ, 0 ≤ K → (∀ x, ‖smoothSpatialGradient ξ x‖ ≤ K) →
      let v := fun z => max (u z + 1) 1
      let d := 2 - 2/p.val
      let V := ∫ z, v z^d ∂cylinderMeasure D s t
      (∫ z, ξ z.1^(2/p.conjugate) * ‖G z‖^(p.val-1) ∂cylinderMeasure D s t) ≤
        C * ((∫ x in D, v (x,t)^d) + K^p.val * V)^(1/p.conjugate) * V^(1/p.val) := by
  let e := 1 - 2/p.val
  have he : e < 0 := sub_neg.mpr ((lt_div_iff₀ p.pos).2 (by simpa only [one_mul] using hp))
  have he₁ : -1 < e := by
    have h := (div_lt_iff₀ p.pos).2 (show 2 < 2*p.val by linarith only [p.one_lt])
    dsimp [e]
    linarith
  let k := ν * (-e) / 2
  have hk : 0 < k := div_pos (mul_pos hν (neg_pos.mpr he)) (by norm_num)
  have heplus : 0 < e + 1 := by linarith
  obtain ⟨C, hC, hc⟩ := exists_dgv_weighted_caccioppoli p hp hν hΛ he he₁
  refine ⟨((max (1/(e+1)) C)/k)^(1/p.conjugate), by positivity, ?_⟩
  intro n A _ D a c s t u G hD hb has hst htc hu hE P hP hn ξ hξ hcξ hsξ hξ01 K hK hξK v d V
  let μx := spatialMeasure D
  let μt := volume.restrict (Ioo s t)
  let μ := cylinderMeasure D s t
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (μx.prod μt))
  have hsub : μ ≤ cylinderMeasure D a c :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo has htc.le) le_rfl)
  have hum := (hE.value_memLp.mono_measure hsub).integrable p.q_one_lt.le
  have hd : d = e + 1 := by dsimp [d,e]; ring
  have hd1 : d ≤ 1 := by rw [hd]; linarith
  have heq : e - 1 = -(2/p.val) := by dsimp [e]; ring
  have hVi := integrable_shifted_sublinear_power hum hd1
  have hv (z : Space n × ℝ) : 1 ≤ v z := le_max_right _ _
  have hV0 : 0 ≤ V := integral_nonneg (fun z => Real.rpow_nonneg (zero_le_one.trans (hv z)) _)
  let W := ∫ x in D, v (x,t)^d
  have hW0 : 0 ≤ W := integral_nonneg (fun x => Real.rpow_nonneg (zero_le_one.trans (hv (x,t))) _)
  obtain ⟨hGi, hXi, hest⟩ := hc A hD hb has hst htc hu hE P hP hn hξ hcξ hsξ hξ01
  simp only [← hd, heq] at hGi hest
  have hX : (∫ z, v z^(e+p.val-1) * ‖smoothSpatialGradient ξ z.1‖^p.val ∂μ) ≤ K^p.val * V := by
    rw [← integral_const_mul]
    apply integral_mono_ae hXi (hVi.const_mul _)
    filter_upwards with z
    have hvexp := Real.rpow_le_rpow_of_exponent_le (hv z)
      (show e+p.val-1 ≤ d by rw [hd]; linarith)
    exact (mul_le_mul hvexp (Real.rpow_le_rpow (norm_nonneg _) (hξK z.1) p.pos.le)
      (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (zero_le_one.trans (hv z)) _)).trans_eq (mul_comm _ _)
  have hconst : 0 ≤ max (1/(e+1)) C := hC.trans (le_max_right _ _)
  have hbnd : (∫ z, ξ z.1^2 * v z^(-(2/p.val)) * ‖G z‖^p.val ∂μ) ≤
      ((max (1/(e+1)) C)/k) * (W + K^p.val * V) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hk).2
    rw [mul_comm _ k]
    change k * (∫ z, ξ z.1^2 * v z^(-(2/p.val)) * ‖G z‖^p.val ∂μ) ≤
      max (1/(e+1)) C * (W + K^p.val * V)
    apply hest.trans
    have haug : W/d + C * (∫ z, v z^(e+p.val-1) * ‖smoothSpatialGradient ξ z.1‖^p.val ∂μ) ≤
        W/(e+1) + C * (K^p.val * V) := by
      exact add_le_add (by rw [hd]) (mul_le_mul_of_nonneg_left hX hC)
    apply haug.trans
    rw [mul_add, div_eq_mul_inv, mul_comm W, ← one_div]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hW0)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hh := dgv_gradient_holder p (μ := μ) (ξ := fun z => ξ z.1) (v := v) (g := fun z => ‖G z‖)
    (fun z => (hξ01 z.1).1) (fun z => zero_lt_one.trans_le (hv z)) (fun _ => norm_nonneg _)
    hGi hVi
  refine hh.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (integral_nonneg (fun z => by positivity)) hbnd
      (one_div_nonneg.mpr (Real.HolderConjugate.conjExponent p.one_lt).symm.pos.le))
    (Real.rpow_nonneg hV0 _)) |>.trans_eq ?_
  rw [Real.mul_rpow (div_nonneg hconst hk.le) (by positivity : 0 ≤ W + K^p.val * V)]

/-- The sublinear moment depends on the first moment and the measure only. -/
private theorem integral_sublinear_power_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) {v : X → ℝ}
    (hv : Integrable v μ) (hv0 : ∀ x, 0 ≤ v x) :
    (∫ x, v x^a ∂μ) ≤ (∫ x, v x ∂μ)^a * (μ.real univ)^(1-a) := by
  let p := (1-a)⁻¹
  let q := a⁻¹
  have ha' : 0 < 1-a := sub_pos.mpr ha.2
  have hpq : p.HolderConjugate q := by
    apply Real.holderConjugate_iff.mpr
    refine ⟨?_, ?_⟩
    · exact (one_lt_inv₀ ha').mpr (sub_lt_self _ ha.1)
    · simp [p, q]
  have h := integral_rpow_product_le hpq v (fun _ => 1) hv (integrable_const _) hv0 (fun _ => zero_le_one)
  simpa only [p, q, one_div, inv_inv, Real.one_rpow, mul_one, integral_const, smul_eq_mul, mul_one] using h

/-- Product cutoff for the Pi-metric cubes used in the DGV estimates. -/
private theorem exists_nested_cube_cutoff (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : Space n) {r R : ℝ}, 0 < r → r < R →
    ∃ ξ : Space n → ℝ, ContDiff ℝ ∞ ξ ∧ HasCompactSupport ξ ∧ tsupport ξ ⊆ Metric.ball y R ∧
      (∀ x, 0 ≤ ξ x ∧ ξ x ≤ 1) ∧ (∀ x ∈ Metric.ball y r, ξ x = 1) ∧
      (∀ x, ‖smoothSpatialGradient ξ x‖ ≤ C/(R-r)) := by
  obtain ⟨L, hL, hder⟩ := Analysis.exists_nonneg_bound_abs_deriv_smoothTransition
  let L' := Real.toNNReal L
  have hL' : (L' : ℝ) = L := Real.coe_toNNReal _ hL
  have hσ : LipschitzWith L' Real.smoothTransition :=
    FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound
      (Real.smoothTransition.contDiff (n := (1 : ℕ∞))) hder
  refine ⟨4*(L+1)*((n:ℝ)+1)^2, by positivity, ?_⟩
  intro y r R hr hR
  let d := (R-r)/2
  have hd : 0 < d := half_pos (sub_pos.mpr hR)
  let c := r+d
  have hc : 0 < c := add_pos hr hd
  have hcR : c < R := by dsimp [c,d]; linarith
  let f (i : Fin n) (x : Space n) := Real.smoothTransition ((c-(x i-y i))/d) *
    Real.smoothTransition ((c+(x i-y i))/d)
  let ξ (x : Space n) := ∏ i : Fin n, f i x
  have hf (i : Fin n) : ContDiff ℝ ∞ (f i) := by
    dsimp only [f]
    refine (Real.smoothTransition.contDiff.comp ?_).mul (Real.smoothTransition.contDiff.comp ?_)
    · exact (contDiff_const.sub ((contDiff_apply ℝ (fun _ : Fin n => ℝ) i).sub contDiff_const)).div_const _
    · exact (contDiff_const.add ((contDiff_apply ℝ (fun _ : Fin n => ℝ) i).sub contDiff_const)).div_const _
  have hξ : ContDiff ℝ ∞ ξ := contDiff_prod (fun i _ => hf i)
  have hf01 (i : Fin n) (x : Space n) : 0 ≤ f i x ∧ f i x ≤ 1 := by
    dsimp only [f]
    exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  have hs : tsupport ξ ⊆ Metric.closedBall y c := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    apply (dist_pi_le_iff hc.le).2
    intro i
    rw [Real.dist_eq]
    by_contra! h
    have hz : f i x = 0 := by
      rcases le_or_gt 0 (x i - y i) with hsign | hsign
      · rw [abs_of_nonneg hsign] at h
        have hle : (c-(x i-y i))/d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
        simp only [f, Real.smoothTransition.zero_of_nonpos hle, zero_mul]
      · rw [abs_of_neg hsign] at h
        have hle : (c+(x i-y i))/d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
        simp only [f, Real.smoothTransition.zero_of_nonpos hle, mul_zero]
    exact hx (Finset.prod_eq_zero (Finset.mem_univ i) hz)
  have hξ01 (x : Space n) : 0 ≤ ξ x ∧ ξ x ≤ 1 :=
    ⟨Finset.prod_nonneg (fun i _ => (hf01 i x).1),
      Finset.prod_le_one₀ (fun i _ => (hf01 i x).1) (fun i _ => (hf01 i x).2)⟩
  refine ⟨ξ, hξ, (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport ξ) hs,
    hs.trans (Metric.closedBall_subset_ball hcR), hξ01, ?_, ?_⟩
  · intro x hx
    apply Finset.prod_eq_one
    intro i _
    have hi := (dist_pi_lt_iff hr).1 hx i
    rw [Real.dist_eq] at hi
    have hi' := abs_lt.mp hi
    have h₁ : 1 ≤ (c-(x i-y i))/d := (le_div_iff₀ hd).2 (by dsimp [c]; linarith)
    have h₂ : 1 ≤ (c+(x i-y i))/d := (le_div_iff₀ hd).2 (by dsimp [c]; linarith)
    simp only [f, Real.smoothTransition.one_of_one_le h₁, Real.smoothTransition.one_of_one_le h₂, mul_one]
  let K := 2*L/d
  have hK0 : 0 ≤ K := div_nonneg (mul_nonneg (by norm_num) hL) hd.le
  have hfd (i : Fin n) (x z : Space n) : |f i x - f i z| ≤ K * dist x z := by
    have harg (sgn : ℝ) (hh : |sgn| = 1) :
        dist ((c+sgn*(x i-y i))/d) ((c+sgn*(z i-y i))/d) ≤ dist x z / d := by
      rw [Real.dist_eq, ← sub_div, show c+sgn*(x i-y i) - (c+sgn*(z i-y i)) = sgn*(x i-z i) by ring,
        abs_div, abs_of_pos hd, abs_mul, hh, one_mul, ← Real.dist_eq]
      exact div_le_div_of_nonneg_right (dist_le_pi_dist x z i) hd.le
    have hminus := (hσ.dist_le_mul ((c-(x i-y i))/d) ((c-(z i-y i))/d))
    have hplus := (hσ.dist_le_mul ((c+(x i-y i))/d) ((c+(z i-y i))/d))
    rw [hL', Real.dist_eq] at hminus hplus
    have hb₁ : |Real.smoothTransition ((c-(x i-y i))/d) - Real.smoothTransition ((c-(z i-y i))/d)| ≤
        L*(dist x z/d) := hminus.trans (mul_le_mul_of_nonneg_left
          (by simpa only [neg_one_mul, sub_eq_add_neg] using harg (-1) (by norm_num)) hL)
    have hb₂ := hplus.trans (mul_le_mul_of_nonneg_left
      (by simpa only [one_mul] using harg 1 (by norm_num)) hL)
    dsimp only [f]
    set A := Real.smoothTransition ((c-(x i-y i))/d)
    set B := Real.smoothTransition ((c+(x i-y i))/d)
    set A' := Real.smoothTransition ((c-(z i-y i))/d)
    set B' := Real.smoothTransition ((c+(z i-y i))/d)
    rw [show A*B-A'*B' = (A-A') * B + A'*(B-B') by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _),
      abs_of_nonneg (Real.smoothTransition.nonneg _)]
    calc
      _ ≤ L*(dist x z/d)*1 + 1*(L*(dist x z/d)) := add_le_add
        (mul_le_mul hb₁ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (by positivity))
        (mul_le_mul (Real.smoothTransition.le_one _) hb₂ (abs_nonneg _) zero_le_one)
      _ = K*dist x z := by dsimp [K]; ring
  have hxLip : LipschitzWith (Real.toNNReal ((n:ℝ)*K)) ξ := by
    apply LipschitzWith.of_dist_le_mul
    intro x z
    rw [Real.dist_eq, Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) hK0)]
    have hprod (S : Finset (Fin n)) :
        |(∏ i ∈ S, f i x) - ∏ i ∈ S, f i z| ≤ (S.card:ℝ)*K*dist x z := by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | @insert i S hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
        rw [show f i x * (∏ j ∈ S, f j x) - f i z * (∏ j ∈ S, f j z) =
          (f i x - f i z) * (∏ j ∈ S, f j x) + f i z * ((∏ j ∈ S, f j x) - (∏ j ∈ S, f j z)) by ring]
        apply (abs_add_le ..).trans
        rw [abs_mul, abs_mul, abs_of_nonneg (Finset.prod_nonneg (fun j _ => (hf01 j x).1)),
          abs_of_nonneg (hf01 i z).1]
        calc
          _ ≤ K*dist x z*1 + 1*((S.card:ℝ)*K*dist x z) := add_le_add
            (mul_le_mul (hfd i x z) (Finset.prod_le_one₀ (fun j _ => (hf01 j x).1)
              (fun j _ => (hf01 j x).2)) (Finset.prod_nonneg (fun j _ => (hf01 j x).1)) (by positivity))
            (mul_le_mul (hf01 i z).2 ih (abs_nonneg _) zero_le_one)
          _ = _ := by ring
    simpa only [ξ, Finset.card_univ, Fintype.card_fin] using hprod Finset.univ
  intro x
  have hDx : ‖fderiv ℝ ξ x‖ ≤ (n:ℝ)*K := by
    simpa only [Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) hK0)] using
      (norm_fderiv_le_of_lipschitz (x₀ := x) ℝ hxLip)
  calc
    ‖smoothSpatialGradient ξ x‖ ≤ ∑ i : Fin n, |fderiv ℝ ξ x (FunctionSpaces.Internal.basisVec i)| :=
      FunctionSpaces.Internal.norm_ofVec_le_sum_abs _
    _ ≤ ∑ _ : Fin n, (n:ℝ)*K := by
      apply Finset.sum_le_sum
      intro i _
      have hdir : ‖FunctionSpaces.Internal.basisVec i‖ ≤ 1 := by
        simp [FunctionSpaces.Internal.basisVec, Pi.norm_single]
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ ξ x).le_opNorm _).trans
        ((mul_le_mul hDx hdir (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [K,d]
      rw [div_div_eq_mul_div, ← mul_div_assoc, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hR.le)
      have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith only [mul_nonneg hL hn, sq_nonneg (n:ℝ), hL, hn]

/-- The linear cutoff balances on two identified time slices. On the gradient
support of the mass cutoff the larger energy cutoff is one. -/
private theorem abs_cutoff_mass_sub_le {n : ℕ} {p : Exponent}
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {a c s t : ℝ} (has : a ≤ s) (htc : t < c)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a c) u G)
    (hE : HasEnergyOn p D a c u G)
    (P : HPath D s t) (hP : ∀ τ, IsIdentifiedSlice u P τ)
    {η ξ : Space n → ℝ} (hη : ContDiff ℝ ∞ η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ D) (hη0 : ∀ x, 0 ≤ η x)
    (hξ : Continuous ξ) (hξ01 : ∀ x, 0 ≤ ξ x ∧ ξ x ≤ 1)
    (hplateau : ∀ x, smoothSpatialGradient η x ≠ 0 → ξ x = 1)
    {K : ℝ} (hK : 0 ≤ K) (hgrad : ∀ x, ‖smoothSpatialGradient η x‖ ≤ K)
    (τ₁ τ₂ : ClosedTime s t) :
    |(∫ x in D, η x * u (x,τ₁)) - ∫ x in D, η x * u (x,τ₂)| ≤
      Λ*K * (∫ z, ξ z.1^(2/p.conjugate) * ‖G z‖^(p.val-1) ∂cylinderMeasure D s t) := by
  let μx := spatialMeasure D
  let μt := volume.restrict (Ioo s t)
  let μ := cylinderMeasure D s t
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (μx.prod μt))
  let V := fun z : Space n × ℝ => ξ z.1^(2/p.conjugate) * ‖G z‖^(p.val-1)
  have hV0 (z : Space n × ℝ) : 0 ≤ V z :=
    mul_nonneg (Real.rpow_nonneg (hξ01 z.1).1 _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hΛ : 0 < Λ := IsPStructure.Λ_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)
  have hsub : μ ≤ cylinderMeasure D a c :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo has htc.le) le_rfl)
  have hG := hE.gradient_memLp.mono_measure hsub
  have hGpow : Integrable (fun z => ‖G z‖ ^ p.val) μ := by
    simpa only [p.q_toReal] using hG.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hq : 0 ≤ 2/p.conjugate :=
    div_nonneg (by norm_num) (Real.HolderConjugate.conjExponent p.one_lt).symm.pos.le
  have hVi : Integrable V μ := by
    refine ((integrable_const 1).add hGpow).mono' ?_ ?_
    · apply AEStronglyMeasurable.mul
      · exact (((Real.continuous_rpow_const hq).comp hξ).comp continuous_fst).aestronglyMeasurable
      · exact ((Real.continuous_rpow_const (sub_nonneg.mpr p.one_lt.le)).comp_aestronglyMeasurable hG.aestronglyMeasurable.norm)
    · filter_upwards with z
      rw [Real.norm_of_nonneg (hV0 z)]
      have hξp := Real.rpow_le_one (hξ01 z.1).1 (hξ01 z.1).2 hq
      change ξ z.1^(2/p.conjugate) * ‖G z‖^(p.val-1) ≤ 1 + ‖G z‖^p.val
      apply (mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) hξp).trans
      rcases le_or_gt 1 ‖G z‖ with h | h
      · exact (Real.rpow_le_rpow_of_exponent_le h (sub_le_self _ zero_le_one)).trans
          (le_add_of_nonneg_left zero_le_one)
      · exact (Real.rpow_le_one (norm_nonneg _) h.le (sub_nonneg.mpr p.one_lt.le)).trans
          (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
  have hord (l r : ClosedTime s t) (hlr : l.val < r.val) :
      |(∫ x in D, η x * u (x,r)) - ∫ x in D, η x * u (x,l)| ≤ Λ*K*(∫ z, V z ∂μ) := by
    let P' := Equation.LocalEnergy.Weak.Trace.restrictPath P l.property.1 r.property.2
    have hP' (q : ClosedTime l.val r.val) : IsIdentifiedSlice u P' q :=
      hP (Equation.LocalEnergy.Weak.Trace.closedWindowInclusion l.property.1 r.property.2 q)
    let μ' := cylinderMeasure D l.val r.val
    have hsub' : μ' ≤ μ :=
      Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo l.property.1 r.property.2) le_rfl)
    have hμ' : μ' ≤ volume := by
      rw [show μ' = volume.restrict (spaceTimeCylinder D l.val r.val) from Measure.prod_restrict _ _]
      exact Measure.restrict_le_self
    have hN : ContDiff ℝ 1 (fun _ : ℝ => (1 : ℝ)) := contDiff_const
    have hJ : ContDiff ℝ 1 (id : ℝ → ℝ) := contDiff_id
    have hder (b : ℝ) : HasDerivAt id 1 b := hasDerivAt_id b
    obtain ⟨hFi, hbal⟩ := renormalized_cutoff_balance hD hb (has.trans l.property.1) hlr
      (r.property.2.trans_lt htc) (ν := ν) (Λ := Λ) hu hE P' hP' hη hcη hsη hη0 hN hJ hder rfl
      (fun _ => zero_le_one) (fun _ => le_rfl) (L := 0) (fun _ => by rw [deriv_const, abs_zero])
    simp only [id_eq, deriv_const, mul_zero, zero_smul, one_smul, zero_add] at hFi hbal
    rw [hbal, abs_neg]
    calc
      _ ≤ ∫ z, ‖inner ℝ (A z (G z)) (smoothSpatialGradient η z.1)‖ ∂μ' :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ z, Λ*K*V z ∂μ' := by
        apply integral_mono_ae hFi.norm ((hVi.mono_measure hsub').const_mul _)
        filter_upwards [ae_mono hμ' (IsPStructure.growth (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))] with z hz
        by_cases h : smoothSpatialGradient η z.1 = 0
        · rw [h, inner_zero_right, norm_zero]
          exact mul_nonneg (mul_nonneg hΛ.le hK) (hV0 z)
        · rw [Real.norm_eq_abs]
          have hpz := (abs_real_inner_le_norm (A z (G z)) (smoothSpatialGradient η z.1)).trans
            (mul_le_mul (hz _) (hgrad _) (norm_nonneg _) (by positivity))
          simpa only [V, hplateau _ h, Real.one_rpow, one_mul, mul_right_comm Λ K] using hpz
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_mono_measure hsub' (ae_of_all _ hV0) hVi)
          (mul_nonneg hΛ.le hK)
  rcases lt_trichotomy τ₁.val τ₂.val with h | h | h
  · rw [abs_sub_comm]
    exact hord τ₁ τ₂ h
  · have h' : τ₁ = τ₂ := Subtype.ext h
    rw [h', sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg hΛ.le hK) (integral_nonneg hV0)
  · exact hord τ₂ τ₁ h

/-- On the unit time interval the moments of the shifted state are bounded
by the same first moment bound on the identified slices. -/
private theorem unit_shifted_moment_bound {n : ℕ} {D : Set (Space n)}
    (hb : Bornology.IsBounded D) {u : Space n × ℝ → ℝ}
    (P : HPath D 0 1) (hP : ∀ τ, IsIdentifiedSlice u P τ)
    (hu : Integrable u (cylinderMeasure D 0 1))
    (hpos : ∀ᵐ z ∂cylinderMeasure D 0 1, 0 ≤ u z)
    {B S d : ℝ} (hB : 0 ≤ B) (hS : 0 ≤ S) (hd : d ∈ Ioo (0 : ℝ) 1)
    (hvol : volume.real D ≤ B)
    (hSupper : ∀ τ : ClosedTime 0 1, realSliceMass D u τ ≤ S) :
    let v := fun z => max (u z + 1) 1
    (∀ τ : ClosedTime 0 1, (∫ x in D, v (x,τ)^d) ≤ (S+B)^d * B^(1-d)) ∧
      (∫ z, v z^d ∂cylinderMeasure D 0 1) ≤ (S+B)^d * B^(1-d) := by
  intro v
  let μx := spatialMeasure D
  let μt := volume.restrict (Ioo (0:ℝ) 1)
  let μ := cylinderMeasure D 0 1
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (μx.prod μt))
  have hμx : μx.real univ = volume.real D := by simp [μx, spatialMeasure, Measure.real]
  have hμt : μt.real univ = 1 := by simp [μt, Measure.real, Real.volume_Ioo]
  have hμ : μ.real univ = volume.real D := by
    change (μx.prod μt).real univ = _
    have hp : (μx.prod μt).real (univ ×ˢ univ) = μx.real univ * μt.real univ := by
      simp only [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
    rw [← Set.univ_prod_univ, hp, hμx, hμt, mul_one]
  have hnorm := nonneg_identified_slices hb (by norm_num) P hP hpos
  have hsli (τ : ClosedTime 0 1) : Integrable (fun x => v (x,τ.val)) μx :=
    integrable_shifted_sublinear_power ((Lp.memLp (P τ)).integrable (by norm_num) |>.congr (hP τ).symm)
      (b := 1) le_rfl |>.congr (ae_of_all _ (fun x => Real.rpow_one _))
  have hmass (τ : ClosedTime 0 1) : (∫ x, v (x,τ.val) ∂μx) ≤ S+B := by
    have huτ := (Lp.memLp (P τ)).integrable (by norm_num) |>.congr (hP τ).symm
    have h := integral_congr_ae (μ := μx) (f := fun x => v (x,τ.val))
      (g := fun x => u (x,τ.val)+1) (by
        filter_upwards [hnorm τ] with x hx
        exact max_eq_left (le_add_of_nonneg_left hx))
    rw [h, integral_add huτ (integrable_const 1), integral_const, smul_eq_mul, mul_one, hμx]
    exact add_le_add (hSupper τ) hvol
  refine ⟨fun τ => (integral_sublinear_power_le hd (hsli τ) (fun x => zero_le_one.trans (le_max_right _ _))).trans
    (mul_le_mul (Real.rpow_le_rpow (integral_nonneg (fun _ => zero_le_one.trans (le_max_right _ _)))
      (hmass τ) hd.1.le) (Real.rpow_le_rpow (by positivity) (hμx ▸ hvol) (by linarith [hd.2]))
      (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (add_nonneg hS hB) _)), ?_⟩
  have hvi : Integrable v μ :=
    (integrable_shifted_sublinear_power hu (b := 1) le_rfl).congr (ae_of_all _ (fun _ => Real.rpow_one _))
  have hmassμ : (∫ z, v z ∂μ) ≤ S+B := by
    change (∫ z, v z ∂μx.prod μt) ≤ S+B
    rw [integral_prod_symm _ hvi]
    have h := integral_mono_ae hvi.integral_prod_right (integrable_const (S+B)) (μ := μt) (f := fun t => ∫ x, v (x,t) ∂μx) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := volume)] with r hr
      exact hmass ⟨r, Ioo_subset_Icc_self hr⟩)
    simpa only [integral_const, smul_eq_mul, hμt, one_mul] using h
  exact (integral_sublinear_power_le hd hvi (fun _ => zero_le_one.trans (le_max_right _ _))).trans
    (mul_le_mul (Real.rpow_le_rpow (integral_nonneg (fun _ => zero_le_one.trans (le_max_right _ _)))
      hmassμ hd.1.le) (Real.rpow_le_rpow (by positivity) (hμ ▸ hvol) (by linarith [hd.2]))
      (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (add_nonneg hS hB) _))

/-- The sublinear error can be absorbed at any prescribed positive rate.
The inverse-gap loss is determined by the exponent. -/
private theorem sublinear_radius_absorption {d b C ε : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1)
    (hC : 0 < C) (hε : 0 < ε) :
    ∀ {g x : ℝ}, 0 < g → 0 ≤ x →
      C*g^(-b)*x^d ≤ ε*x +
        C*(C/ε)^(d/(1-d))*g^(-(b/(1-d))) := by
  intro g x hg hx
  let A := C*g^(-b)
  have hA : 0 < A := mul_pos hC (Real.rpow_pos_of_pos hg _)
  have hd' : 0 < 1-d := sub_pos.mpr hd.2
  let T := (A/ε)^(1/(1-d))
  have hT : 0 < T := Real.rpow_pos_of_pos (div_pos hA hε) _
  have hTp : T^(1-d) = A/ε := by
    dsimp [T]
    rw [← Real.rpow_mul (div_pos hA hε).le, one_div_mul_cancel hd'.ne', Real.rpow_one]
  have hval : A*T^d = C*(C/ε)^(d/(1-d))*g^(-(b/(1-d))) := by
    dsimp only [T]
    rw [← Real.rpow_mul (div_pos hA hε).le, one_div_mul_eq_div]
    have hAeq : A/ε = C/ε*g^(-b) := by dsimp [A]; ring
    rw [hAeq, Real.mul_rpow (div_pos hC hε).le (Real.rpow_nonneg hg.le _), ← Real.rpow_mul hg.le]
    dsimp only [A]
    calc
      _ = C*(C/ε)^(d/(1-d)) * (g^(-b) * g^(-b * (d/(1-d)))) := by ring
      _ = _ := by
        rw [← Real.rpow_add hg]
        congr 2
        field_simp [hd'.ne']
        ring
  rcases le_or_gt x T with h | h
  · have hi := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx h hd.1.le) hA.le
    rw [hval] at hi
    exact hi.trans (le_add_of_nonneg_left (mul_nonneg hε.le hx))
  · have hx' : 0 < x := hT.trans h
    have hh := Real.rpow_le_rpow hT.le h.le hd'.le
    rw [hTp, div_le_iff₀ hε] at hh
    have hi := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hx d)
    have hpow : x^(1-d)*x^d = x := by rw [← Real.rpow_add hx', sub_add_cancel, Real.rpow_one]
    have hright : x^(1-d)*ε*x^d = ε*x := by rw [mul_comm _ ε, mul_assoc, hpow]
    rw [hright] at hi
    exact hi.trans (le_add_of_nonneg_right (by positivity))

/-- The normalized structural mass-transfer error before the radius iteration. -/
private theorem exists_unit_mass_cutoff_error (p : Exponent) (hp : p.val < 2)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (A : StructureOperator n) [IsPStructure p ν Λ A]
      {D : Set (Space n)} {c : ℝ} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n},
      IsOpen D → Bornology.IsBounded D → 1 < c →
      PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D 0 c) u G →
      HasEnergyOn p D 0 c u G →
      (P : HPath D 0 1) → (∀ τ, IsIdentifiedSlice u P τ) →
      (∀ᵐ z ∂cylinderMeasure D 0 1, 0 ≤ u z) →
      ∀ {η ξ : Space n → ℝ}, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ D →
      (∀ x, 0 ≤ η x) → ContDiff ℝ ∞ ξ → HasCompactSupport ξ → tsupport ξ ⊆ D →
      (∀ x, 0 ≤ ξ x ∧ ξ x ≤ 1) →
      (∀ x, smoothSpatialGradient η x ≠ 0 → ξ x = 1) →
      ∀ {K B S : ℝ}, 0 ≤ K → 0 ≤ B → 0 ≤ S → volume.real D ≤ B →
      (∀ x, ‖smoothSpatialGradient η x‖ ≤ K) →
      (∀ x, ‖smoothSpatialGradient ξ x‖ ≤ K) →
      (∀ τ : ClosedTime 0 1, realSliceMass D u τ ≤ S) →
      ∀ τ₁ τ₂ : ClosedTime 0 1,
      |(∫ x in D, η x * u (x,τ₁)) - ∫ x in D, η x * u (x,τ₂)| ≤
        C*K*(1+K^p.val)^(1/p.conjugate)*((S+B)^(2-2/p.val)*B^(1-(2-2/p.val))) := by
  obtain ⟨C, hC, hgradient⟩ := exists_dgv_gradient_bound p hp hν hΛ
  refine ⟨Λ*C, mul_nonneg hΛ.le hC, ?_⟩
  intro n A _ D c u G hD hb hc hu he P hP hn η ξ hη hcη hsη hη0 hξ hcξ hsξ hξ01 hplateau
    K B S hK hB hS hvol hηK hξK hSupper τ₁ τ₂
  let d := 2-2/p.val
  have hd : d ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · exact sub_pos.mpr ((div_lt_iff₀ p.pos).2 (by linarith only [p.one_lt]))
    · exact (sub_lt_iff_lt_add).2 (by
        have h := (lt_div_iff₀ p.pos).2 (show 1*p.val < 2 by simpa only [one_mul] using hp)
        linarith only [h])
  let μ := cylinderMeasure D 0 1
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) 1)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((spatialMeasure D).prod (volume.restrict (Ioo (0:ℝ) 1))))
  let v := fun z => max (u z + 1) 1
  let V := ∫ z, v z^d ∂μ
  let W := ∫ x in D, v (x,1)^d
  let H := (S+B)^d * B^(1-d)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hsub : μ ≤ cylinderMeasure D 0 c := Measure.prod_mono le_rfl
    (Measure.restrict_mono (Ioo_subset_Ioo_right hc.le) le_rfl)
  obtain ⟨hW, hV⟩ := unit_shifted_moment_bound hb P hP
    ((he.value_memLp.mono_measure hsub).integrable p.q_one_lt.le) hn hB hS hd hvol hSupper
  have hWV : W + K^p.val * V ≤ (1+K^p.val)*H := by
    rw [add_mul, one_mul]
    exact add_le_add (hW ⟨1, by norm_num⟩) (mul_le_mul_of_nonneg_left hV (by positivity))
  have hV0 : 0 ≤ V := integral_nonneg (fun _ => Real.rpow_nonneg (by positivity) _)
  have hW0 : 0 ≤ W := integral_nonneg (fun _ => Real.rpow_nonneg (by positivity) _)
  have hq : 0 < p.conjugate := (Real.HolderConjugate.conjExponent p.one_lt).symm.pos
  have hsum : 1/p.conjugate + 1/p.val = 1 := by
    have hh := (Real.HolderConjugate.conjExponent p.one_lt).inv_add_inv_eq_one
    change p.val⁻¹ + p.conjugate⁻¹ = 1 at hh
    simpa only [one_div, add_comm] using hh
  have hbnd := abs_cutoff_mass_sub_le hD hb (le_refl (0 : ℝ)) hc (ν := ν) (Λ := Λ)
    hu he P hP hη hcη hsη hη0 hξ.continuous hξ01 hplateau hK hηK τ₁ τ₂
  refine hbnd.trans (mul_le_mul_of_nonneg_left
    (hgradient A hD hb le_rfl (by norm_num) hc hu he P hP hn hξ hcξ hsξ hξ01 K hK hξK)
    (mul_nonneg hΛ.le hK)) |>.trans ?_
  change Λ * K * (C * (W+K^p.val*V)^(1/p.conjugate) * V^(1/p.val)) ≤
    Λ*C*K*(1+K^p.val)^(1/p.conjugate)*H
  calc
    _ ≤ Λ * K * (C * ((1+K^p.val)*H)^(1/p.conjugate) * H^(1/p.val)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hWV (one_div_nonneg.mpr hq.le)) hC)
          (Real.rpow_le_rpow hV0 hV (one_div_nonneg.mpr p.pos.le)) (by positivity) (by positivity))
        (mul_nonneg hΛ.le hK)
    _ = _ := by
      rw [Real.mul_rpow (by positivity : 0 ≤ 1 + K^p.val) hH]
      calc
        _ = Λ*C*K*(1+K^p.val)^(1/p.conjugate)*(H^(1/p.conjugate)*H^(1/p.val)) := by ring
        _ = _ := by rw [← Real.rpow_add' hH (by rw [hsum]; exact one_ne_zero), hsum, Real.rpow_one]

open Regularity.Internal.LocalEnergy.Moser.Iteration (exists_hole_filling_ratio radius_hole_filling)

private theorem slice_integrable_of_path {n : ℕ} {D : Set (Space n)} {s t : ℝ}
    (hb : Bornology.IsBounded D) {u : Space n × ℝ → ℝ}
    (P : HPath D s t) (hP : ∀ τ, IsIdentifiedSlice u P τ) (τ : ClosedTime s t) :
    IntegrableOn (fun x => u (x,τ)) D := by
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  exact ((Lp.memLp (P τ)).integrable (by norm_num)).congr (hP τ).symm

/-- The integral Harnack argument on the unit cube and unit time interval. -/
private theorem exists_unit_mass_comparison (n : ℕ) (p : Exponent) (hp : p.val < 2)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ),
      PParabolic.Coefficient.IsWeakSolution p A U u →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) → HasLocalL2Path U u →
      closure (Metric.ball (0 : Space n) 2) ×ˢ Icc (0:ℝ) 1 ⊆ U →
      ∀ τ₁ τ₂ : ClosedTime 0 1,
      realSliceMass (Metric.ball (0 : Space n) 1) u τ₁ ≤
        γ*(realSliceMass (Metric.ball (0 : Space n) 2) u τ₂ + 1) := by
  obtain ⟨K, hK, hcut⟩ := exists_nested_cube_cutoff n
  obtain ⟨C, hC, herror⟩ := exists_unit_mass_cutoff_error p hp hν hΛ
  let d := 2-2/p.val
  have hd : d ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · exact sub_pos.mpr ((div_lt_iff₀ p.pos).2 (by linarith only [p.one_lt]))
    · exact (sub_lt_iff_lt_add).2 (by
        have h := (lt_div_iff₀ p.pos).2 (show 1*p.val < 2 by simpa only [one_mul] using hp)
        linarith only [h])
  let D (r : ℝ) := Metric.ball (0 : Space n) r
  let B := volume.real (D 2) + 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos measureReal_nonneg zero_lt_one
  let q := p.conjugate
  have hq : 0 < q := (Real.HolderConjugate.conjExponent p.one_lt).symm.pos
  have heq : p.val * (1/q) = p.val-1 := by
    have hh : (p.val-1)*q = p.val := (Real.HolderConjugate.conjExponent p.one_lt).sub_one_mul_conj
    field_simp [hq.ne']
    linarith only [hh]
  let F := C*(2*K)*(1+(2*K)^p.val)^(1/q)*B^(1-d)+1
  have hF : 0 < F := by dsimp [F]; positivity
  let b := p.val/(1-d)
  have hb : 0 < b := div_pos p.pos (sub_pos.mpr hd.2)
  obtain ⟨ratio, hω0, hω1, hω⟩ := exists_hole_filling_ratio (theta := 1/2) (by norm_num) (by norm_num) hb
  let C₀ := F*(F/(1/2))^(d/(1-d))
  let C₁ := C₀*(1-ratio)^(-b)/(1-(1/2)*ratio^(-b))
  have hC₁ : 0 ≤ C₁ := by
    exact div_nonneg (by dsimp [C₀]; positivity) (sub_pos.mpr hω).le
  refine ⟨2+B+C₁, by linarith, ?_⟩
  intro A _ U u hu hnonneg hL2 hroom τ₁ τ₂
  obtain ⟨G, hG⟩ := hu
  have hclosure (r : ℝ) : IsCompact (closure (D r)) := Metric.isBounded_ball.isCompact_closure
  have hGE (r R : ℝ) (hrR : r ≤ R) : D r ⊆ D R := Metric.ball_subset_ball hrR
  obtain ⟨V, I, _, hIo, hDV, hI, hVI⟩ :=
    generalized_tube_lemma (hclosure 2) (s := closure (D 2)) (t := Icc (0:ℝ) 1)
      isCompact_Icc hG.1.isOpen hroom
  have hI₁ : I ∈ 𝓝 (1:ℝ) := hIo.mem_nhds (hI (right_mem_Icc.mpr (by norm_num)))
  obtain ⟨c, hc, hct⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds hI₁)
  have hc' : 1 < c := hc
  have hroom' : closure (D 2) ×ˢ Icc (0:ℝ) c ⊆ U := by
    apply (Set.prod_mono hDV _).trans hVI
    intro x hx
    by_cases h : x ≤ 1
    · exact hI ⟨hx.1, h⟩
    · exact hct ⟨(lt_of_not_ge h).le, hx.2⟩
  have hQ (R : ℝ) (hR : R ≤ 2) : closure (D R) ×ˢ Icc (0:ℝ) 1 ⊆ U :=
    (Set.prod_mono (closure_mono (hGE _ _ hR)) subset_rfl).trans hroom
  have hQ' (R : ℝ) (hR : R ≤ 2) : closure (D R) ×ˢ Icc (0:ℝ) c ⊆ U :=
    (Set.prod_mono (closure_mono (hGE _ _ hR)) subset_rfl).trans hroom'
  have hnR (R : ℝ) (hR : R ≤ 2) : ∀ᵐ z ∂cylinderMeasure (D R) 0 1, 0 ≤ u z := by
    rw [show cylinderMeasure (D R) 0 1 = volume.restrict (spaceTimeCylinder (D R) 0 1)
      from Measure.prod_restrict _ _]
    exact ae_restrict_of_ae_restrict_of_subset
      ((Set.prod_mono subset_closure Ioo_subset_Icc_self).trans (hQ R hR)) hnonneg
  have hPaths (R : ℝ) (hR : R ≤ 2) := hL2 (D R) Metric.isOpen_ball (hclosure R) 0 1 (by norm_num) (hQ R hR)
  let S (r : ℝ) := sSup ((fun τ => realSliceMass (D r) u τ) '' Icc (0:ℝ) 1)
  have hSb (r : ℝ) (hr : r ≤ 2) : BddAbove ((fun τ => realSliceMass (D r) u τ) '' Icc (0:ℝ) 1) := by
    obtain ⟨P, hP⟩ := hPaths r hr
    let : IsFiniteMeasure (spatialMeasure (D r)) :=
      isFiniteMeasure_restrict.mpr (Metric.isBounded_ball (x := (0 : Space n)) (r := r)).measure_lt_top.ne
    have hlip : LipschitzWith 1 (id : ℝ → ℝ) := LipschitzWith.id
    have hc := continuousOn_slice_moment P hP hlip rfl (memLp_const (1 : ℝ) : MemLp (fun _ : Space n => (1:ℝ)) 2 (spatialMeasure (D r)))
    have hm : ContinuousOn (realSliceMass (D r) u) (Icc 0 1) := by
      change ContinuousOn (fun τ => ∫ x in D r, u (x,τ)) (Icc 0 1)
      simpa only [id_eq, one_mul] using hc
    exact (isCompact_Icc.image_of_continuousOn hm).bddAbove
  have hSU (r : ℝ) (hr : r ≤ 2) (τ : ClosedTime 0 1) : realSliceMass (D r) u τ ≤ S r :=
    le_csSup (hSb r hr) (mem_image_of_mem _ τ.property)
  obtain ⟨P₂, hP₂⟩ := hPaths 2 le_rfl
  have hp₂ := nonneg_identified_slices Metric.isBounded_ball (by norm_num : (0:ℝ) < 1) P₂ hP₂ (hnR 2 le_rfl)
  have hi₂ (τ : ClosedTime 0 1) := slice_integrable_of_path Metric.isBounded_ball P₂ hP₂ τ
  let J := realSliceMass (D 2) u τ₂
  have hJ : 0 ≤ J := integral_nonneg_of_ae (hp₂ τ₂)
  have hSbnd (r : ℝ) (hr : r ≤ 2) : S r ≤ S 2 := by
    apply csSup_le ⟨realSliceMass (D r) u 0, mem_image_of_mem _ (by norm_num)⟩
    rintro _ ⟨τ, hτ, rfl⟩
    let τ' : ClosedTime 0 1 := ⟨τ, hτ⟩
    exact (setIntegral_mono_set (hi₂ τ') (hp₂ τ')
      (ae_of_all _ (fun _ hx => hGE _ _ hr hx))).trans (hSU 2 le_rfl τ')
  have hS0 (r : ℝ) (hr : r ≤ 2) : 0 ≤ S r := by
    let τ : ClosedTime 0 1 := ⟨0, by norm_num⟩
    exact (integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset (hGE _ _ hr) (hp₂ τ))).trans (hSU r hr τ)
  have hrec (r R : ℝ) (hr : 1 ≤ r) (hrR : r < R) (hR : R < 2) :
      S r ≤ J + F*(R-r)^(-p.val)*(S R+B)^d := by
    let g := R-r
    have hg : 0 < g := sub_pos.mpr hrR
    have hg1 : g ≤ 1 := by dsimp [g]; linarith
    let m := (r+R)/2
    have hm : r < m := by dsimp [m]; linarith
    have hmR : m < R := by dsimp [m]; linarith
    have hr0 : 0 < r := zero_lt_one.trans_le hr
    let k := 2*K/g
    have hk : 0 < k := div_pos (by positivity) hg
    obtain ⟨η, hη, hcη, hsη, hη01, hη1, hdη⟩ := hcut 0 hr0 hm
    obtain ⟨ξ, hξ, hcξ, hsξ, hξ01, hξ1, hdξ⟩ := hcut 0 (hr0.trans hm) hmR
    have hdη' (x : Space n) : ‖smoothSpatialGradient η x‖ ≤ k :=
      (hdη x).trans_eq (by dsimp [m, k, g]; rw [show (r+R)/2-r = (R-r)/2 by ring]; field_simp [sub_ne_zero.mpr hrR.ne'])
    have hdξ' (x : Space n) : ‖smoothSpatialGradient ξ x‖ ≤ k :=
      (hdξ x).trans_eq (by dsimp [m, k, g]; rw [show R-(r+R)/2 = (R-r)/2 by ring]; field_simp [sub_ne_zero.mpr hrR.ne'])
    have hplateau (x : Space n) (hx : smoothSpatialGradient η x ≠ 0) : ξ x = 1 := by
      apply hξ1 x
      apply hsη
      by_contra h
      have hz := fderiv_of_notMem_tsupport (𝕜 := ℝ) h
      exact hx (by simp [smoothSpatialGradient, hz, HilbertVec.ofVec, Pi.zero_def])
    obtain ⟨P, hP⟩ := hPaths R hR.le
    have hE := hG.1.rawEnergy.2.2 (D R) Metric.isOpen_ball (hclosure R) 0 c
      (zero_lt_one.trans hc') (hQ' R hR.le)
    have hW := hG.restrict (Metric.isOpen_ball.prod isOpen_Ioo) (fun _ hz =>
      hQ' R hR.le ⟨subset_closure hz.1, Ioo_subset_Icc_self hz.2⟩)
    have hn' := nonneg_identified_slices Metric.isBounded_ball (by norm_num : (0:ℝ) < 1) P hP (hnR R hR.le)
    apply csSup_le ⟨realSliceMass (D r) u 0, mem_image_of_mem _ (by norm_num)⟩
    rintro _ ⟨τ, hτ, rfl⟩
    let τ' : ClosedTime 0 1 := ⟨τ, hτ⟩
    have hi (v : ClosedTime 0 1) := slice_integrable_of_path Metric.isBounded_ball P hP v
    have hηi (v : ClosedTime 0 1) : IntegrableOn (fun x => η x * u (x,v)) (D R) :=
      (hi v).mul_of_top_right (hη.continuous.memLp_of_hasCompactSupport hcη)
    have hleft : realSliceMass (D r) u τ ≤ ∫ x in D R, η x * u (x,τ) := by
      calc
        _ = ∫ x in D r, η x * u (x,τ) := setIntegral_congr_fun Metric.isOpen_ball.measurableSet
          (fun x hx => by rw [hη1 x hx, one_mul])
        _ ≤ _ := setIntegral_mono_set (hηi τ')
          ((hn' τ').mono (fun x hx => mul_nonneg (hη01 x).1 hx))
          (ae_of_all _ (fun _ hx => hGE _ _ hrR.le hx))
    have hright : (∫ x in D R, η x * u (x,τ₂)) ≤ J :=
      (integral_mono_ae (hηi τ₂) (hi τ₂) ((hn' τ₂).mono
        (fun x hx => mul_le_of_le_one_left hx (hη01 x).2))).trans
        (setIntegral_mono_set (hi₂ τ₂) (hp₂ τ₂) (ae_of_all _ (fun _ hx => hGE _ _ hR.le hx)))
    have hdiff := herror A Metric.isOpen_ball Metric.isBounded_ball hc' hW hE P hP (hnR R hR.le)
      hη hcη (hsη.trans (hGE _ _ hmR.le)) (fun x => (hη01 x).1) hξ hcξ hsξ hξ01 hplateau
      hk.le hB.le (hS0 R hR.le)
      ((measureReal_mono (hGE _ _ hR.le) Metric.isBounded_ball.measure_lt_top.ne).trans (le_add_of_nonneg_right zero_le_one))
      hdη' hdξ' (hSU R hR.le) τ' τ₂
    have hgpow : 1 + k^p.val ≤ (1+(2*K)^p.val)*g^(-p.val) := by
      rw [show k^p.val = (2*K)^p.val*g^(-p.val) by dsimp [k]; rw [Real.div_rpow (by positivity) hg.le, Real.rpow_neg hg.le, div_eq_mul_inv]]
      rw [add_mul, one_mul]
      exact add_le_add (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (neg_nonpos.mpr p.pos.le)) le_rfl
    have hcst : C*k*(1+k^p.val)^(1/q)*((S R+B)^d*B^(1-d)) ≤
        F*g^(-p.val)*(S R+B)^d := by
      calc
        _ ≤ C*k*((1+(2*K)^p.val)*g^(-p.val))^(1/q)*((S R+B)^d*B^(1-d)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (add_nonneg zero_le_one (Real.rpow_nonneg hk.le _)) hgpow (one_div_nonneg.mpr hq.le)) (mul_nonneg hC hk.le))
            (mul_nonneg (Real.rpow_nonneg (add_nonneg (hS0 R hR.le) hB.le) _) (Real.rpow_nonneg hB.le _))
        _ = (F-1)*g^(-p.val)*(S R+B)^d := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hg.le,
            neg_mul, heq, show -(p.val-1) = 1-p.val by ring]
          have he' : g⁻¹*g^(1-p.val) = g^(-p.val) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hg]
            congr 1
            ring
          dsimp only [k,F]
          rw [add_sub_cancel_right, div_eq_mul_inv]
          calc
            _ = C*(2*K)*(1+(2*K)^p.val)^(1/q)*B^(1-d) *
              (g⁻¹*g^(1-p.val))*(S R+B)^d := by ring
            _ = _ := by rw [he']
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity)) (Real.rpow_nonneg (add_nonneg (hS0 R hR.le) hB.le) _)
    have hh := (le_abs_self _).trans (hdiff.trans hcst)
    linarith only [hleft, hright, hh]
  let M := fun r => S r - 2*J - B
  have hstep (r R : ℝ) (hr : 1 ≤ r) (hrR : r < R) (hR : R < 2) :
      M r ≤ (1/2)*M R + C₀*(R-r)^(-b) := by
    have he := sublinear_radius_absorption hd hF (by norm_num : (0:ℝ) < 1/2)
      (sub_pos.mpr hrR) (add_nonneg (hS0 R hR.le) hB.le) (b := p.val)
    have h := hrec r R hr hrR hR
    dsimp only [M, C₀, b]
    linarith only [he, h]
  have hhole := radius_hole_filling (M := M) (C := C₀) (B := S 2 - 2*J - B)
    (sigma := 1) (rho := 2) (theta := 1/2) (b := b) (lambda := ratio)
    (by norm_num : (1:ℝ) < 2) (by norm_num) (by norm_num) hω0 hω1 hω
    (fun r hr => sub_le_sub_right (sub_le_sub_right (hSbnd r hr.2.le) _) _) hstep
  have hh : M 1 ≤ C₁ := by simpa only [show (2:ℝ)-1 = 1 by norm_num, Real.one_rpow, mul_one] using hhole
  have hlast := hSU 1 (by norm_num) τ₁
  dsimp only [M] at hh
  have hJmul := mul_nonneg hJ (add_nonneg hB.le hC₁)
  nlinarith only [hh, hlast, hJmul]

open Equation.LocalEnergy.Scaling (affineSpace affineSpaceTime affineSpaceHomeomorph)
open Equation.Internal.LocalEnergy.Scaling (scaledValue)

private theorem local_l2_path_affine {n : ℕ} (z₀ : Space n × ℝ) {r q h : ℝ}
    (hr : 0 < r) (hq : 0 < q) (hh : 0 < h) {U : Set (Space n × ℝ)}
    {u : Space n × ℝ → ℝ} (hu : HasLocalL2Path U u) :
    HasLocalL2Path (affineSpaceTime z₀.1 z₀.2 r h ⁻¹' U) (scaledValue z₀.1 z₀.2 r h q u) := by
  intro D hD hc a c hac hroom
  let e := affineSpaceHomeomorph z₀.1 hr
  let E := e '' D
  have he : e ⁻¹' E = D := Set.preimage_image_eq D e.injective
  have hroom' : closure E ×ˢ Icc (z₀.2+h*a) (z₀.2+h*c) ⊆ U := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    obtain ⟨x', hx', rfl⟩ := e.image_closure D ▸ hx
    let t' := (t-z₀.2)/h
    have htime : z₀.2+h*t' = t := by dsimp [t']; field_simp; ring
    have ht' : t' ∈ Icc a c := by
      refine ⟨(le_div_iff₀ hh).2 ?_, (div_le_iff₀ hh).2 ?_⟩
      · linarith only [ht.1]
      · linarith only [ht.2]
    have hz := hroom (show (x', t') ∈ closure D ×ˢ Icc a c from ⟨hx', ht'⟩)
    change (e x', z₀.2+h*t') ∈ U at hz
    rwa [htime] at hz
  obtain ⟨P, hP⟩ := hu E (e.isOpenMap _ hD) (e.image_closure D ▸ hc.image e.continuous)
    (z₀.2+h*a) (z₀.2+h*c) (add_lt_add_right (mul_lt_mul_of_pos_left hac hh) _) hroom'
  have he' : affineSpace z₀.1 r ⁻¹' E = D := he
  let Q := positiveAffinePath z₀ hr hh q hq P
  have hQ (τ : ClosedTime a c) :
      IsIdentifiedSlice (scaledValue z₀.1 z₀.2 r h q u) Q τ :=
    (isIdentifiedSlice_affine_iff z₀ hr hq hh P τ).2 (hP _)
  rw [← he']
  exact ⟨Q, hQ⟩

private theorem affine_metric_ball_preimage {n : ℕ} (y : Space n) {ρ R : ℝ} (hρ : 0 < ρ) :
    affineSpace y ρ ⁻¹' Metric.ball y (ρ*R) = Metric.ball 0 R := by
  ext x
  change dist (y+ρ • x) y < ρ*R ↔ dist x 0 < R
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le, dist_zero_right]
  exact mul_lt_mul_iff_right₀ hρ

private theorem affine_slice_mass {n : ℕ} (y : Space n) (s : ℝ) {ρ q h R : ℝ} (hρ : 0 < ρ)
    (u : Space n × ℝ → ℝ) (τ : ℝ) :
    realSliceMass (Metric.ball 0 R) (scaledValue y s ρ h q u) τ =
      q⁻¹*(ρ^n)⁻¹ * realSliceMass (Metric.ball y (ρ*R)) u (s+h*τ) := by
  rw [← affine_metric_ball_preimage y hρ]
  change (∫ x in affineSpace y ρ ⁻¹' Metric.ball y (ρ*R),
    q⁻¹ * u (affineSpace y ρ x,s+h*τ)) = _
  rw [integral_const_mul,
    Equation.Internal.LocalEnergy.Scaling.integral_affineSpace y hρ _ (fun x => u (x,s+h*τ)), mul_assoc]
  rfl

private theorem scaled_mass_radius_error (n : ℕ) {p ρ h : ℝ} (hp : p < 2)
    (hρ : 0 < ρ) (hh : 0 < h) :
    (h / ρ^p)^(1/(2-p))*ρ^n = (h / ρ^((n:ℝ)*(p-2)+p))^(1/(2-p)) := by
  have hL : (h / ρ^p)^(1/(2-p))*ρ^n = h^(1/(2-p))*(ρ^(-p*(1/(2-p))+(n:ℝ))) := by
    rw [Real.div_rpow hh.le (Real.rpow_nonneg hρ.le _), ← Real.rpow_mul hρ.le,
      ← Real.rpow_natCast, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hρ.le,
      ← Real.rpow_add hρ, neg_mul]
  rw [hL, Real.div_rpow hh.le (Real.rpow_nonneg hρ.le _), ← Real.rpow_mul hρ.le,
    div_eq_mul_inv (h^(1/(2-p))), ← Real.rpow_neg hρ.le]
  congr 2
  field_simp [(sub_pos.mpr hp).ne']; ring

set_option linter.unusedVariables false in
/-- DGV Proposition A.1 for the homogeneous structural equation on the fitted
Pi-metric cube. The mass balance uses the identified L² sections. -/
theorem _root_.PParabolic.Coefficient.Internal.dgv_integral_harnack {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (hsing : p.val < 2)
    (ν Λ : ℝ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ)
      (hu : PParabolic.Coefficient.IsWeakSolution p A U u)
      (hnonneg : ∀ᵐ z ∂(volume.restrict U), 0 ≤ u z) (hL2 : HasLocalL2Path U u)
      (htrunc : ∀ k : ℝ, PParabolic.Coefficient.IsWeakSubsolution p A U (fun z => max (u z - k) 0) ∧
        PParabolic.Coefficient.IsWeakSubsolution p A U (fun z => max (k - u z) 0))
      (ρ : ℝ) (hρ : 0 < ρ) (y : Space n) (s t : ℝ) (hst : s < t),
      ((closure (Metric.ball y (2*ρ))) ×ˢ Icc s t) ⊆ U →
      let lam := (n : ℝ) * (p.val - 2) + p.val
      sSup ((fun τ => realSliceMass (Metric.ball y (ρ)) u τ) '' Ioo s t) ≤
        γ * sInf ((fun τ => realSliceMass (Metric.ball y (2*ρ)) u τ) '' Ioo s t) +
        γ * ((t-s) / ρ ^ lam) ^ (1 / (2 - p.val)) := by
  by_cases hdata : 0 < ν ∧ 0 < Λ
  · obtain ⟨γ, hγ, hunit⟩ := exists_unit_mass_comparison n p hsing hdata.1 hdata.2
    refine ⟨γ, hγ, ?_⟩
    intro A inst U u hu hnonneg hL2 htrunc ρ hρ y s t hst hroom lam
    let h := t-s
    have hh : 0 < h := sub_pos.mpr hst
    let q := (h / ρ^p.val)^(1/(2-p.val))
    have hq : 0 < q := Real.rpow_pos_of_pos (div_pos hh (Real.rpow_pos_of_pos hρ _)) _
    have hclock : q^(2-p.val)*ρ^p.val = h := by
      dsimp only [q]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (sub_pos.mpr hsing).ne',
        Real.rpow_one, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hρ _).ne']
    let z₀ : Space n × ℝ := (y,s)
    let e := affineSpaceTime y s ρ h
    let V := e ⁻¹' U
    let v := scaledValue y s ρ h q u
    let A' := positiveTimedAffineOperator p A z₀ ρ q h hρ hq hh
    have hfactor : positiveAffineTimeMultiplier p ρ q h hρ hq hh = 1 := by
      rw [positiveAffineTimeMultiplier_eq_affineTimeMultiplier]
      unfold affineTimeMultiplier
      rw [hclock, div_self hh.ne']
    let hA' : IsPStructure p ν Λ A' := by
      have hh' := isPStructure_timedAffineOperator (p := p) (A := A) (ν := ν) (Λ := Λ) z₀ hρ hq hh
      simpa only [hfactor, one_mul] using hh'
    have hv : PParabolic.Coefficient.IsWeakSolution p A' V v := by
      have h' := (isWeakSolution_affine_iff (p := p) (A := A) (ν := ν) (Λ := Λ)
        (U := U) (u := u) (f := 0) z₀ hρ hq hh).2 hu
      have hzero : positiveAffineSource z₀ ρ q h (0 : Space n × ℝ → ℝ) hρ hq hh = 0 := by
        funext z
        change h/q*0 = 0
        exact mul_zero _
      rw [hzero] at h'
      exact h'
    have hv0 : ∀ᵐ z ∂volume.restrict V, 0 ≤ v z := by
      have h' := (ae_affine_preimage_iff z₀ hρ hh U (fun z => 0 ≤ u z)).2 hnonneg
      exact h'.mono (fun z hz => mul_nonneg (inv_nonneg.mpr hq.le) hz)
    have hvL2 : HasLocalL2Path V v := local_l2_path_affine z₀ hρ hq hh hL2
    have hsp : affineSpace y ρ ⁻¹' closure (Metric.ball y (2*ρ)) =
        closure (Metric.ball (0 : Space n) 2) := by
      rw [mul_comm (2:ℝ) ρ]
      change (affineSpaceHomeomorph y hρ) ⁻¹' closure (Metric.ball y (ρ*2)) = _
      rw [Homeomorph.preimage_closure,
        show (affineSpaceHomeomorph y hρ) ⁻¹' Metric.ball y (ρ*2) = _ from affine_metric_ball_preimage y hρ]
    have hvroom : closure (Metric.ball (0 : Space n) 2) ×ˢ Icc (0:ℝ) 1 ⊆ V := by
      intro z hz
      apply hroom
      refine ⟨?_, ?_⟩
      · change z.1 ∈ affineSpace y ρ ⁻¹' closure (Metric.ball y (2*ρ))
        rw [hsp]
        exact hz.1
      · change s ≤ s+h*z.2 ∧ s+h*z.2 ≤ t
        have h₀ := mul_nonneg hh.le hz.2.1
        have h₁ := mul_le_of_le_one_right hh.le hz.2.2
        constructor <;> dsimp [h] at * <;> linarith
    have hbound := hunit A' V v hv hv0 hvL2 hvroom
    let κ := q*ρ^n
    have hκ : 0 < κ := mul_pos hq (pow_pos hρ n)
    have hκeq : κ = ((t-s)/ρ^lam)^(1/(2-p.val)) := scaled_mass_radius_error n hsing hρ hh
    let T (τ : ℝ) := (τ-s)/h
    have hT (τ : ℝ) (hτ : τ ∈ Ioo s t) : T τ ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hτ.1.le) hh.le,
        (div_le_one hh).2 (sub_le_sub_right hτ.2.le s)⟩
    have hTback (τ : ℝ) : s+h*T τ = τ := by dsimp [T]; field_simp [hh.ne']; ring
    have hMass (R τ : ℝ) : κ * realSliceMass (Metric.ball 0 R) v (T τ) =
        realSliceMass (Metric.ball y (ρ*R)) u τ := by
      rw [affine_slice_mass y s hρ u, hTback]
      dsimp [κ]
      field_simp [hq.ne', (pow_pos hρ n).ne']
    have hpair (τ₁ τ₂ : ℝ) (hτ₁ : τ₁ ∈ Ioo s t) (hτ₂ : τ₂ ∈ Ioo s t) :
        realSliceMass (Metric.ball y ρ) u τ₁ ≤ γ * realSliceMass (Metric.ball y (2*ρ)) u τ₂ + γ*κ := by
      have h' := mul_le_mul_of_nonneg_left (hbound ⟨T τ₁, hT _ hτ₁⟩ ⟨T τ₂, hT _ hτ₂⟩) hκ.le
      change κ * realSliceMass (Metric.ball 0 1) v (T τ₁) ≤
        κ * (γ * (realSliceMass (Metric.ball 0 2) v (T τ₂) + 1)) at h'
      rw [hMass 1 τ₁, mul_one] at h'
      calc
        _ ≤ _ := h'
        _ = γ * (κ * realSliceMass (Metric.ball 0 2) v (T τ₂)) + γ*κ := by ring
        _ = _ := by rw [hMass 2 τ₂, mul_comm ρ 2]
    have hne : (Ioo s t).Nonempty := nonempty_Ioo.mpr hst
    apply csSup_le (hne.image _)
    rintro _ ⟨τ₁, hτ₁, rfl⟩
    have hi : realSliceMass (Metric.ball y ρ) u τ₁ / γ - κ ≤
        sInf ((fun τ => realSliceMass (Metric.ball y (2*ρ)) u τ) '' Ioo s t) := by
      apply le_csInf (hne.image _)
      rintro _ ⟨τ₂, hτ₂, rfl⟩
      apply sub_le_iff_le_add.mpr
      exact (div_le_iff₀ hγ).2 (by linarith only [hpair τ₁ τ₂ hτ₁ hτ₂])
    have hfinal := (div_le_iff₀ hγ).1 (sub_le_iff_le_add.mp hi)
    rw [← hκeq]
    linarith only [hfinal]
  · refine ⟨1, zero_lt_one, ?_⟩
    intro A inst
    exact (hdata ⟨inst.ν_pos, inst.Λ_pos⟩).elim


/-- Bounded increasing multipliers for the square test on a bounded state range.
The primitive traps the square of the positive part between two nearby levels. -/
private theorem exists_square_ramp {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∃ (N J : ℝ → ℝ), ContDiff ℝ 1 N ∧ ContDiff ℝ 1 J ∧
      (∀ r, HasDerivAt J (N r) r) ∧ J 0 = 0 ∧
      (∀ r, 0 ≤ N r ∧ N r ≤ B + 1 ∧ |deriv N r| ≤ 1) ∧
      ∀ r ≤ B, let w := max r 0
        0 ≤ deriv N r ∧ N r ≤ w * deriv N r ∧ N r ≤ w ∧
          max (r - ε) 0 ≤ N r ∧ N r ^ 2 / 2 ≤ J r ∧ J r ≤ w ^ 2 / 2 := by
  let T (r : ℝ) := max 0 (min 1 (r / ε))
  let C (r : ℝ) := max 0 (min 1 (B + 1 - r))
  let d (r : ℝ) := T r * C r
  have hTc : Continuous T := continuous_const.max (continuous_const.min (continuous_id.div_const _))
  have hCc : Continuous C := continuous_const.max (continuous_const.min (continuous_const.sub continuous_id))
  have hdc : Continuous d := hTc.mul hCc
  have hT (r : ℝ) : 0 ≤ T r ∧ T r ≤ 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hC (r : ℝ) : 0 ≤ C r ∧ C r ≤ 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hd (r : ℝ) : 0 ≤ d r ∧ d r ≤ 1 :=
    ⟨mul_nonneg (hT r).1 (hC r).1, mul_le_one₀ (hT r).2 (hC r).1 (hC r).2⟩
  have hdz (r : ℝ) (hr : r ≤ 0) : d r = 0 := by
    have hz : T r = 0 := max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg hr hε.le))
    simp only [d, hz, zero_mul]
  have hdcap (r : ℝ) (hr : B + 1 ≤ r) : d r = 0 := by
    have hz : C r = 0 := max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hr))
    simp only [d, hz, mul_zero]
  have hdT (r : ℝ) (hr : r ≤ B) : d r = T r := by
    have hone : C r = 1 := by
      dsimp only [C]
      rw [min_eq_left (show 1 ≤ B + 1 - r by linarith only [hr]), max_eq_right zero_le_one]
    simp only [d, hone, mul_one]
  have hTmono : Monotone T := by
    intro x y hxy
    exact max_le_max_left _ (min_le_min_left _ (div_le_div_of_nonneg_right hxy hε.le))
  have hdone (r : ℝ) (hεr : ε ≤ r) (hr : r ≤ B) : d r = 1 := by
    rw [hdT r hr]
    exact (show max 0 (min 1 (r / ε)) = 1 by rw [min_eq_left ((le_div_iff₀ hε).2 (by simpa only [one_mul] using hεr)), max_eq_right zero_le_one])
  let N (r : ℝ) := ∫ x in (0 : ℝ)..r, d x
  have hNd (r : ℝ) : HasDerivAt N (d r) r :=
    intervalIntegral.integral_hasDerivAt_right (hdc.intervalIntegrable _ _)
      (hdc.stronglyMeasurableAtFilter volume (𝓝 r)) hdc.continuousAt
  have hNd' : deriv N = d := funext (fun r => (hNd r).deriv)
  have hNc : ContDiff ℝ 1 N := contDiff_one_iff_deriv.mpr
    ⟨fun r => (hNd r).differentiableAt, hNd'.symm ▸ hdc⟩
  have hNz (r : ℝ) (hr : r ≤ 0) : N r = 0 := by
    dsimp only [N]
    rw [intervalIntegral.integral_symm (f := d) r 0]
    have hz := intervalIntegral.integral_congr (μ := volume) (f := d) (g := fun _ => 0)
      (fun x hx => hdz x ((uIcc_of_le hr ▸ hx).2))
    rw [hz, intervalIntegral.integral_zero, neg_zero]
  have hNm : Monotone N := monotone_of_hasDerivAt_nonneg hNd fun r => (hd r).1
  have hN0 (r : ℝ) : 0 ≤ N r := (hNz (min r 0) (min_le_right _ _) ▸ hNm (min_le_left r 0))
  have hNb (r : ℝ) : N r ≤ max r 0 := by
    rcases le_or_gt r 0 with hr | hr
    · rw [hNz r hr, max_eq_right hr]
    · have h := intervalIntegral.integral_mono_on (μ := volume) hr.le
        (hdc.intervalIntegrable 0 r) (continuous_const.intervalIntegrable 0 r)
        (fun x _ => (hd x).2)
      simpa only [N, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
        max_eq_left hr.le] using h
  have hNcap (r : ℝ) : N r ≤ B + 1 := by
    by_cases hr : r ≤ B + 1
    · exact (hNb r).trans (max_le hr (by linarith only [hB]))
    · have hr' := le_of_lt (lt_of_not_ge hr)
      have hz := intervalIntegral.integral_congr (μ := volume) (f := d) (g := fun _ => 0)
        (fun x hx => hdcap x ((uIcc_of_le hr' ▸ hx).1))
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hdc.intervalIntegrable (0 : ℝ) (B + 1)) (hdc.intervalIntegrable (B + 1) r)
      rw [hz, intervalIntegral.integral_zero, add_zero] at hadd
      change N (B + 1) = N r at hadd
      rw [← hadd]
      exact (hNb (B + 1)).trans (max_le le_rfl (by linarith only [hB]))
  have hNneg (r : ℝ) (hr : r ≤ B) : N r ≤ max r 0 * d r := by
    rcases le_or_gt r 0 with h | h
    · rw [hNz r h, max_eq_right h, zero_mul]
    · have hb := intervalIntegral.integral_mono_on (μ := volume) h.le (hdc.intervalIntegrable 0 r)
        (continuous_const.intervalIntegrable 0 r) (g := fun _ => d r)
        (fun x hx => by rw [hdT x (hx.2.trans hr), hdT r hr]; exact hTmono hx.2)
      simpa only [N, intervalIntegral.integral_const, sub_zero, smul_eq_mul, max_eq_left h.le] using hb
  have hNlb (r : ℝ) (hr : r ≤ B) : max (r - ε) 0 ≤ N r := by
    by_cases h : r ≤ ε
    · rw [max_eq_right (sub_nonpos.mpr h)]
      exact hN0 r
    · have hir := le_of_lt (lt_of_not_ge h)
      have hone := intervalIntegral.integral_congr (μ := volume) (f := d) (g := fun _ => 1)
        (fun x hx => hdone x (uIcc_of_le hir ▸ hx).1 ((uIcc_of_le hir ▸ hx).2.trans hr))
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hdc.intervalIntegrable (0 : ℝ) ε) (hdc.intervalIntegrable ε r)
      rw [hone, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hadd
      change N ε + (r - ε) = N r at hadd
      rw [max_eq_left (sub_nonneg.mpr hir), ← hadd]
      exact le_add_of_nonneg_left (hN0 ε)
  let J (r : ℝ) := ∫ x in (0 : ℝ)..r, N x
  have hJd (r : ℝ) : HasDerivAt J (N r) r :=
    intervalIntegral.integral_hasDerivAt_right (hNc.continuous.intervalIntegrable _ _)
      (hNc.continuous.stronglyMeasurableAtFilter volume (𝓝 r)) hNc.continuous.continuousAt
  have hJc : ContDiff ℝ 1 J := contDiff_one_iff_deriv.mpr
    ⟨fun r => (hJd r).differentiableAt, (funext fun r => (hJd r).deriv).symm ▸ hNc.continuous⟩
  refine ⟨N, J, hNc, hJc, hJd, intervalIntegral.integral_same,
    fun r => ⟨hN0 r, hNcap r, by rw [hNd', abs_of_nonneg (hd r).1]; exact (hd r).2⟩, ?_⟩
  intro r hr
  dsimp only
  rw [hNd']
  refine ⟨(hd r).1, hNneg r hr, hNb r, hNlb r hr, ?_, ?_⟩
  · let Q (x : ℝ) := J x - N x ^ 2 / 2
    have hQ (x : ℝ) : HasDerivAt Q (N x * (1 - d x)) x := by
      have h := (hJd x).sub (((hNd x).mul (hNd x)).div_const 2)
      have hfun : (J - fun x => (N*N) x / 2) = Q := by
        funext x
        simp only [Pi.sub_apply, Pi.mul_apply, Q, pow_two]
      rw [hfun] at h
      rw [show N x * (1 - d x) = N x - (d x * N x + N x * d x) / 2 by ring]
      exact h
    have hm : Monotone Q := monotone_of_hasDerivAt_nonneg hQ
      (fun x => mul_nonneg (hN0 x) (sub_nonneg.mpr (hd x).2))
    have hQ0 : Q 0 = 0 := by
      dsimp only [Q]
      rw [hNz 0 le_rfl]
      simp only [J, intervalIntegral.integral_same, zero_pow (by decide : (2 : ℕ) ≠ 0),
        zero_div, sub_zero]
    have hQr : 0 ≤ Q r := by
      rcases le_or_gt r 0 with hr0 | hr0
      · have hz := intervalIntegral.integral_congr (μ := volume) (f := N) (g := fun _ => 0)
          (fun x hx => hNz x ((uIcc_of_le hr0 ▸ hx).2))
        dsimp only [Q, J]
        rw [intervalIntegral.integral_symm (f := N) r 0, hz, intervalIntegral.integral_zero,
          hNz r hr0]
        norm_num
      · exact hQ0 ▸ hm hr0.le
    exact sub_nonneg.mp hQr
  · rcases le_or_gt r 0 with hr0 | hr0
    · have hz := intervalIntegral.integral_congr (μ := volume) (f := N) (g := fun _ => 0)
        (fun x hx => hNz x ((uIcc_of_le hr0 ▸ hx).2))
      dsimp only [J]
      rw [intervalIntegral.integral_symm (f := N) r 0, hz, intervalIntegral.integral_zero, neg_zero,
        max_eq_right hr0]
      norm_num
    · have h := intervalIntegral.integral_mono_on (μ := volume) hr0.le
        (hNc.continuous.intervalIntegrable 0 r) (continuous_id.intervalIntegrable 0 r)
        (g := id) (fun x hx => (hNb x).trans_eq (max_eq_left hx.1))
      have hp (x : ℝ) : HasDerivAt (fun x => x^2 / 2) (id x) x := by
        have h := ((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2
        simp only [id_eq, one_mul, mul_one] at h
        rw [show id x = (x+x)/2 by simp only [id_eq]; ring]
        simpa only [pow_two, Pi.mul_apply, id_eq] using h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hp x)
        (continuous_id.intervalIntegrable 0 r)] at h
      simpa only [J, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, sub_zero,
        max_eq_left hr0.le] using h

/-- For a square spatial cutoff, the cross term is absorbed for 1 < p < 2.
The ramp derivative is a bounded weight and controls the ramp itself. -/
private theorem exists_square_ramp_flux_bound (p : Exponent) (hp : p.val < 2)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (F G D : HilbertVec n) {ξ d N w : ℝ},
      ξ ∈ Icc 0 1 → d ∈ Icc 0 1 → 0 ≤ N → 0 ≤ w → N ≤ w*d →
      ν * ‖G‖^p.val ≤ inner ℝ F G → ‖F‖ ≤ Λ * ‖G‖^(p.val-1) →
      (ν / 2) * (ξ^2 * d * ‖G‖^p.val) - C * (w^p.val * ‖D‖^p.val) ≤
        inner ℝ F ((ξ^2 * d) • G + (2 * ξ * N) • D) := by
  let q := p.dual
  have hc := Real.HolderConjugate.conjExponent p.one_lt
  have hqp : q.conjugate = p.val := hc.symm.conjugate_eq.symm
  have hqe : (p.val - 1) * q.val = p.val := hc.sub_one_mul_conj
  obtain ⟨C, hC, hY⟩ := Existence.Internal.exists_scaled_young_constant q (2*Λ/ν) (by positivity)
  refine ⟨ν*C, mul_nonneg hν.le hC, ?_⟩
  intro n F G D ξ d N w hξ hd hN hw hNw hcoer hgrowth
  let X := ξ^(2/p.val) * d^(1/p.val) * ‖G‖
  let Y := w * ‖D‖
  have hX : 0 ≤ X := mul_nonneg
    (mul_nonneg (Real.rpow_nonneg hξ.1 _) (Real.rpow_nonneg hd.1 _)) (norm_nonneg _)
  have hY₀ : 0 ≤ Y := mul_nonneg hw (norm_nonneg _)
  have hXD : 0 ≤ ξ^(2/p.val) * d^(1/p.val) :=
    mul_nonneg (Real.rpow_nonneg hξ.1 _) (Real.rpow_nonneg hd.1 _)
  have hpm : 0 < p.val - 1 := sub_pos.mpr p.one_lt
  have hXp : X^p.val = ξ^2 * d * ‖G‖^p.val := by
    dsimp only [X]
    rw [Real.mul_rpow hXD (norm_nonneg _),
      Real.mul_rpow (Real.rpow_nonneg hξ.1 _) (Real.rpow_nonneg hd.1 _),
      ← Real.rpow_mul hξ.1, ← Real.rpow_mul hd.1, div_mul_cancel₀ _ p.pos.ne',
      div_mul_cancel₀ _ p.pos.ne', Real.rpow_two, Real.rpow_one]
  have hYp : Y^p.val = w^p.val * ‖D‖^p.val := Real.mul_rpow hw (norm_nonneg _)
  have hXq : (X^(p.val-1))^q.val = X^p.val := by rw [← Real.rpow_mul hX, hqe]
  have hy := mul_le_mul_of_nonneg_left (hY Y (X^(p.val-1)) hY₀ (Real.rpow_nonneg hX _)) hν.le
  rw [hXq, hqp, hXp, hYp] at hy
  have hLeft : ν * (Y * (2*Λ/ν) * X^(p.val-1)) = 2*Λ * (Y * X^(p.val-1)) := by
    field_simp
  rw [hLeft] at hy
  have hunit (x a : ℝ) (hx : x ∈ Icc 0 1) (ha : 0 < a) (ha' : a ≤ 1) : x ≤ x^a := by
    rcases hx.1.eq_or_lt with h | h
    · rw [← h, Real.zero_rpow ha.ne']
    · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge h hx.2 ha'
  have hexp : 0 < (2/p.val)*(p.val-1) := mul_pos (div_pos (by norm_num) p.pos) hpm
  have hexp' : (2/p.val)*(p.val-1) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ p.pos]
    linarith only [hp]
  have hdexp : 0 < (1/p.val)*(p.val-1) := mul_pos (one_div_pos.mpr p.pos) hpm
  have hdexp' : (1/p.val)*(p.val-1) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ p.pos]
    linarith
  have hpow : (ξ*N) * ‖G‖^(p.val-1) * ‖D‖ ≤ Y * X^(p.val-1) := by
    dsimp only [X, Y]
    rw [Real.mul_rpow hXD (norm_nonneg _),
        Real.mul_rpow (Real.rpow_nonneg hξ.1 _) (Real.rpow_nonneg hd.1 _),
        ← Real.rpow_mul hξ.1, ← Real.rpow_mul hd.1]
    have hmain : ξ * N ≤ ξ^((2/p.val)*(p.val-1)) * (w * d^((1/p.val)*(p.val-1))) :=
      (mul_le_mul_of_nonneg_left hNw hξ.1).trans
        (mul_le_mul (hunit ξ _ hξ hexp hexp')
          (mul_le_mul_of_nonneg_left (hunit d _ hd hdexp hdexp') hw)
          (mul_nonneg hw hd.1) (Real.rpow_nonneg hξ.1 _))
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hmain (Real.rpow_nonneg (norm_nonneg _) _)) (norm_nonneg _)
      _ = _ := by ring
  have hD := (abs_real_inner_le_norm F D).trans (mul_le_mul_of_nonneg_right hgrowth (norm_nonneg _))
  have hcross : -((2*ξ*N) * inner ℝ F D) ≤ 2*Λ * (Y * X^(p.val-1)) := calc
    _ = (2*ξ*N) * (-inner ℝ F D) := by ring
    _ ≤ (2*ξ*N) * ((Λ*‖G‖^(p.val-1))*‖D‖) :=
      mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hD)
        (mul_nonneg (mul_nonneg (by norm_num) hξ.1) hN)
    _ = 2*Λ * ((ξ*N) * ‖G‖^(p.val-1) * ‖D‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hmain := mul_le_mul_of_nonneg_left hcoer (mul_nonneg (sq_nonneg ξ) hd.1)
  simp only [inner_add_right, real_inner_smul_right]
  nlinarith only [hy, hcross, hmain]

/-- The buffered square test with a smooth positive-part multiplier.
It supplies the endpoint estimate used for both signs of a level truncation. -/
private theorem exists_square_ramp_balance (p : Exponent) (hp : p.val < 2)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (A : StructureOperator n) [IsPStructure p ν Λ A]
      {D : Set (Space n)} {a c s t : ℝ} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n},
      IsOpen D → Bornology.IsBounded D → a ≤ s → s < t → t < c →
      PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a c) u G → HasEnergyOn p D a c u G →
      (P : HPath D s t) → (∀ τ, IsIdentifiedSlice u P τ) →
      ∀ {ξ : Space n → ℝ}, ContDiff ℝ ∞ ξ → HasCompactSupport ξ → tsupport ξ ⊆ D →
      (∀ x, 0 ≤ ξ x ∧ ξ x ≤ 1) →
      ∀ {B : ℝ}, 0 < B → (∀ᵐ z ∂cylinderMeasure D s t, u z ≤ B) →
      ∀ {N J : ℝ → ℝ}, ContDiff ℝ 1 N → ContDiff ℝ 1 J →
      (∀ r, HasDerivAt J (N r) r) → J 0 = 0 →
      (∀ r, 0 ≤ N r ∧ N r ≤ B + 1 ∧ |deriv N r| ≤ 1) →
      (∀ r ≤ B, 0 ≤ deriv N r ∧ N r ≤ max r 0 * deriv N r) →
      let E := fun z => ξ z.1 ^ 2 * deriv N (u z) * ‖G z‖ ^ p.val
      let X := fun z => (max (u z) 0)^p.val * ‖smoothSpatialGradient ξ z.1‖^p.val
      Integrable E (cylinderMeasure D s t) ∧ Integrable X (cylinderMeasure D s t) ∧
        (∫ x in D, ξ x^2 * J (u (x,t))) + (ν / 2) * (∫ z, E z ∂cylinderMeasure D s t) ≤
          (∫ x in D, ξ x^2 * J (u (x,s))) + C * (∫ z, X z ∂cylinderMeasure D s t) := by
  obtain ⟨C, hC, hY⟩ := exists_square_ramp_flux_bound p hp hν hΛ
  refine ⟨C, hC, ?_⟩
  intro n A _ D a c s t u G hD hb has hst htc hu hE P hP ξ hξ hcξ hsξ hξ01 B hB huB
    N J hN hJ hJN hJ0 hval hN'
  dsimp only
  let μx := spatialMeasure D
  let μt := volume.restrict (Ioo s t)
  let μ := cylinderMeasure D s t
  let w (z : Space n × ℝ) := max (u z) 0
  let E (z : Space n × ℝ) := ξ z.1 ^ 2 * deriv N (u z) * ‖G z‖ ^ p.val
  let X (z : Space n × ℝ) := (w z)^p.val * ‖smoothSpatialGradient ξ z.1‖^p.val
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (μx.prod μt))
  have hμ : μ ≤ volume := by
    rw [show μ = volume.restrict (spaceTimeCylinder D s t) from Measure.prod_restrict _ _]
    exact Measure.restrict_le_self
  have hsub : μ ≤ cylinderMeasure D a c :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo has htc.le) le_rfl)
  have hum := (hE.value_memLp.mono_measure hsub).aestronglyMeasurable
  have hG := hE.gradient_memLp.mono_measure hsub
  have hGp : Integrable (fun z => ‖G z‖ ^ p.val) μ := by
    simpa only [p.q_toReal] using hG.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hweight : MemLp (fun z => ξ z.1^2 * deriv N (u z)) ⊤ μ := by
    refine memLp_top_of_bound (((hξ.continuous.comp continuous_fst).aestronglyMeasurable.pow 2).mul
      ((hN.continuous_deriv (by simp)).comp_aestronglyMeasurable hum)) 1 ?_
    filter_upwards with z
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_one₀ (pow_le_one₀ (hξ01 z.1).1 (hξ01 z.1).2) (abs_nonneg _) (hval _).2.2
  have hEi : Integrable E μ := hGp.mul_of_top_right hweight
  have hw : MemLp (fun z => (w z)^p.val) ⊤ μ := by
    refine memLp_top_of_bound ((Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable
      ((continuous_id.max continuous_const).comp_aestronglyMeasurable hum)) (B^p.val) ?_
    filter_upwards [huB] with z hz
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
    exact Real.rpow_le_rpow (le_max_right _ _) (max_le hz hB.le) p.pos.le
  have hdc : Continuous (smoothSpatialGradient ξ) :=
    FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hξ.of_le (by simp))
  have hdcc := FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient hcξ
  have hdmem : MemLp (fun x => ‖smoothSpatialGradient ξ x‖^p.val) ⊤ μx :=
    ((Real.continuous_rpow_const p.pos.le).comp hdc.norm).memLp_of_hasCompactSupport
      (hdcc.norm.rpow_const p.pos.ne')
  have hXi : Integrable X μ := (hw.integrable (by simp)).mul_of_top_left (hdmem.comp_fst μt)
  let η : Space n → ℝ := ξ * ξ
  have hη : ContDiff ℝ ∞ η := hξ.mul hξ
  have hcη : HasCompactSupport η := hcξ.mul_left
  have hsη : tsupport η ⊆ D := tsupport_mul_subset_right.trans hsξ
  have hη0 (x : Space n) : 0 ≤ η x := mul_nonneg (hξ01 x).1 (hξ01 x).1
  have hηg (x : Space n) : smoothSpatialGradient η x = (2 * ξ x) • smoothSpatialGradient ξ x := by
    rw [FunctionSpaces.Internal.smoothSpatialGradient_mul (hξ.differentiable (by simp))
      (hξ.differentiable (by simp)), ← add_smul, two_mul]
  let b := B+1
  have hb' : 0 < b := by dsimp [b]; positivity
  let N₀ (r : ℝ) := N r / b
  let J₀ (r : ℝ) := J r / b
  have hN₀d (r : ℝ) : HasDerivAt N₀ (deriv N r / b) r :=
    (((hN.differentiable (by simp)) r).hasDerivAt).div_const b
  obtain ⟨hFi, hbal⟩ := renormalized_cutoff_balance hD hb has hst htc (ν := ν) (Λ := Λ)
    hu hE P hP hη hcη hsη hη0 (hN.div_const b) (hJ.div_const b)
    (fun r => (hJN r).div_const b) (by change J 0 / b = 0; rw [hJ0, zero_div])
    (fun r => div_nonneg (hval r).1 hb'.le) (fun r => (div_le_one hb').2 (hval r).2.1)
    (L := 1 / b) (fun r => by rw [(hN₀d r).deriv, abs_div, abs_of_pos hb']; exact div_le_div_of_nonneg_right (hval r).2.2 hb'.le)
  let F (z : Space n × ℝ) := inner ℝ (A z (G z))
    ((η z.1 * deriv N₀ (u z)) • G z + N₀ (u z) • smoothSpatialGradient η z.1)
  have hFi' : Integrable F μ := hFi
  have hbound : ∀ᵐ z ∂μ, (ν / 2) * E z - C * X z ≤ b * F z := by
    filter_upwards [huB, ae_mono hμ (IsPStructure.coercive (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)),
      ae_mono hμ (IsPStructure.growth (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))] with z hz hc hg
    have hdn := hN' _ hz
    have hd₁ : deriv N (u z) ≤ 1 := (le_abs_self _).trans (hval _).2.2
    have h := hY (A z (G z)) (G z) (smoothSpatialGradient ξ z.1) (ξ := ξ z.1)
      (d := deriv N (u z)) (w := w z) (N := N (u z))
      (hξ01 _) ⟨hdn.1, hd₁⟩ (hval _).1 (le_max_right _ _) hdn.2 (hc _) (hg _)
    change _ ≤ b * inner ℝ (A z (G z))
      ((η z.1 * deriv N₀ (u z)) • G z + N₀ (u z) • smoothSpatialGradient η z.1)
    rw [hηg, (hN₀d _).deriv]
    simp only [inner_add_right, real_inner_smul_right] at h ⊢
    convert h using 1
    dsimp only [η, Pi.mul_apply, N₀]
    field_simp [hb'.ne']
  have hI := integral_mono_ae
    (f := fun z => (ν / 2) * E z - C * X z) (g := fun z => b * F z)
    ((hEi.const_mul _).sub (hXi.const_mul _)) (hFi'.const_mul _) hbound
  rw [integral_sub (hEi.const_mul _) (hXi.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul] at hI
  have hbal' : (∫ x in D, ξ x^2 * J (u (x,t))) - (∫ x in D, ξ x^2 * J (u (x,s))) =
      -(b * ∫ z, F z ∂μ) := by
    have hh := congrArg (b * ·) hbal
    change b * ((∫ x in D, η x * J₀ (u (x,t))) - (∫ x in D, η x * J₀ (u (x,s)))) =
      b * -(∫ z, F z ∂μ) at hh
    rw [mul_sub, ← integral_const_mul, ← integral_const_mul] at hh
    have hfun (τ : ℝ) : (fun x => b * (η x * J₀ (u (x,τ)))) =
        fun x => ξ x^2 * J (u (x,τ)) := by
      funext x
      dsimp only [η, Pi.mul_apply, J₀]
      field_simp [hb'.ne']
    rw [hfun t, hfun s, mul_neg] at hh
    exact hh
  exact ⟨hEi, hXi, by linarith only [hI, hbal']⟩

open scoped NNReal

/-- The spatial profile of the same ramp test supplies a zero-trace
Sobolev function at almost every time. -/
private theorem square_ramp_profiles {n : ℕ} (hn : 2 ≤ n) {p : Exponent}
    {D : Set (Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {a c s t : ℝ} (has : a ≤ s) (htc : t ≤ c)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hE : HasEnergyOn p D a c u G)
    {ξ : Space n → ℝ} (hξ : ContDiff ℝ 1 ξ) (hcξ : HasCompactSupport ξ) (hsξ : tsupport ξ ⊆ D)
    {N : ℝ → ℝ} (hN : ContDiff ℝ 1 N) {L : ℝ} (hL : ∀ r, |deriv N r| ≤ L) :
    ∀ᵐ τ ∂volume.restrict (Ioo s t), ∃ f : FunctionSpaces.W10pFunction D p.q,
      (fun x => ξ x * N (u (x,τ))) =ᵐ[spatialMeasure D] f.toW1pFunction.toFun ∧
      (fun x => (ξ x * deriv N (u (x,τ))) • G (x,τ) +
        N (u (x,τ)) • smoothSpatialGradient ξ x) =ᵐ[spatialMeasure D]
          (fun x => HilbertVec.ofVec (f.toW1pFunction.grad x)) := by
  obtain ⟨profile, _, hprofile⟩ := HasEnergyOn.Internal.exists_profile (h := hE) hD hb
  have hsub : volume.restrict (Ioo s t) ≤ volume.restrict (Ioo a c) :=
    Measure.restrict_mono (Ioo_subset_Ioo has htc) le_rfl
  filter_upwards [ae_mono hsub hprofile] with τ hτ
  let f := FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test hn hb ξ hξ hcξ hsξ N hN hL
    (profile τ)
  have hf := FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test_value_ae hn hb ξ hξ hcξ hsξ N hN hL
    (profile τ)
  have hdf := FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test_gradient_ae hn hb ξ hξ hcξ
    hsξ N hN hL (profile τ)
  obtain ⟨g, hgv, hgg⟩ := f.toClass.property
  refine ⟨g, ?_, ?_⟩
  · filter_upwards [hτ.1, hf, hgv] with x hx hfx hvg
    change f.scalarLp x = _ at hfx
    rw [hx] at hfx
    rw [← hfx]
    exact hvg
  · filter_upwards [hτ.1, hτ.2, hdf, hgg] with x hx hgx hfx hggx
    change f.gradientLp x = _ at hfx
    rw [hx, hgx] at hfx
    rw [← hfx]
    exact hggx

/-- The cutoff gradient of the ramp is controlled by the two integrands
in the square energy inequality. -/
private theorem square_ramp_gradient_bound {n : ℕ} (p : Exponent) (G D : HilbertVec n)
    {ξ d N w : ℝ} (hξ : ξ ∈ Icc 0 1) (hd : d ∈ Icc 0 1) (hN : 0 ≤ N)
    (hNw : N ≤ w) :
    ‖(ξ^2 * d) • G + (2*ξ*N) • D‖^p.val ≤
      (2:ℝ)^(p.val-1) * (ξ^2*d*‖G‖^p.val + 2^p.val*(w^p.val*‖D‖^p.val)) := by
  let a := (ξ^2*d)*‖G‖
  let b := (2*ξ*N)*‖D‖
  have ha : 0 ≤ a := mul_nonneg (mul_nonneg (sq_nonneg _) hd.1) (norm_nonneg _)
  have hc : 0 ≤ 2*ξ*N := mul_nonneg (mul_nonneg (by norm_num) hξ.1) hN
  have hb : 0 ≤ b := mul_nonneg hc (norm_nonneg _)
  have hsum : ‖(ξ^2*d) • G + (2*ξ*N) • D‖ ≤ a+b := by
    calc
      _ ≤ ‖(ξ^2*d) • G‖ + ‖(2*ξ*N) • D‖ := norm_add_le _ _
      _ = _ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg (sq_nonneg ξ) hd.1),
          Real.norm_of_nonneg hc]
  have hsum' : (a+b)^p.val ≤ (2:ℝ)^(p.val-1)*(a^p.val+b^p.val) := by
    let a₀ : ℝ≥0 := ⟨a, ha⟩
    let b₀ : ℝ≥0 := ⟨b, hb⟩
    have hh := NNReal.rpow_add_le_mul_rpow_add_rpow a₀ b₀ p.one_lt.le
    exact_mod_cast hh
  have ha' : a^p.val ≤ ξ^2*d*‖G‖^p.val := by
    dsimp only [a]
    rw [Real.mul_rpow (mul_nonneg (sq_nonneg _) hd.1) (norm_nonneg _)]
    have hx : ξ^2*d ≤ 1 := mul_le_one₀ (pow_le_one₀ hξ.1 hξ.2) hd.1 hd.2
    exact mul_le_mul_of_nonneg_right
      (by conv_rhs => rw [← Real.rpow_one (ξ^2*d)]
          exact Real.rpow_le_rpow_of_exponent_ge' (mul_nonneg (sq_nonneg _) hd.1) hx
            zero_le_one p.one_lt.le)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hb' : b^p.val ≤ 2^p.val*(w^p.val*‖D‖^p.val) := by
    have hbnd : b ≤ 2*(w*‖D‖) := by
      calc
        _ = 2*(ξ*N)*‖D‖ := by dsimp only [b]; ring
        _ ≤ 2*w*‖D‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hN hξ.2).trans hNw) (by norm_num))
          (norm_nonneg _)
        _ = _ := by ring
    exact (Real.rpow_le_rpow hb hbnd p.pos.le).trans_eq
      (by rw [Real.mul_rpow (by norm_num) (mul_nonneg (hN.trans hNw) (norm_nonneg _)),
        Real.mul_rpow (hN.trans hNw) (norm_nonneg _)])
  exact ((Real.rpow_le_rpow (norm_nonneg _) hsum p.pos.le).trans hsum').trans
    (mul_le_mul_of_nonneg_left (add_le_add ha' hb') (by positivity))

/-- For a fixed spatial cutoff the square balance on all shorter time
intervals controls the two factors in parabolic Sobolev. -/
private theorem exists_square_ramp_parabolic_gain {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : p.val < 2) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 < K ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      {D : Set (Space n)} {a c s t : ℝ} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n},
      IsOpen D → Bornology.IsBounded D → a ≤ s → s < t → t < c →
      PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a c) u G → HasEnergyOn p D a c u G →
      (P : HPath D s t) → (∀ τ, IsIdentifiedSlice u P τ) →
      ∀ {ξ : Space n → ℝ}, ContDiff ℝ ∞ ξ → HasCompactSupport ξ → tsupport ξ ⊆ D →
      (∀ x, 0 ≤ ξ x ∧ ξ x ≤ 1) →
      ∀ {B ε : ℝ}, 0 < B → 0 < ε → (∀ x ∈ D, ∀ b ∈ Icc s t, u (x,b) ≤ B) →
      ∀ {R : ℝ}, 0 ≤ R →
      (∫ x in D, (max (u (x,s)) 0)^2)/2 +
        (C+1) * (∫ z, (max (u z) 0)^p.val * ‖smoothSpatialGradient ξ z.1‖^p.val
          ∂cylinderMeasure D s t) ≤ R →
      (∫⁻ z, ENNReal.ofReal ((ξ z.1^2 * max (u z - ε) 0)^(p.val + p.val*2/(n:ℝ)))
        ∂cylinderMeasure D s t) ≤ ENNReal.ofReal (K*R^(1+p.val/(n:ℝ))) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpn : p.val < (n : ℝ) := hp.trans_le (by exact_mod_cast hn)
  obtain ⟨S, hS, hSob⟩ := FunctionSpaces.Internal.exists_critical_parabolic_sobolev_constant hn p hpn
  obtain ⟨C, hC, hBal⟩ := exists_square_ramp_balance p hp hν hΛ
  let L : ℝ := (2:ℝ)^(p.val-1) * (2/ν + 2^p.val)
  have hL : 0 < L := by dsimp [L]; positivity
  let θ := p.val/(n:ℝ)
  have hθ : 0 < θ := div_pos p.pos hnR
  let K := (S:ℝ) * (2:ℝ)^θ * L
  have hK : 0 < K := mul_pos
    (mul_pos (by exact_mod_cast hS) (Real.rpow_pos_of_pos (by norm_num) _)) hL
  refine ⟨C, K, hC, hK, ?_⟩
  intro A _ D a c s t u G hD hb has hst htc hu hE P hP ξ hξ hcξ hsξ hξ01 B ε hB hε hBu R hR hbudget
  obtain ⟨N, J, hN, hJ, hJN, hJ0, hval, hvals⟩ := exists_square_ramp hB hε
  let μx := spatialMeasure D
  let μt := volume.restrict (Ioo s t)
  let μ := cylinderMeasure D s t
  let η : Space n → ℝ := ξ * ξ
  let f (z : Space n × ℝ) := η z.1 * N (u z)
  let g (z : Space n × ℝ) := (η z.1 * deriv N (u z)) • G z +
    N (u z) • smoothSpatialGradient η z.1
  let E (z : Space n × ℝ) := ξ z.1 ^ 2 * deriv N (u z) * ‖G z‖ ^ p.val
  let X (z : Space n × ℝ) := (max (u z) 0)^p.val * ‖smoothSpatialGradient ξ z.1‖^p.val
  let e (z : Space n × ℝ) := ‖g z‖ ^ p.val
  let W (b : ℝ) := ∫ x in D, ξ x^2 * J (u (x,b))
  let I (b : ℝ) := ∫ x in D, (max (u (x,b)) 0)^2
  have hη : ContDiff ℝ ∞ η := hξ.mul hξ
  have hcη : HasCompactSupport η := hcξ.mul_left
  have hsη : tsupport η ⊆ D := tsupport_mul_subset_right.trans hsξ
  have hηeq (x : Space n) : η x = ξ x^2 := by simp only [η, Pi.mul_apply, pow_two]
  have hη01 (x : Space n) : η x ∈ Icc 0 1 := by
    rw [hηeq]
    exact ⟨sq_nonneg _, pow_le_one₀ (hξ01 x).1 (hξ01 x).2⟩
  have hηg (x : Space n) : smoothSpatialGradient η x = (2 * ξ x) • smoothSpatialGradient ξ x := by
    rw [FunctionSpaces.Internal.smoothSpatialGradient_mul (hξ.differentiable (by simp))
      (hξ.differentiable (by simp)), ← add_smul, two_mul]
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (μx.prod μt))
  have hsub : μ ≤ cylinderMeasure D a c :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo has htc.le) le_rfl)
  have hum := (hE.value_memLp.mono_measure hsub).aestronglyMeasurable
  have hgm := (hE.gradient_memLp.mono_measure hsub).aestronglyMeasurable
  have hnmeas := hN.continuous.comp_aestronglyMeasurable hum
  have hfm : AEStronglyMeasurable f μ :=
    (hη.continuous.comp continuous_fst).aestronglyMeasurable.mul hnmeas
  have hgradm : AEStronglyMeasurable g μ := by
    apply AEStronglyMeasurable.add
    · exact ((hη.continuous.comp continuous_fst).aestronglyMeasurable.mul
        ((hN.continuous_deriv (by simp)).comp_aestronglyMeasurable hum)).smul hgm
    · exact hnmeas.smul (((FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient
        (hη.of_le (by simp))).comp continuous_fst).aestronglyMeasurable)
  have hmeasD : ∀ᵐ x ∂μx, x ∈ D := ae_restrict_mem hD.measurableSet
  have hBU (T : ℝ) (hT : T ≤ t) : ∀ᵐ z ∂cylinderMeasure D s T, u z ≤ B := by
    rw [show cylinderMeasure D s T = (volume.prod volume).restrict (D ×ˢ Ioo s T)
      from Measure.prod_restrict _ _]
    filter_upwards [ae_restrict_mem (hD.measurableSet.prod measurableSet_Ioo)] with z hz
    exact hBu z.1 hz.1 z.2 ⟨hz.2.1.le, hz.2.2.le.trans hT⟩
  have hslice (b : ℝ) (hb' : b ∈ Icc s t) : AEStronglyMeasurable (fun x => u (x,b)) μx :=
    ((Lp.memLp (P ⟨b,hb'⟩)).ae_eq (hP ⟨b,hb'⟩).symm).aestronglyMeasurable
  have hIint (b : ℝ) (hb' : b ∈ Icc s t) :
      Integrable (fun x => (max (u (x,b)) 0)^2) μx := by
    apply Integrable.of_bound (((continuous_id.max continuous_const).comp_aestronglyMeasurable
      (hslice b hb')).pow 2) (B^2)
    filter_upwards [hmeasD] with x hx
    change ‖(max (u (x,b)) 0)^2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (hBu x hx b hb') hB.le) _
  have hWint (b : ℝ) (hb' : b ∈ Icc s t) :
      Integrable (fun x => ξ x^2 * J (u (x,b))) μx := by
    apply Integrable.of_bound
      ((hξ.continuous.aestronglyMeasurable.pow 2).mul (hJ.continuous.comp_aestronglyMeasurable
        (hslice b hb'))) (B^2/2)
    filter_upwards [hmeasD] with x hx
    have hu := hBu x hx b hb'
    have hJ0 : 0 ≤ J (u (x,b)) := (div_nonneg (sq_nonneg _) (by norm_num)).trans
      (hvals _ hu).2.2.2.2.1
    change ‖ξ x^2 * J (u (x,b))‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hJ0)]
    exact (mul_le_of_le_one_left hJ0 (pow_le_one₀ (hξ01 x).1 (hξ01 x).2)).trans
      ((hvals _ hu).2.2.2.2.2.trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_right _ _) (max_le hu hB.le) _) (by norm_num)))
  have hW0 (b : ℝ) (hb' : b ∈ Icc s t) : 0 ≤ W b := by
    apply integral_nonneg_of_ae
    filter_upwards [hmeasD] with x hx
    exact mul_nonneg (sq_nonneg _) ((div_nonneg (sq_nonneg _) (by norm_num)).trans
      (hvals _ (hBu x hx b hb')).2.2.2.2.1)
  have hWle (b : ℝ) (hb' : b ∈ Icc s t) : W b ≤ I b / 2 := by
    dsimp only [W, I]
    rw [div_eq_mul_inv, ← integral_mul_const]
    apply integral_mono_ae (hWint b hb') ((hIint b hb').mul_const _)
    filter_upwards [hmeasD] with x hx
    have hv := hvals _ (hBu x hx b hb')
    have hJ0 := (div_nonneg (sq_nonneg (N (u (x,b)))) (by norm_num : (0:ℝ) ≤ 2)).trans hv.2.2.2.2.1
    rw [← div_eq_mul_inv]
    exact (mul_le_of_le_one_left hJ0 (pow_le_one₀ (hξ01 x).1 (hξ01 x).2)).trans hv.2.2.2.2.2
  have hstep (T : ℝ) (hT : T ∈ Ioc s t) :
      Integrable E (cylinderMeasure D s T) ∧ Integrable X (cylinderMeasure D s T) ∧
        W T + (ν/2) * (∫ z, E z ∂cylinderMeasure D s T) ≤ W s +
          C * (∫ z, X z ∂cylinderMeasure D s T) := by
    let P' := Equation.LocalEnergy.Weak.Trace.restrictPath P (le_refl s) hT.2
    have hP' (τ : ClosedTime s T) : IsIdentifiedSlice u P' τ :=
      (hP (Equation.LocalEnergy.Weak.Trace.closedWindowInclusion le_rfl hT.2 τ)).restrict le_rfl hT.2
    exact hBal A hD hb has hT.1 (hT.2.trans_lt htc) hu hE P' hP' hξ hcξ hsξ hξ01 hB
      (hBU T hT.2) hN hJ hJN hJ0 hval (fun r hr => ⟨(hvals r hr).1, (hvals r hr).2.1⟩)
  obtain ⟨hEi, hXi, htop⟩ := hstep t ⟨hst, le_rfl⟩
  have hX0 (z : Space n × ℝ) : 0 ≤ X z :=
    mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hX0' : 0 ≤ ∫ z, X z ∂μ := integral_nonneg hX0
  have hXle : ∫ z, X z ∂μ ≤ R := by
    have hI0 : 0 ≤ I s := integral_nonneg (fun _ => sq_nonneg _)
    have hCx : 0 ≤ C * ∫ z, X z ∂μ := mul_nonneg hC hX0'
    change I s / 2 + (C+1) * (∫ z, X z ∂μ) ≤ R at hbudget
    linarith only [hI0, hCx, hbudget]
  have hEle : (∫ z, E z ∂μ) ≤ 2/ν * R := by
    have hs0 := hWle s (left_mem_Icc.mpr hst.le)
    have ht0 := hW0 t (right_mem_Icc.mpr hst.le)
    have hU : (ν/2) * (∫ z, E z ∂μ) ≤ R := by
      change I s / 2 + (C+1) * (∫ z, X z ∂μ) ≤ R at hbudget
      linarith only [hs0, ht0, htop, hbudget, hX0']
    have hdiv := (le_div_iff₀ (show 0 < ν/2 by positivity)).2 (mul_comm (ν/2) _ ▸ hU)
    refine hdiv.trans_eq ?_
    field_simp [hν.ne']
  have hWle' (T : ℝ) (hT : T ∈ Ioc s t) : W T ≤ R := by
    obtain ⟨_, _, hbal⟩ := hstep T hT
    have hE0 : 0 ≤ ∫ z, E z ∂cylinderMeasure D s T := by
      apply integral_nonneg_of_ae
      filter_upwards [hBU T hT.2] with z hz
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (hvals _ hz).1) (Real.rpow_nonneg (norm_nonneg _) _)
    have hxle : (∫ z, X z ∂cylinderMeasure D s T) ≤ ∫ z, X z ∂μ :=
      integral_mono_measure
        (Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_right hT.2) le_rfl))
        (ae_of_all _ hX0) hXi
    have hσ := mul_le_mul_of_nonneg_left hxle hC
    have hs0 := hWle s (left_mem_Icc.mpr hst.le)
    have hterm : 0 ≤ (ν/2) * (∫ z, E z ∂cylinderMeasure D s T) := mul_nonneg (by positivity) hE0
    change I s / 2 + (C+1) * (∫ z, X z ∂μ) ≤ R at hbudget
    linarith only [hbal, hterm, hσ, hs0, hbudget, hX0']
  have he_bound : ∀ᵐ z ∂μ, e z ≤ (2:ℝ)^(p.val-1) * (E z + 2^p.val*X z) := by
    filter_upwards [hBU t le_rfl] with z hz
    have hv := hvals _ hz
    have hd : deriv N (u z) ∈ Icc 0 1 := ⟨hv.1, (le_abs_self _).trans (hval _).2.2⟩
    have hs := square_ramp_gradient_bound p (G z) (smoothSpatialGradient ξ z.1)
      (show ξ z.1 ∈ Icc 0 1 from hξ01 z.1) hd (hval _).1 hv.2.2.1
    change ‖g z‖^p.val ≤ _
    dsimp only [g]
    rw [hηeq, hηg, smul_smul, mul_comm (N (u z))]
    exact hs
  have he0 (z : Space n × ℝ) : 0 ≤ e z := Real.rpow_nonneg (norm_nonneg _) _
  have heI : Integrable e μ := by
    apply ((hEi.add (hXi.const_mul (2^p.val))).const_mul ((2:ℝ)^(p.val-1))).mono'
      ((Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable hgradm.norm)
    filter_upwards [he_bound] with z hz
    change ‖e z‖ ≤ _
    rw [Real.norm_of_nonneg (he0 z)]
    exact hz
  have he_le : (∫ z, e z ∂μ) ≤ L*R := by
    have h := integral_mono_ae heI ((hEi.add (hXi.const_mul _)).const_mul ((2:ℝ)^(p.val-1))) he_bound
    change (∫ z, e z ∂μ) ≤ ∫ z, (2:ℝ)^(p.val-1) * (E z + 2^p.val*X z) ∂μ at h
    rw [integral_const_mul, integral_add hEi (hXi.const_mul _), integral_const_mul] at h
    exact h.trans (by
      dsimp only [L]
      rw [mul_assoc, add_mul]
      exact mul_le_mul_of_nonneg_left
        (add_le_add hEle (mul_le_mul_of_nonneg_left hXle (by positivity))) (by positivity))
  have hSli (T : ℝ) (hT : T ∈ Ioo s t) :
      (∫⁻ x, ‖f (x,T)‖ₑ^(2:ℝ) ∂μx) ≤ ENNReal.ofReal (2*R) := by
    have hTT : T ∈ Icc s t := Ioo_subset_Icc_self hT
    have hrange : ∀ᵐ x ∂μx, 0 ≤ f (x,T) ∧ f (x,T) ≤ B+1 := by
      filter_upwards with x
      exact ⟨mul_nonneg (hη01 x).1 (hval _).1,
        (mul_le_of_le_one_left (hval _).1 (hη01 x).2).trans (hval _).2.1⟩
    have hfmT : AEStronglyMeasurable (fun x => f (x,T)) μx :=
      hη.continuous.aestronglyMeasurable.mul (hN.continuous.comp_aestronglyMeasurable (hslice T hTT))
    have hfsq : Integrable (fun x => f (x,T)^2) μx := by
      apply Integrable.of_bound (hfmT.pow 2) ((B+1)^2)
      filter_upwards [hrange] with x hx
      change ‖f (x,T)^2‖ ≤ _
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ hx.1 hx.2 _
    have hfineq : ∀ᵐ x ∂μx, f (x,T)^2 ≤ 2*(ξ x^2*J (u (x,T))) := by
      filter_upwards [hmeasD] with x hx
      have hh := (hvals _ (hBu x hx T hTT)).2.2.2.2.1
      have hN2 := (div_le_iff₀ (by norm_num : (0:ℝ)<2)).1 hh
      dsimp only [f]
      rw [mul_pow]
      have hη2 : η x^2 ≤ η x := by
        rw [pow_two]
        exact mul_le_of_le_one_right (hη01 x).1 (hη01 x).2
      calc
        _ ≤ η x * N (u (x,T))^2 := mul_le_mul_of_nonneg_right hη2 (sq_nonneg _)
        _ ≤ _ := by
          rw [hηeq]
          calc
            _ ≤ ξ x^2 * (J (u (x,T))*2) := mul_le_mul_of_nonneg_left hN2 (sq_nonneg _)
            _ = _ := by ring
    calc
      _ = ∫⁻ x, ENNReal.ofReal (f (x,T)^2) ∂μx := by
        apply lintegral_congr_ae
        filter_upwards [hrange] with x hx
        rw [Real.enorm_eq_ofReal hx.1, ENNReal.ofReal_rpow_of_nonneg hx.1 (by norm_num), Real.rpow_two]
      _ = ENNReal.ofReal (∫ x, f (x,T)^2 ∂μx) :=
        (ofReal_integral_eq_lintegral_ofReal hfsq (ae_of_all _ (fun x => sq_nonneg (f (x,T))))).symm
      _ ≤ ENNReal.ofReal (2*W T) := by
        change ENNReal.ofReal _ ≤ ENNReal.ofReal (2 * ∫ x, ξ x^2 * J (u (x,T)) ∂μx)
        rw [← integral_const_mul]
        exact ENNReal.ofReal_le_ofReal (integral_mono_ae hfsq ((hWint T hTT).const_mul _) hfineq)
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hWle' T ⟨hT.1,hT.2.le⟩) (by norm_num))
  have hSli' : essSup (fun τ => ∫⁻ x, ‖f (x,τ)‖ₑ^(2:ℝ) ∂μx) μt ≤ ENNReal.ofReal (2*R) := by
    refine essSup_le_of_ae_le _ ?_ (by isBoundedDefault)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo (s := Ioo s t)] with τ hτ
    exact hSli τ hτ
  have hgEq : (∫⁻ t, ∫⁻ x, ‖g (x,t)‖ₑ^p.val ∂μx ∂μt) = ∫⁻ z, ENNReal.ofReal (e z) ∂μ := by
    rw [← lintegral_prod_symm _ (hgradm.enorm.pow_const _)]
    apply lintegral_congr
    intro z
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le]
  have hgLe : (∫⁻ t, ∫⁻ x, ‖g (x,t)‖ₑ^p.val ∂μx ∂μt) ≤ ENNReal.ofReal (L*R) := by
    rw [hgEq, ← ofReal_integral_eq_lintegral_ofReal heI (ae_of_all _ he0)]
    exact ENNReal.ofReal_le_ofReal he_le
  have hslices := square_ramp_profiles hn hD hb has htc.le hE (hη.of_le (by simp)) hcη hsη hN
    (fun r => (hval r).2.2)
  have hineq := hSob D hb 2 (by norm_num) μt (fun τ x => f (x,τ)) (fun τ x => g (x,τ))
    hslices (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hSli')
  have hfEq :
      (∫⁻ z, ‖f z‖ₑ^(p.val + p.val*2/(n:ℝ)) ∂μ) =
      (∫⁻ t, ∫⁻ x, ‖f (x,t)‖ₑ^(p.val + p.val*2/(n:ℝ)) ∂μx ∂μt) :=
    lintegral_prod_symm _ (hfm.enorm.pow_const _)
  have hpow : 0 ≤ p.val + p.val*2/(n:ℝ) :=
    add_nonneg p.pos.le (div_nonneg (mul_nonneg p.pos.le (by norm_num)) hnR.le)
  calc
    _ ≤ ∫⁻ z, ‖f z‖ₑ^(p.val + p.val*2/(n:ℝ)) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hBU t le_rfl] with z hz
      have h := (hvals _ hz).2.2.2.1
      have hf0 : 0 ≤ f z := mul_nonneg (hη01 z.1).1 (hval _).1
      rw [Real.enorm_eq_ofReal hf0, ENNReal.ofReal_rpow_of_nonneg hf0 hpow]
      apply ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
        (mul_nonneg (sq_nonneg _) (le_max_right _ _)) ?_ hpow)
      change _ ≤ η z.1 * N (u z)
      rw [← hηeq]
      exact mul_le_mul_of_nonneg_left h (hη01 z.1).1
    _ ≤ (S : ℝ≥0∞) * ENNReal.ofReal (2*R)^θ * ENNReal.ofReal (L*R) := by
      rw [hfEq]
      exact hineq.trans (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hSli' hθ.le)) hgLe)
    _ = _ := by
      rw [ENNReal.coe_nnreal_eq,
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by norm_num) hR) hθ.le,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp only [K]
      rw [Real.mul_rpow (by norm_num) hR, Real.rpow_add_of_nonneg hR zero_le_one hθ.le, Real.rpow_one]
      ring

private def dgvUpperWindow (n : ℕ) (r : ℝ) : Measure (Space n × ℝ) :=
  cylinderMeasure (Metric.ball 0 r) (1-r) 1

private def dgvUpperMoment {n : ℕ} (u : Space n × ℝ → ℝ) (r k : ℝ) : ℝ :=
  ∫ z, max (u z - k) 0 ∂dgvUpperWindow n r

private theorem dgv_upper_window_mono {n : ℕ} {r R : ℝ} (hr : r ≤ R) :
    dgvUpperWindow n r ≤ dgvUpperWindow n R :=
  Measure.prod_mono (Measure.restrict_mono (Metric.ball_subset_ball hr) le_rfl)
    (Measure.restrict_mono (Ioo_subset_Ioo_left (sub_le_sub_left hr _)) le_rfl)

private theorem dgv_upper_moment_integrable {n : ℕ} {u : Space n × ℝ → ℝ} {r k M : ℝ}
    (hu : AEStronglyMeasurable u (dgvUpperWindow n r)) (hk : 0 ≤ k) (hM : 0 ≤ M)
    (hbound : ∀ᵐ z ∂dgvUpperWindow n r, u z ≤ M) :
    Integrable (fun z => max (u z-k) 0) (dgvUpperWindow n r) := by
  let : IsFiniteMeasure (spatialMeasure (Metric.ball (0 : Space n) r)) :=
    isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo (1-r) (1:ℝ))) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (dgvUpperWindow n r) := inferInstanceAs
    (IsFiniteMeasure ((spatialMeasure (Metric.ball (0 : Space n) r)).prod
      (volume.restrict (Ioo (1-r) (1:ℝ)))))
  apply Integrable.of_bound (((continuous_id.sub continuous_const).max continuous_const).comp_aestronglyMeasurable hu) M
  filter_upwards [hbound] with z hz
  change ‖max (u z-k) 0‖ ≤ M
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le ((sub_le_self _ hk).trans hz) hM

/-- In dimension at least two and for p < 2, the DGV §A.4 iteration step bounds the inner level
moment of a structural weak solution with a local L² path on the buffered cylinder by the outer
height and outer level moment. -/
private theorem exists_dgv_upper_step {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : p.val < 2)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
      {c : ℝ}, 1 < c → PParabolic.Coefficient.IsWeakSolutionWith p A U u G →
      HasLocalL2Path U u → closure (Metric.ball (0 : Space n) 1) ×ˢ Icc (0:ℝ) c ⊆ U →
      ∀ {r R k ε M : ℝ}, 0 < r → r < R → R ≤ 1 → 0 ≤ k → 0 < ε → 1 ≤ M →
      (∀ z ∈ Metric.ball (0 : Space n) R ×ˢ Icc (1-R) 1, u z ≤ M) →
      dgvUpperMoment u r (k+2*ε) ≤ C * ε^(1 - (p.val + p.val*2/(n:ℝ))) *
        ((R-r)^(-p.val) * M * dgvUpperMoment u R k)^(1+p.val/(n:ℝ)) := by
  obtain ⟨C, K, hC, hK, hgain⟩ := exists_square_ramp_parabolic_gain hn p hp hν hΛ
  obtain ⟨L, hL, hcut⟩ := exists_nested_cube_cutoff n
  let χ := 1+p.val/(n:ℝ)
  let q := p.val + p.val*2/(n:ℝ)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hχ : 0 < χ := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg p.pos.le hnR.le)
  have hq : 1 < q := p.one_lt.trans_le (le_add_of_nonneg_right (div_nonneg (mul_nonneg p.pos.le (by norm_num)) hnR.le))
  let C₀ := 1+(C+1)*L^p.val
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨K*C₀^χ, mul_pos hK (Real.rpow_pos_of_pos hC₀ _), ?_⟩
  intro A _ U u G c hc hu hpath hroom r R k ε M hr hrR hR hk hε hM huM
  let D := Metric.ball (0 : Space n) R
  let b := 1-R
  let d := 1-r
  let gap := R-r
  let μx := spatialMeasure D
  let μ := dgvUpperWindow n R
  let σ := volume.restrict (Ioo b d)
  let w (z : Space n × ℝ) := max (u z - k) 0
  let m := dgvUpperMoment u R k
  have hD : IsOpen D := Metric.isOpen_ball
  have hbD : Bornology.IsBounded D := Metric.isBounded_ball
  have hDc : IsCompact (closure D) := hbD.isCompact_closure
  have hb : 0 ≤ b := sub_nonneg.mpr hR
  have hbd : b < d := sub_lt_sub_left hrR _
  have hd : d < 1 := sub_lt_self _ hr
  have hb1 : b < 1 := hbd.trans hd
  have h1M : 0 < M := zero_lt_one.trans_le hM
  have hgap : 0 < gap := sub_pos.mpr hrR
  have hgap1 : gap ≤ 1 := by dsimp [gap]; linarith only [hr, hR]
  have hw0 (z : Space n × ℝ) : 0 ≤ w z := le_max_right _ _
  have hsub (s t : ℝ) (hs : 0 ≤ s) (ht : t ≤ c) : closure D ×ˢ Icc s t ⊆ U :=
    (Set.prod_mono (closure_mono (Metric.ball_subset_ball hR)) (Icc_subset_Icc hs ht)).trans hroom
  have he := hu.1.rawEnergy.2.2 D hD hDc b c (hb1.trans hc) (hsub b c hb le_rfl)
  have heq := hu.restrict (hD.prod isOpen_Ioo)
    (fun z hz => hsub b c hb le_rfl ⟨subset_closure hz.1, Ioo_subset_Icc_self hz.2⟩)
  have hsmall : μ ≤ cylinderMeasure D b c := Measure.prod_mono le_rfl
    (Measure.restrict_mono (Ioo_subset_Ioo_right hc.le) le_rfl)
  have hUmeas := (he.value_memLp.mono_measure hsmall).aestronglyMeasurable
  have hmem : ∀ᵐ z ∂μ, z ∈ D ×ˢ Ioo b 1 := by
    change ∀ᵐ z ∂cylinderMeasure D b 1, z ∈ D ×ˢ Ioo b 1
    rw [show cylinderMeasure D b 1 = (volume.prod volume).restrict (D ×ˢ Ioo b 1)
      from Measure.prod_restrict _ _]
    exact ae_restrict_mem (hD.measurableSet.prod measurableSet_Ioo)
  have huM' : ∀ᵐ z ∂μ, u z ≤ M :=
    hmem.mono (fun z hz => huM z ⟨hz.1, Ioo_subset_Icc_self hz.2⟩)
  have hwi : Integrable w μ := dgv_upper_moment_integrable hUmeas hk h1M.le huM'
  have hwm : ∀ᵐ z ∂μ, w z ≤ M :=
    huM'.mono (fun z hz => max_le ((sub_le_self _ hk).trans hz) h1M.le)
  have hm : 0 ≤ m := integral_nonneg hw0
  have hw2i : Integrable (fun z => w z^2) μ := by
    let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
    let : IsFiniteMeasure (volume.restrict (Ioo b (1:ℝ))) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    let : IsFiniteMeasure μ := inferInstanceAs
      (IsFiniteMeasure (μx.prod (volume.restrict (Ioo b (1:ℝ)))))
    apply Integrable.of_bound (hwi.aestronglyMeasurable.pow 2) (M^2)
    filter_upwards [hwm] with z hz
    change ‖w z^2‖ ≤ M^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hw0 z) hz _
  let f (s : ℝ) := ∫ x in D, w (x,s)^2
  have hsmall' : cylinderMeasure D b d ≤ μ :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_right hd.le) le_rfl)
  have hw2i' := hw2i.mono_measure hsmall'
  have hfi : Integrable f σ := hw2i'.integral_prod_right
  let : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hσ : σ ≠ 0 := by
    intro hz
    have hh := Measure.restrict_eq_zero.mp hz
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hh
    exact (sub_pos.mpr hbd).not_ge hh
  have hnull : σ (Ioo b d)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]
  obtain ⟨s, hs', hmean⟩ := exists_notMem_null_le_average hσ hfi hnull
  have hs : s ∈ Ioo b d := not_not.mp hs'
  have hs1 : s < 1 := hs.2.trans hd
  have hvol : σ.real univ = gap := by
    rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hbd.le)]
    dsimp [b, d, gap]
    ring
  have hstart : f s ≤ gap⁻¹ * (M*m) := by
    rw [average_eq, hvol, smul_eq_mul] at hmean
    refine hmean.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hgap.le))
    change (∫ τ, ∫ x, w (x,τ)^2 ∂μx ∂σ) ≤ M*m
    rw [← integral_prod_symm _ hw2i']
    refine (integral_mono_measure hsmall' (ae_of_all _ (fun z => sq_nonneg (w z))) hw2i).trans ?_
    change _ ≤ M * (∫ z, w z ∂μ)
    rw [← integral_const_mul]
    apply integral_mono_ae hw2i (hwi.const_mul _)
    filter_upwards [hwm] with z hz
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right hz (hw0 z)
  obtain ⟨ξ, hξ, hcξ, hsξ, hξ01, hξ1, hgrad⟩ := hcut 0 hr hrR
  let X (z : Space n × ℝ) := (w z)^p.val * ‖smoothSpatialGradient ξ z.1‖^p.val
  have hX0 (z : Space n × ℝ) : 0 ≤ X z :=
    mul_nonneg (Real.rpow_nonneg (hw0 z) _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hXpt : ∀ᵐ z ∂μ, X z ≤ (L/gap)^p.val * (M*w z) := by
    filter_upwards [hwm] with z hz
    have hp' : 0 ≤ p.val-1 := (sub_pos.mpr p.one_lt).le
    have hw' : (w z)^p.val ≤ M*w z := calc
      _ = (w z)^(p.val-1)*(w z) := by
        nth_rw 3 [← Real.rpow_one (w z)]
        rw [← Real.rpow_add_of_nonneg (hw0 z) hp' zero_le_one, sub_add_cancel]
      _ ≤ M*w z := mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow (hw0 z) hz hp').trans
          (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hM (by linarith only [hp] : p.val-1 ≤ 1)))
        (hw0 z)
    exact (mul_le_mul hw' (Real.rpow_le_rpow (norm_nonneg _) (hgrad z.1) p.pos.le)
      (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg h1M.le (hw0 z))).trans_eq (mul_comm _ _)
  have hXi : Integrable X μ := by
    apply ((hwi.const_mul M).const_mul ((L/gap)^p.val)).mono'
    · exact ((Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable hwi.aestronglyMeasurable).mul
        ((Real.continuous_rpow_const p.pos.le).comp
          (((FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient
            (hξ.of_le (by simp))).comp continuous_fst).norm)).aestronglyMeasurable
    · filter_upwards [hXpt] with z hz
      change ‖X z‖ ≤ _
      rw [Real.norm_of_nonneg (hX0 z)]
      exact hz
  have hsμ : cylinderMeasure D s 1 ≤ μ := Measure.prod_mono le_rfl
    (Measure.restrict_mono (Ioo_subset_Ioo_left hs.1.le) le_rfl)
  have hX : (∫ z, X z ∂cylinderMeasure D s 1) ≤ (L/gap)^p.val*(M*m) := by
    refine (integral_mono_measure hsμ (ae_of_all _ hX0) hXi).trans ?_
    change _ ≤ (L/gap)^p.val * (M * ∫ z, w z ∂μ)
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_mono_ae hXi ((hwi.const_mul M).const_mul _) hXpt
  have hgapinv : gap⁻¹ ≤ gap^(-p.val) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hgap hgap1 (by linarith only [p.one_lt])
  have hgappow : (L/gap)^p.val = L^p.val * gap^(-p.val) := by
    rw [Real.div_rpow hL.le hgap.le, Real.rpow_neg hgap.le, div_eq_mul_inv]
  let H := C₀ * (gap^(-p.val)*M*m)
  have hH : 0 ≤ H := mul_nonneg hC₀.le (mul_nonneg
    (mul_nonneg (Real.rpow_nonneg hgap.le _) h1M.le) hm)
  have hbudget : f s / 2 + (C+1)*(∫ z, X z ∂cylinderMeasure D s 1) ≤ H := by
    have hMf : 0 ≤ M*m := mul_nonneg h1M.le hm
    have h1 := (hstart.trans (mul_le_mul_of_nonneg_right hgapinv hMf))
    have h2 := mul_le_mul_of_nonneg_left hX (by linarith only [hC] : 0 ≤ C+1)
    have hfs : 0 ≤ f s := integral_nonneg (fun _ => sq_nonneg _)
    rw [hgappow] at h2
    calc
      _ ≤ gap^(-p.val)*(M*m) + (C+1)*(L^p.val*gap^(-p.val)*(M*m)) := by
        exact add_le_add ((show f s / 2 ≤ f s by linarith only [hfs]).trans h1) h2
      _ = _ := by dsimp only [H, C₀]; ring
  obtain ⟨P, hP⟩ := hpath D hD hDc s 1 hs1 (hsub s 1 (hb.trans hs.1.le) hc.le)
  let v (z : Space n × ℝ) := u z + (-k)
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
  let j : ValueLp D := (memLp_const (μ := μx) (-k)).toLp (fun _ => -k)
  have hj : (j : Space n → ℝ) =ᵐ[μx] fun _ => -k :=
    (memLp_const (μ := μx) (-k)).coeFn_toLp
  have hP' : ∀ τ, IsIdentifiedSlice v (shiftPath P j) τ := fun τ => (hP τ).shift hj
  have hvB (x : Space n) (hx : x ∈ D) (τ : ℝ) (hτ : τ ∈ Icc s 1) : v (x,τ) ≤ M :=
    (add_le_of_nonpos_right (neg_nonpos.mpr hk)).trans (huM _ ⟨hx, hs.1.le.trans hτ.1, hτ.2⟩)
  have hsh := HasEnergyOn.Internal.add_const_bounded hbD he (-k)
  have hbudget' : (∫ x in D, (max (v (x,s)) 0)^2)/2 +
      (C+1) * (∫ z, (max (v z) 0)^p.val * ‖smoothSpatialGradient ξ z.1‖^p.val
        ∂cylinderMeasure D s 1) ≤ H := by
    simpa only [v, f, X, w, sub_eq_add_neg] using hbudget
  have hg := hgain A hD hbD hs.1.le hs1 hc (heq.add_const (-k)) hsh (shiftPath P j) hP'
    hξ hcξ hsξ hξ01 h1M hε hvB hH hbudget'
  have hrμ : dgvUpperWindow n r ≤ cylinderMeasure D s 1 :=
    Measure.prod_mono (Measure.restrict_mono (Metric.ball_subset_ball hrR.le) le_rfl)
      (Measure.restrict_mono (Ioo_subset_Ioo_left hs.2.le) le_rfl)
  have hmemr : ∀ᵐ z ∂dgvUpperWindow n r, z ∈ Metric.ball (0 : Space n) r ×ˢ Ioo d 1 := by
    change ∀ᵐ z ∂cylinderMeasure (Metric.ball (0 : Space n) r) d 1,
      z ∈ Metric.ball (0 : Space n) r ×ˢ Ioo d 1
    rw [show cylinderMeasure (Metric.ball (0 : Space n) r) d 1 =
      (volume.prod volume).restrict (Metric.ball (0 : Space n) r ×ˢ Ioo d 1)
      from Measure.prod_restrict _ _]
    exact ae_restrict_mem ((Metric.isOpen_ball.prod isOpen_Ioo).measurableSet)
  let W (z : Space n × ℝ) := (ξ z.1^2 * max (v z - ε) 0)^q
  let F (z : Space n × ℝ) := max (u z - (k+2*ε)) 0
  have hF0 (z : Space n × ℝ) : 0 ≤ F z := le_max_right _ _
  have hFi : Integrable F (dgvUpperWindow n r) :=
    dgv_upper_moment_integrable (hUmeas.mono_measure (dgv_upper_window_mono hrR.le))
      (add_nonneg hk (by positivity)) h1M.le (ae_mono (dgv_upper_window_mono hrR.le) huM')
  let B₀ := ε^(1-q)
  have hB₀ : 0 ≤ B₀ := Real.rpow_nonneg hε.le _
  have hpoint : ∀ᵐ z ∂dgvUpperWindow n r, F z ≤ B₀ * W z := by
    filter_upwards [hmemr] with z hz
    dsimp only [W]
    rw [hξ1 z.1 hz.1, one_pow, one_mul]
    rcases le_or_gt (u z) (k+2*ε) with hz' | hz'
    · rw [show F z = 0 from max_eq_right (sub_nonpos.mpr hz')]
      exact mul_nonneg hB₀ (Real.rpow_nonneg (le_max_right _ _) _)
    · let V := v z - ε
      have hV : ε < V := by dsimp [V, v]; linarith only [hz']
      have hV₀ := hε.trans hV
      have hh : F z ≤ V := by
        dsimp only [F]
        rw [max_eq_left (sub_nonneg.mpr hz'.le)]
        dsimp [V, v]
        linarith only [hε]
      rw [max_eq_left hV₀.le]
      have hcoeff : (1:ℝ) ≤ B₀ * V^(q-1) := by
        have h := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hε.le hV.le (sub_nonneg.mpr hq.le)) hB₀
        have hi : B₀ * ε^(q-1) = 1 := by
          dsimp only [B₀]
          rw [← Real.rpow_add hε, show 1-q+(q-1)=0 by ring, Real.rpow_zero]
        rwa [hi] at h
      refine hh.trans ?_
      change V ≤ B₀ * V^q
      have h := mul_le_mul_of_nonneg_right hcoeff hV₀.le
      have hpV : V^(q-1)*V = V^q := by
        nth_rw 2 [← Real.rpow_one V]
        rw [← Real.rpow_add hV₀, sub_add_cancel]
      rwa [one_mul, mul_assoc, hpV] at h
  have hWm : AEMeasurable (fun z => ENNReal.ofReal (W z)) (dgvUpperWindow n r) := by
    have hv : AEStronglyMeasurable v (dgvUpperWindow n r) :=
      (continuous_id.add continuous_const).comp_aestronglyMeasurable
        (hUmeas.mono_measure (dgv_upper_window_mono hrR.le))
    have hpw : AEStronglyMeasurable (fun z => max (v z-ε) 0) (dgvUpperWindow n r) :=
      ((continuous_id.sub continuous_const).max continuous_const).comp_aestronglyMeasurable hv
    exact ((Real.continuous_rpow_const (zero_lt_one.trans hq).le).comp_aestronglyMeasurable
      (((hξ.continuous.comp continuous_fst).aestronglyMeasurable.pow 2).mul hpw)).aemeasurable.ennreal_ofReal
  have hfull : ENNReal.ofReal (dgvUpperMoment u r (k+2*ε)) ≤ ENNReal.ofReal (B₀ * (K*H^χ)) := calc
    _ = ∫⁻ z, ENNReal.ofReal (F z) ∂dgvUpperWindow n r :=
      ofReal_integral_eq_lintegral_ofReal hFi (ae_of_all _ hF0)
    _ ≤ ∫⁻ z, ENNReal.ofReal B₀ * ENNReal.ofReal (W z) ∂dgvUpperWindow n r := by
      apply lintegral_mono_ae
      filter_upwards [hpoint] with z hz
      rw [← ENNReal.ofReal_mul hB₀]
      exact ENNReal.ofReal_le_ofReal hz
    _ ≤ _ := by
      rw [lintegral_const_mul'' _ hWm, ENNReal.ofReal_mul hB₀]
      exact mul_le_mul' le_rfl ((lintegral_mono' hrμ le_rfl).trans hg)
  have hfin : 0 ≤ B₀ * (K*H^χ) := mul_nonneg hB₀
    (mul_nonneg hK.le (Real.rpow_nonneg hH _))
  have hfinal := (ENNReal.ofReal_le_ofReal_iff hfin).1 hfull
  refine hfinal.trans_eq ?_
  dsimp only [H, B₀, gap]
  rw [Real.mul_rpow hC₀.le (by positivity)]
  dsimp only [q, χ]
  ring

/-- In dimension at least two and for p < 2, the DGV §A.4 level estimate bounds the inner pointwise
values of a continuous structural weak solution with a local L² path on the buffered cylinder in
terms of the outer height and mass. -/
private theorem exists_dgv_level_bound {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : p.val < 2)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
      {c : ℝ}, 1 < c → ContinuousOn u U →
      PParabolic.Coefficient.IsWeakSolutionWith p A U u G →
      HasLocalL2Path U u → closure (Metric.ball (0 : Space n) 1) ×ˢ Icc (0:ℝ) c ⊆ U →
      ∀ {r R M L : ℝ}, 0 < r → r < R → R ≤ 1 → 1 ≤ M → 0 < L →
      dgvUpperMoment u R 0 ≤ L →
      (∀ z ∈ Metric.ball (0 : Space n) R ×ˢ Icc (1-R) 1, u z ≤ M) →
      let θ := p.val/(n:ℝ)
      let χ := 1+θ
      let d := p.val+2*θ-1
      ∀ z ∈ closure (Metric.ball (0 : Space n) r) ×ˢ Icc (1-r) 1,
        u z ≤ K * (R-r)^(-(p.val*χ/d)) * M^(χ/d) * L^(θ/d) := by
  obtain ⟨C, hC, hstep⟩ := exists_dgv_upper_step hn p hp hν hΛ
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let θ := p.val/(n:ℝ)
  let χ := 1+θ
  let d := p.val+2*θ-1
  have hθ : 0 < θ := div_pos p.pos hnR
  have hχ : 1 < χ := lt_add_of_pos_right _ hθ
  have hχ0 : 0 < χ := zero_lt_one.trans hχ
  have hd : 0 < d := by dsimp [d]; linarith only [hθ, p.one_lt]
  let b := p.val*χ
  have hb : 0 < b := mul_pos p.pos hχ0
  let B := (2:ℝ)^(b+d)
  have hB : 1 < B := Real.one_lt_rpow (by norm_num) (add_pos hb hd)
  have hB0 := zero_lt_one.trans hB
  let A₀ := C * (4:ℝ)^d * (2:ℝ)^b
  have hA₀ : 0 < A₀ := by dsimp [A₀]; positivity
  let K := (A₀ * B^((χ-1)⁻¹))^(1/d)
  have hK : 0 < K := Real.rpow_pos_of_pos (mul_pos hA₀ (Real.rpow_pos_of_pos hB0 _)) _
  have hKd : K^d = A₀ * B^((χ-1)⁻¹) := by
    dsimp only [K]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hd.ne', Real.rpow_one]
  refine ⟨K, hK, ?_⟩
  intro A _ U u G c hc hu hG hpath hroom r R M L hr hrR hR hM hL hmass huM
  dsimp only
  let g := R-r
  have hg : 0 < g := sub_pos.mpr hrR
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  let k := K * g^(-(b/d)) * M^(χ/d) * L^(θ/d)
  have hk : 0 < k := mul_pos (mul_pos (mul_pos hK (Real.rpow_pos_of_pos hg _))
    (Real.rpow_pos_of_pos hM0 _)) (Real.rpow_pos_of_pos hL _)
  have hkd : k^d = K^d*g^(-b)*M^χ*L^θ := by
    dsimp only [k]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hK.le (by positivity),
      ← Real.rpow_mul hg.le, ← Real.rpow_mul hM0.le, ← Real.rpow_mul hL.le, neg_mul,
      div_mul_cancel₀ _ hd.ne', div_mul_cancel₀ _ hd.ne', div_mul_cancel₀ _ hd.ne']
  let a (j : ℕ) := (2:ℝ)^(-(j:ℝ))
  have ha (j : ℕ) : 0 < a j := Real.rpow_pos_of_pos (by norm_num) _
  have ha₁ (j : ℕ) : a j ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg _))
  have haz : a 0 = 1 := by simp [a]
  have has (j : ℕ) : a (j+1) = a j/2 := by
    dsimp only [a]
    rw [Nat.cast_succ, neg_add, Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_neg_one, div_eq_mul_inv]
  let rj (j : ℕ) := r+g*a j
  let kj (j : ℕ) := k*(1-a j)
  let ε (j : ℕ) := k*a j/4
  have hε (j : ℕ) : 0 < ε j := div_pos (mul_pos hk (ha j)) (by norm_num)
  have hrj (j : ℕ) : r < rj j := lt_add_of_pos_right _ (mul_pos hg (ha j))
  have hRj (j : ℕ) : rj j ≤ R := by
    have h := mul_le_of_le_one_right hg.le (ha₁ j)
    dsimp [rj, g] at *
    linarith only [h]
  have hrg (j : ℕ) : rj j - rj (j+1) = g*a j/2 := by
    dsimp only [rj]
    rw [has]
    ring
  have hrj' (j : ℕ) : rj (j+1) < rj j := sub_pos.mp (hrg j ▸ div_pos (mul_pos hg (ha j)) (by norm_num))
  have hkj (j : ℕ) : 0 ≤ kj j := mul_nonneg hk.le (sub_nonneg.mpr (ha₁ j))
  have hkj' (j : ℕ) : kj j ≤ k := mul_le_of_le_one_right hk.le (sub_le_self _ (ha j).le)
  have hkg (j : ℕ) : kj (j+1) = kj j+2*ε j := by
    dsimp only [kj, ε]
    rw [has]
    ring
  let I (j : ℕ) := dgvUpperMoment u (rj j) (kj j)
  have hIz : I 0 = dgvUpperMoment u R 0 := by
    have hh : rj 0 = R := by dsimp only [rj, g]; rw [haz, mul_one]; ring
    simp only [I, hh, kj, haz, sub_self, mul_zero]
  have hI0 (j : ℕ) : 0 ≤ I j := integral_nonneg (fun _ => le_max_right _ _)
  let Y (j : ℕ) := I j/L
  have hY (j : ℕ) : 0 ≤ Y j := div_nonneg (hI0 j) hL.le
  have hY0 : Y 0 ≤ 1 := (div_le_one hL).2 (hIz ▸ hmass)
  have hbound (j : ℕ) :
      ∀ z ∈ Metric.ball (0 : Space n) (rj j) ×ˢ Icc (1-rj j) 1, u z ≤ M :=
    fun z hz => huM z (Set.prod_mono (Metric.ball_subset_ball (hRj j))
      (Icc_subset_Icc_left (sub_le_sub_left (hRj j) _)) hz)
  have hrec (j : ℕ) : Y (j+1) ≤ B^(-(χ-1)⁻¹) * B^j * Y j^χ := by
    have hh := hstep A hc hG hpath hroom (hr.trans (hrj (j+1))) (hrj' j) ((hRj j).trans hR)
      (hkj j) (hε j) hM (hbound j)
    rw [← hkg j] at hh
    rw [show 1-(p.val+p.val*2/(n:ℝ)) = -d by dsimp [d,θ]; ring] at hh
    change I (j+1) ≤ C * (ε j)^(-d) * ((rj j-rj (j+1))^(-p.val)*M*I j)^χ at hh
    have hEps : (ε j)^(-d) = (4:ℝ)^d * (k^d)⁻¹ * (a j)^(-d) := by
      dsimp only [ε]
      rw [Real.div_rpow (mul_nonneg hk.le (ha j).le) (by norm_num : (0:ℝ) ≤ 4),
        Real.mul_rpow hk.le (ha j).le, Real.rpow_neg hk.le, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4)]
      have h4 : 0 < (4:ℝ)^d := Real.rpow_pos_of_pos (by norm_num) _
      field_simp [h4.ne']
    have hGap' : (rj j-rj (j+1))^(-p.val*χ) =
        (2:ℝ)^b * g^(-b) * (a j)^(-b) := by
      rw [hrg, neg_mul, ← show b = p.val*χ from rfl, Real.div_rpow (mul_nonneg hg.le (ha j).le)
        (by norm_num : (0:ℝ) ≤ 2), Real.mul_rpow hg.le (ha j).le, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
      have h2 : 0 < (2:ℝ)^b := Real.rpow_pos_of_pos (by norm_num) _
      field_simp [h2.ne']
    have hA' : (a j)^(-d) * (a j)^(-b) = B^j := by
      rw [← Real.rpow_add (ha j), ← Real.rpow_natCast]
      dsimp only [a, B]
      rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      congr 1
      ring
    have hval : C * (ε j)^(-d) * ((rj j-rj (j+1))^(-p.val)*M*I j)^χ =
        (A₀*(g^(-b)*M^χ)*L^θ/k^d) * B^j * (Y j)^χ * L := by
      have hIy : I j = L * Y j := by dsimp only [Y]; field_simp [hL.ne']
      have hLχ : L^χ = L * L^θ := by dsimp only [χ]; rw [Real.rpow_add hL, Real.rpow_one]
      rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (hrj' j).le) _) hM0.le) (hI0 j),
        Real.mul_rpow (Real.rpow_nonneg (sub_nonneg.mpr (hrj' j).le) _) hM0.le,
        ← Real.rpow_mul (sub_nonneg.mpr (hrj' j).le), hGap', hEps, hIy,
        Real.mul_rpow hL.le (hY j), hLχ, ← hA']
      dsimp only [A₀]
      ring
    have hco : A₀*(g^(-b)*M^χ)*L^θ/k^d = B^(-(χ-1)⁻¹) := by
      rw [hkd, hKd, Real.rpow_neg hB0.le]
      have h1 := (Real.rpow_pos_of_pos hg (-b)).ne'
      have h2 := (Real.rpow_pos_of_pos hM0 χ).ne'
      have h3 := (Real.rpow_pos_of_pos hL θ).ne'
      have h4 := (Real.rpow_pos_of_pos hB0 ((χ-1)⁻¹)).ne'
      field_simp [hA₀.ne']
    rw [hval, hco] at hh
    exact (div_le_iff₀ hL).2 hh
  have hlim := Propagation.tendsto_zero_of_power_recurrence hB hχ Y hY hY0 le_rfl hrec
  have hIlim : Tendsto I atTop (𝓝 0) := by
    have hh : ∀ j, L*Y j = I j := by intro j; dsimp only [Y]; field_simp [hL.ne']
    simpa only [hh, mul_zero] using (tendsto_const_nhds (x := L)).mul hlim
  have hsub0 : closure (Metric.ball (0 : Space n) R) ×ˢ Icc (1-R) 1 ⊆ U :=
    (Set.prod_mono (closure_mono (Metric.ball_subset_ball hR)) (Icc_subset_Icc (sub_nonneg.mpr hR) hc.le)).trans hroom
  have hmu (v : ℝ) :
      dgvUpperWindow n v = volume.restrict (Metric.ball (0 : Space n) v ×ˢ Ioo (1-v) 1) :=
    Measure.prod_restrict _ _
  have hme (v : ℝ) (hv : v ≤ R) : AEStronglyMeasurable u (dgvUpperWindow n v) := by
    rw [hmu]
    exact (hu.mono ((Set.prod_mono (Metric.ball_subset_ball hv |>.trans subset_closure)
      ((Ioo_subset_Ioo_left (sub_le_sub_left hv _)).trans Ioo_subset_Icc_self)).trans hsub0)).aestronglyMeasurable
      ((Metric.isOpen_ball.prod isOpen_Ioo).measurableSet)
  have hUm (v : ℝ) (hv : v ≤ R) : ∀ᵐ z ∂dgvUpperWindow n v, u z ≤ M := by
    rw [hmu]
    filter_upwards [ae_restrict_mem ((Metric.isOpen_ball.prod isOpen_Ioo).measurableSet :
      MeasurableSet (Metric.ball (0 : Space n) v ×ˢ Ioo (1-v) 1))] with z hz
    exact huM z ⟨Metric.ball_subset_ball hv hz.1,
      (Ioo_subset_Ioo_left (sub_le_sub_left hv _) |>.trans Ioo_subset_Icc_self) hz.2⟩
  have hfin (j : ℕ) : dgvUpperMoment u r k ≤ I j := by
    have hj := dgv_upper_moment_integrable (hme _ (hRj j)) (hkj j) hM0.le (hUm _ (hRj j))
    have hj' := hj.mono_measure (dgv_upper_window_mono (hrj j).le)
    have hkr := dgv_upper_moment_integrable (hme _ hrR.le) hk.le hM0.le (hUm _ hrR.le)
    exact (integral_mono_ae hkr hj' (ae_of_all _ (fun z =>
      max_le_max_right _ (sub_le_sub_left (hkj' j) (u z))))).trans
      (integral_mono_measure (dgv_upper_window_mono (hrj j).le)
        (ae_of_all _ (fun z => le_max_right (u z-kj j) 0)) hj)
  have hzero : dgvUpperMoment u r k = 0 :=
    (le_of_tendsto_of_tendsto tendsto_const_nhds hIlim (Eventually.of_forall hfin)).antisymm (integral_nonneg (fun _ => le_max_right _ _))
  have hkr := dgv_upper_moment_integrable (hme _ hrR.le) hk.le hM0.le (hUm _ hrR.le)
  have hz := (integral_eq_zero_iff_of_nonneg (fun z => le_max_right (u z-k) 0) hkr).1 hzero
  let Q := Metric.ball (0 : Space n) r ×ˢ Ioo (1-r) 1
  have ho : IsOpen Q := Metric.isOpen_ball.prod isOpen_Ioo
  have hcl : closure Q = closure (Metric.ball (0 : Space n) r) ×ˢ Icc (1-r) 1 := by
    dsimp only [Q]
    rw [closure_prod_eq, closure_Ioo (sub_lt_self _ hr).ne]
  have hclU : closure Q ⊆ U := by
    rw [hcl]
    exact (Set.prod_mono (closure_mono (Metric.ball_subset_ball hrR.le))
      (Icc_subset_Icc_left (sub_le_sub_left hrR.le _))).trans hsub0
  have hQ : Q ⊆ U := subset_closure.trans hclU
  have hzc : ContinuousOn (fun z => max (u z-k) 0) Q :=
    ((continuous_id.max continuous_const).continuousOn).comp
      ((hu.mono hQ).sub continuousOn_const) (fun _ _ => mem_univ _)
  have hEq := Measure.eqOn_open_of_ae_eq (hmu r ▸ hz) ho hzc continuousOn_const
  have hqle : u '' Q ⊆ Iic k := by
    rintro _ ⟨z, hzQ, rfl⟩
    exact sub_nonpos.mp (max_eq_right_iff.mp (hEq hzQ))
  have hclose := ((hu.mono hclU).image_closure).trans (closure_minimal hqle isClosed_Iic)
  intro z hz
  exact hclose ⟨z, hcl.symm ▸ hz, rfl⟩

/-- In dimension at least two and the singular Wiener range, the normalized structural estimate in
DGV §A.4 applies to a continuous weak solution with a local L² path on a domain containing the
closed unit window. The mass budget may be any number at least one dominating the positive-part
integral on the unit window. -/
private theorem exists_dgv_unit_upper {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (hsing : p.val < 2) {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ),
      PParabolic.Coefficient.IsParabolic p A U u → HasLocalL2Path U u →
      closure (Metric.ball (0 : Space n) 1) ×ˢ Icc (0:ℝ) 1 ⊆ U →
      ∀ L : ℝ, 1 ≤ L → dgvUpperMoment u 1 0 ≤ L →
      let lam := (n : ℝ)*(p.val-2)+p.val
      ∀ z ∈ closure (Metric.ball (0 : Space n) (1/2)) ×ˢ Icc (1/2:ℝ) 1,
        u z ≤ C * L^(p.val/lam) := by
  obtain ⟨K, hK, hstep⟩ := exists_dgv_level_bound hn p hsing hν hΛ
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let lam := (n : ℝ)*(p.val-2)+p.val
  have hlam : 0 < lam := by
    have h := (hp.singular_threshold_and_energy hn p).1
    have hh := (div_lt_iff₀ (show 0 < (n:ℝ)+1 by positivity)).1 h
    dsimp only [lam]
    linarith only [hh]
  let θ := p.val/(n:ℝ)
  let χ := 1+θ
  let d := p.val+2*θ-1
  have hθ : 0 < θ := div_pos p.pos hnR
  have hχ : 0 < χ := add_pos zero_lt_one hθ
  have hd : 0 < d := by dsimp [d]; linarith only [hθ, p.one_lt]
  have hdiff : d-χ = lam/(n:ℝ) := by
    dsimp only [d, χ, θ, lam]
    field_simp [hnR.ne']
    ring
  have hlt : χ < d := sub_pos.mp (hdiff ▸ div_pos hlam hnR)
  let β := χ/d
  let a := θ/d
  let b := p.val*χ/d
  have hβ : β ∈ Ioo (0:ℝ) 1 := ⟨div_pos hχ hd, (div_lt_one hd).2 hlt⟩
  have ha : 0 < a := div_pos hθ hd
  have hb : 0 < b := div_pos (mul_pos p.pos hχ) hd
  have hβ' := sub_pos.mpr hβ.2
  let B := b/(1-β)
  have hB : 0 < B := div_pos hb hβ'
  have hexp : a+a*(β/(1-β)) = p.val/lam := by
    have he : 1-β = lam/((n:ℝ)*d) := by
      dsimp only [β]
      rw [show 1-χ/d = (d-χ)/d by field_simp [hd.ne']]
      rw [hdiff]
      field_simp [hnR.ne', hd.ne']
    calc
      _ = a/(1-β) := by field_simp [hβ'.ne']; ring
      _ = _ := by
        rw [he]
        dsimp only [a,θ]
        field_simp [hnR.ne', hd.ne', hlam.ne']
  let C₀ := K*(K/(1/2:ℝ))^(β/(1-β))
  have hC₀ : 0 < C₀ := mul_pos hK (Real.rpow_pos_of_pos (by positivity) _)
  obtain ⟨ratio, hRatio0, hRatio1, hRatio⟩ := exists_hole_filling_ratio (theta := 1/2)
    (by norm_num) (by norm_num) hB
  let C := (1+C₀)*(1/2:ℝ)^(-B)*(1-ratio)^(-B)/(1-(1/2)*ratio^(-B))
  have hC : 0 < C := by
    dsimp only [C]
    exact div_pos
      (mul_pos (mul_pos (add_pos zero_lt_one hC₀) (Real.rpow_pos_of_pos (by norm_num) _))
        (Real.rpow_pos_of_pos (sub_pos.mpr hRatio1) _)) (sub_pos.mpr hRatio)
  refine ⟨C, hC, ?_⟩
  intro A _ U u hu hpath hroom L hL hmass
  dsimp only
  obtain ⟨G, hG⟩ := hu.2
  let D (r : ℝ) := Metric.ball (0 : Space n) r
  let Q (r : ℝ) := closure (D r) ×ˢ Icc (1-r) 1
  have hcl : IsCompact (closure (D 1)) := Metric.isBounded_ball.isCompact_closure
  obtain ⟨V, I, _, hIo, hDV, hI, hVI⟩ :=
    generalized_tube_lemma hcl (s := closure (D 1)) (t := Icc (0:ℝ) 1)
      isCompact_Icc hG.1.isOpen hroom
  have hI₁ : I ∈ 𝓝 (1:ℝ) := hIo.mem_nhds (hI (right_mem_Icc.mpr (by norm_num)))
  obtain ⟨c, hc, hct⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds hI₁)
  have hroom' : closure (D 1) ×ˢ Icc (0:ℝ) c ⊆ U := by
    apply (Set.prod_mono hDV _).trans hVI
    intro x hx
    by_cases h : x ≤ 1
    · exact hI ⟨hx.1, h⟩
    · exact hct ⟨(lt_of_not_ge h).le, hx.2⟩
  have hQsub (r R : ℝ) (hrR : r ≤ R) : Q r ⊆ Q R :=
    Set.prod_mono (closure_mono (Metric.ball_subset_ball hrR)) (Icc_subset_Icc_left (sub_le_sub_left hrR _))
  have hQU (r : ℝ) (hr : r ≤ 1) : Q r ⊆ U :=
    (hQsub r 1 hr).trans (by simpa only [Q, sub_self] using hroom)
  have hQc (r : ℝ) : IsCompact (Q r) := Metric.isBounded_ball.isCompact_closure.prod isCompact_Icc
  have hbounded (r : ℝ) (hr : r ≤ 1) : BddAbove (u '' Q r) :=
    ((hQc r).image_of_continuousOn (hu.1.mono (hQU r hr))).bddAbove
  have hne (r : ℝ) (hr : 0 < r) : (u '' Q r).Nonempty :=
    ⟨u (0,1), mem_image_of_mem u ⟨subset_closure (Metric.mem_ball_self hr), right_mem_Icc.mpr
      (sub_le_self _ hr.le)⟩⟩
  let F (r : ℝ) := max 1 (sSup (u '' Q r))
  have hF0 (r : ℝ) : 1 ≤ F r := le_max_left _ _
  have hF (r : ℝ) (hr : r ≤ 1) (z : Space n × ℝ) (hz : z ∈ Q r) : u z ≤ F r :=
    (le_csSup (hbounded r hr) (mem_image_of_mem u hz)).trans (le_max_right _ _)
  have hFle (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) : F r ≤ F 1 := by
    apply max_le (hF0 1)
    exact csSup_le (hne r hr) (by rintro _ ⟨z, hz, rfl⟩; exact hF 1 le_rfl z (hQsub r 1 hr' hz))
  have hmass' (r : ℝ) (hr : r ≤ 1) : dgvUpperMoment u r 0 ≤ L := by
    have hme : AEStronglyMeasurable u (dgvUpperWindow n 1) := by
      rw [dgvUpperWindow, show cylinderMeasure (D 1) (1-1) 1 =
        volume.restrict (D 1 ×ˢ Ioo (1-1) 1) from Measure.prod_restrict _ _]
      exact (hu.1.mono ((Set.prod_mono subset_closure Ioo_subset_Icc_self).trans (hQU 1 le_rfl))).aestronglyMeasurable
        (Metric.isOpen_ball.prod isOpen_Ioo).measurableSet
    have hz : ∀ᵐ z ∂dgvUpperWindow n 1, u z ≤ F 1 := by
      rw [dgvUpperWindow, show cylinderMeasure (D 1) (1-1) 1 =
        volume.restrict (D 1 ×ˢ Ioo (1-1) 1) from Measure.prod_restrict _ _]
      filter_upwards [ae_restrict_mem ((Metric.isOpen_ball.prod isOpen_Ioo).measurableSet :
        MeasurableSet (D 1 ×ˢ Ioo ((1:ℝ)-1) 1))] with z hz
      exact hF 1 le_rfl z ⟨subset_closure hz.1, Ioo_subset_Icc_self hz.2⟩
    have hi := dgv_upper_moment_integrable hme (le_refl (0:ℝ)) (zero_le_one.trans (hF0 1)) hz
    exact (integral_mono_measure (dgv_upper_window_mono hr) (ae_of_all _ (fun z => le_max_right (u z-0) 0)) hi).trans hmass
  let L' := L^(p.val/lam)
  have hL0 := zero_lt_one.trans_le hL
  have hL' : 1 ≤ L' := Real.one_le_rpow hL (div_nonneg p.pos.le hlam.le)
  have hrec (r R : ℝ) (hr : (1/2:ℝ) ≤ r) (hrR : r < R) (hR : R < 1) :
      F r ≤ (1/2)*F R + (1+C₀)*L'*(R-r)^(-B) := by
    have hr0 : 0 < r := (by norm_num : (0:ℝ)<1/2).trans_le hr
    have hh := hstep A hc hu.1 hG hpath hroom' hr0 hrR hR.le (hF0 R) hL0 (hmass' R hR.le)
      (fun z hz => hF R hR.le z ⟨subset_closure hz.1, hz.2⟩)
    have hsup : sSup (u '' Q r) ≤ (K*L^a)*(R-r)^(-b)*(F R)^β := by
      apply csSup_le (hne r hr0)
      rintro _ ⟨z, hz, rfl⟩
      exact (hh z hz).trans_eq (by dsimp only [a, b, β, d, θ, χ]; ring)
    have hab := sublinear_radius_absorption hβ (mul_pos hK (Real.rpow_pos_of_pos hL0 a))
      (by norm_num : (0:ℝ)<1/2) (sub_pos.mpr hrR)
      (zero_le_one.trans (hF0 R)) (b := b)
    have heq : (K*L^a) * ((K*L^a)/(1/2:ℝ))^(β/(1-β)) = C₀*L' := by
      rw [show (K*L^a)/(1/2:ℝ) = (K/(1/2:ℝ))*L^a by ring,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hL0.le _),
        ← Real.rpow_mul hL0.le]
      dsimp only [C₀, L']
      rw [← hexp, Real.rpow_add hL0]
      ring
    rw [heq] at hab
    have hgap : 1 ≤ (R-r)^(-B) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (sub_pos.mpr hrR)
      (by linarith only [hr0,hR]) (neg_nonpos.mpr hB.le)
    have hprod : 1 ≤ L'*(R-r)^(-B) := one_le_mul_of_one_le_of_one_le hL' hgap
    have hnon : 0 ≤ (1/2:ℝ)*F R := mul_nonneg (by norm_num) (zero_le_one.trans (hF0 R))
    have hcoef : 0 ≤ C₀*L'*(R-r)^(-B) := by positivity
    apply max_le
    · linarith only [hprod, hnon, hcoef, show (1+C₀)*L'*(R-r)^(-B) =
        L'*(R-r)^(-B) + C₀*L'*(R-r)^(-B) by ring]
    · have h := hsup.trans hab
      change sSup (u '' Q r) ≤ (1/2)*F R + C₀*L'*(R-r)^(-B) at h
      linarith only [h, hprod, show (1+C₀)*L'*(R-r)^(-B) =
        L'*(R-r)^(-B) + C₀*L'*(R-r)^(-B) by ring]
  have hh := radius_hole_filling (M := F) (C := (1+C₀)*L') (B := F 1)
    (sigma := 1/2) (rho := 1) (theta := 1/2) (b := B) (lambda := ratio)
    (by norm_num) (by norm_num) (by norm_num) hRatio0 hRatio1 hRatio
    (fun r hr => hFle r ((by norm_num : (0:ℝ)<1/2).trans_le hr.1) hr.2.le) hrec
  intro z hz
  refine (hF (1/2) (by norm_num) z ?_).trans (hh.trans_eq ?_)
  · simpa only [Q, D, show (1:ℝ)-1/2 = 1/2 by norm_num] using hz
  · rw [show (1:ℝ)-1/2 = 1/2 by norm_num]
    dsimp only [C, L']
    ring

/-- For a nonnegative structural weak solution on the buffered region, a uniform spatial-mass
bound on the closed unit time window bounds the normalized mass moment by the same constant. -/
private theorem dgv_upper_moment_of_slices {n : ℕ} {p : Exponent} {A : StructureOperator n}
    {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ} (hu : PParabolic.Coefficient.IsWeakSolution p A U u)
    (hu0 : ∀ z ∈ U, 0 ≤ u z) (hroom : closure (Metric.ball (0 : Space n) 1) ×ˢ Icc (0:ℝ) 1 ⊆ U)
    {L : ℝ} (hL : ∀ τ : ClosedTime 0 1, realSliceMass (Metric.ball (0 : Space n) 1) u τ ≤ L) :
    dgvUpperMoment u 1 0 ≤ L := by
  obtain ⟨G, hG⟩ := hu
  let D := Metric.ball (0 : Space n) 1
  let μx := spatialMeasure D
  let μt := volume.restrict (Ioo (0:ℝ) 1)
  let μ := cylinderMeasure D 0 1
  have he := hG.1.rawEnergy.2.2 D Metric.isOpen_ball Metric.isBounded_ball.isCompact_closure
    0 1 zero_lt_one hroom
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (μx.prod μt))
  have hi : Integrable u μ := he.value_memLp.integrable p.q_one_lt.le
  have hnon : ∀ᵐ z ∂μ, 0 ≤ u z := by
    rw [show μ = volume.restrict (D ×ˢ Ioo (0:ℝ) 1) from Measure.prod_restrict _ _]
    filter_upwards [ae_restrict_mem ((Metric.isOpen_ball.prod isOpen_Ioo).measurableSet :
      MeasurableSet (D ×ˢ Ioo (0:ℝ) 1))] with z hz
    exact hu0 z (hroom ⟨subset_closure hz.1, Ioo_subset_Icc_self hz.2⟩)
  have heq : dgvUpperMoment u 1 0 = ∫ z, u z ∂μ := by
    simp only [dgvUpperMoment, dgvUpperWindow, sub_self, sub_zero]
    apply integral_congr_ae
    filter_upwards [hnon] with z hz
    exact max_eq_left hz
  rw [heq]
  change (∫ z, u z ∂μx.prod μt) ≤ L
  rw [integral_prod_symm _ hi]
  calc
    (∫ τ, ∫ x, u (x,τ) ∂μx ∂μt) ≤ ∫ _ : ℝ, L ∂μt := by
      apply integral_mono_ae hi.integral_prod_right (integrable_const L)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo (s := Ioo (0:ℝ) 1)] with τ hτ
      exact hL ⟨τ,Ioo_subset_Icc_self hτ⟩
    _ = L := by
      rw [integral_const, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
        ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]

private theorem dgv_scaled_upper_mass_power (n : ℕ) {p r h : ℝ}
    (hp : p < 2) (hr : 0 < r) (hh : 0 < h) (hlam : 0 < (n:ℝ)*(p-2)+p)
    {m : ℝ} (hm : 0 ≤ m) :
    let lam := (n:ℝ)*(p-2)+p
    let a := (h/r^p)^(1/(2-p))
    a * (((a*r^n)⁻¹*m)^(p/lam)) = h^(-(n:ℝ)/lam)*m^(p/lam) := by
  dsimp only
  let lam := (n:ℝ)*(p-2)+p
  let a := (h/r^p)^(1/(2-p))
  let b := p/lam
  have ha : 0 < a := Real.rpow_pos_of_pos (div_pos hh (Real.rpow_pos_of_pos hr _)) _
  have hlam' : 0 < lam := hlam
  have htwo : 0 < 2-p := sub_pos.mpr hp
  change a * (((a*r^n)⁻¹*m)^b) = h^(-(n:ℝ)/lam)*m^b
  rw [Real.mul_rpow (inv_nonneg.mpr (mul_nonneg ha.le (pow_nonneg hr.le _))) hm,
    Real.inv_rpow (mul_nonneg ha.le (pow_nonneg hr.le _)),
    Real.mul_rpow ha.le (pow_nonneg hr.le _), mul_inv, ← mul_assoc, ← Real.rpow_neg ha.le,
    ← Real.rpow_neg (pow_nonneg hr.le _)]
  have heq : a*a^(-b) = (h/r^p)^(-(n:ℝ)/lam) := by
    nth_rw 1 [← Real.rpow_one a]
    rw [← Real.rpow_add ha]
    dsimp only [a]
    rw [← Real.rpow_mul (by positivity)]
    congr 1
    dsimp only [b]
    field_simp [hlam'.ne', htwo.ne']
    dsimp only [lam]
    ring
  rw [← mul_assoc, heq, Real.div_rpow hh.le (Real.rpow_nonneg hr.le _),
    ← Real.rpow_mul hr.le, ← Real.rpow_natCast r n, ← Real.rpow_mul hr.le]
  have hx : p * (-(n:ℝ)/lam) = (n:ℝ)*(-b) := by dsimp only [b]; ring
  rw [hx, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr _).ne']

set_option linter.unusedVariables false in
/-- DGV Theorem 2.1 in the homogeneous structural class, on fitted
Pi-metric cubes and for the continuous representative. -/
theorem _root_.PParabolic.Coefficient.Internal.dgv_local_upper {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (hsing : p.val < 2) (ν Λ : ℝ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ)
      (hu : PParabolic.Coefficient.IsParabolic p A U u) (hnonneg : ∀ z ∈ U, 0 ≤ u z)
      (hL2 : HasLocalL2Path U u)
      (htrunc : ∀ k : ℝ, PParabolic.Coefficient.IsWeakSubsolution p A U (fun z => max (u z - k) 0) ∧
        PParabolic.Coefficient.IsWeakSubsolution p A U (fun z => max (k - u z) 0))
      (ρ : ℝ) (hρ : 0 < ρ) (y : Space n) (s t : ℝ) (hst : s < t),
      ((closure (Metric.ball y (2 * ρ))) ×ˢ Icc (2*s-t) t) ⊆ U →
      let lam := (n : ℝ) * (p.val - 2) + p.val
      ∀ z ∈ ((Metric.ball y ρ) ×ˢ Icc s t),
        u z ≤ γ * (t-s) ^ (-(n : ℝ) / lam) *
          (sInf ((fun τ => realSliceMass (Metric.ball y (2*ρ)) u τ) '' Ioo (2*s-t) t)) ^ (p.val / lam) +
          γ * ((t-s) / ρ ^ p.val) ^ (1 / (2 - p.val)) := by
  by_cases hdata : 0 < ν ∧ 0 < Λ
  · obtain ⟨C, hC, hUpper⟩ := exists_dgv_unit_upper hn p hp hsing hdata.1 hdata.2
    obtain ⟨D, hD, hMass⟩ := exists_unit_mass_comparison n p hsing hdata.1 hdata.2
    let lam := (n:ℝ)*(p.val-2)+p.val
    have hlam : 0 < lam := by
      have hh := (div_lt_iff₀ (show 0 < (n:ℝ)+1 by positivity)).1
        (hp.singular_threshold_and_energy hn p).1
      dsimp only [lam]
      linarith only [hh]
    let b := p.val/lam
    have hb : 0 < b := div_pos p.pos hlam
    let e := 1/(2-p.val)
    have he : 0 < e := one_div_pos.mpr (sub_pos.mpr hsing)
    let L₀ := C*((D+1)*(2:ℝ))^b
    have hL₀ : 0 < L₀ := mul_pos hC (Real.rpow_pos_of_pos (by positivity) _)
    let J := (2*(2:ℝ)^p.val)^e
    have hJ : 0 < J := Real.rpow_pos_of_pos (by positivity) _
    let γ := L₀*(1+J)
    have hγ : 0 < γ := mul_pos hL₀ (by positivity)
    refine ⟨γ, hγ, ?_⟩
    intro A _ U u hu hnon hL2 htrunc ρ hρ y s t hst hroom
    dsimp only
    intro z hz
    let x := z.1
    let t₀ := 2*s-t
    let H := t-t₀
    let r := ρ/2
    have hr : 0 < r := half_pos hρ
    have hH : 0 < H := by dsimp [H,t₀]; linarith only [hst]
    have hbase : t₀ < t := sub_pos.mp hH
    let q := (H/r^p.val)^e
    have hq : 0 < q := Real.rpow_pos_of_pos (div_pos hH (Real.rpow_pos_of_pos hr _)) _
    have hclock : q^(2-p.val)*r^p.val = H := by
      dsimp only [q,e]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (sub_pos.mpr hsing).ne',
        Real.rpow_one, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr _).ne']
    let z₀ : Space n × ℝ := (x,t₀)
    let F := affineSpaceTime x t₀ r H
    let V := F ⁻¹' U
    let v := scaledValue x t₀ r H q u
    let A' := positiveTimedAffineOperator p A z₀ r q H hr hq hH
    have hfactor : positiveAffineTimeMultiplier p r q H hr hq hH = 1 := by
      rw [positiveAffineTimeMultiplier_eq_affineTimeMultiplier]
      unfold affineTimeMultiplier
      rw [hclock, div_self hH.ne']
    let hA' : IsPStructure p ν Λ A' := by
      have hh := isPStructure_timedAffineOperator (p := p) (A := A) (ν := ν) (Λ := Λ) z₀ hr hq hH
      simpa only [hfactor, one_mul] using hh
    have hv : PParabolic.Coefficient.IsWeakSolution p A' V v := by
      have hh := (isWeakSolution_affine_iff (p := p) (A := A) (ν := ν) (Λ := Λ)
        (U := U) (u := u) (f := 0) z₀ hr hq hH).2 hu.2
      have hzero : positiveAffineSource z₀ r q H (0 : Space n × ℝ → ℝ) hr hq hH = 0 := by
        funext z
        change H/q*0 = 0
        exact mul_zero _
      rw [hzero] at hh
      exact hh
    have hV0 (w : Space n × ℝ) (hw : w ∈ V) : 0 ≤ v w :=
      mul_nonneg (inv_nonneg.mpr hq.le) (hnon _ hw)
    have hVm : ∀ᵐ w ∂volume.restrict V, 0 ≤ v w := by
      obtain ⟨G', hG'⟩ := hv
      exact (ae_restrict_mem hG'.1.isOpen.measurableSet).mono hV0
    have hvL2 : HasLocalL2Path V v := local_l2_path_affine z₀ hr hq hH hL2
    have hVc : ContinuousOn v V := by
      have hAc : Continuous F := by
        change Continuous (fun w : Space n × ℝ => (x+r • w.1, t₀+H*w.2))
        fun_prop
      exact continuousOn_const.mul (hu.1.comp hAc.continuousOn (fun _ hw => hw))
    have hfit : closure (Metric.ball x (r*2)) ⊆ Metric.ball y (2*ρ) := by
      intro w hw
      have hwx := Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hw)
      have hxy := Metric.mem_ball.mp hz.1
      have h := dist_triangle w x y
      exact Metric.mem_ball.mpr (by dsimp only [r] at hwx; linarith only [h,hwx,hxy])
    have hsp : affineSpace x r ⁻¹' closure (Metric.ball x (r*2)) =
        closure (Metric.ball (0 : Space n) 2) := by
      change (affineSpaceHomeomorph x hr) ⁻¹' closure (Metric.ball x (r*2)) = _
      rw [Homeomorph.preimage_closure,
        show (affineSpaceHomeomorph x hr) ⁻¹' Metric.ball x (r*2) = _ from affine_metric_ball_preimage x hr]
    have hVroom : closure (Metric.ball (0 : Space n) 2) ×ˢ Icc (0:ℝ) 1 ⊆ V := by
      intro w hw
      apply hroom
      refine ⟨subset_closure (hfit ?_), ?_⟩
      · change w.1 ∈ affineSpace x r ⁻¹' closure (Metric.ball x (r*2))
        rw [hsp]
        exact hw.1
      · change t₀ ≤ t₀+H*w.2 ∧ t₀+H*w.2 ≤ t
        have h₀ := mul_nonneg hH.le hw.2.1
        have h₁ := mul_le_of_le_one_right hH.le hw.2.2
        constructor <;> dsimp only [H] at * <;> linarith only [h₀,h₁]
    have hVroom' : closure (Metric.ball (0 : Space n) 1) ×ˢ Icc (0:ℝ) 1 ⊆ V :=
      (Set.prod_mono (closure_mono (Metric.ball_subset_ball (by norm_num))) subset_rfl).trans hVroom
    have hmass := hMass A' V v hv hVm hvL2 hVroom
    let κ := q*r^n
    have hκ : 0 < κ := mul_pos hq (pow_pos hr n)
    let T (τ : ℝ) := (τ-t₀)/H
    have hT (τ : ℝ) (hτ : τ ∈ Icc t₀ t) : T τ ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hτ.1) hH.le, (div_le_one hH).2 (sub_le_sub_right hτ.2 t₀)⟩
    have hTback (τ : ℝ) : t₀+H*T τ = τ := by dsimp [T]; field_simp [hH.ne']; ring
    let m (τ : ℝ) := realSliceMass (Metric.ball y (2*ρ)) u τ
    obtain ⟨P, hP⟩ := hL2 (Metric.ball y (2*ρ)) Metric.isOpen_ball Metric.isBounded_ball.isCompact_closure
      t₀ t hbase hroom
    have hm (τ : ℝ) (hτ : τ ∈ Icc t₀ t) : 0 ≤ m τ := by
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem (μ := volume) (Metric.isOpen_ball.measurableSet :
        MeasurableSet (Metric.ball y (2*ρ)))] with w hw
      exact hnon _ (hroom ⟨subset_closure hw, hτ⟩)
    have hMassLe (τ : ℝ) (hτ : τ ∈ Icc t₀ t) :
        realSliceMass (Metric.ball (0 : Space n) 2) v (T τ) ≤ κ⁻¹*m τ := by
      rw [affine_slice_mass x t₀ hr, hTback, ← mul_inv]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hκ.le)
      have hi := slice_integrable_of_path Metric.isBounded_ball P hP ⟨τ,hτ⟩
      have hn' : ∀ᵐ w ∂spatialMeasure (Metric.ball y (2*ρ)), 0 ≤ u (w,τ) := by
        filter_upwards [ae_restrict_mem (μ := volume) (Metric.isOpen_ball.measurableSet :
          MeasurableSet (Metric.ball y (2*ρ)))] with w hw
        exact hnon _ (hroom ⟨subset_closure hw, hτ⟩)
      exact setIntegral_mono_set hi hn' (ae_of_all _ (fun w hw => hfit (subset_closure hw)))
    let m₀ := sInf (m '' Ioo t₀ t)
    have hne : (m '' Ioo t₀ t).Nonempty := (nonempty_Ioo.mpr hbase).image m
    have hm₀ : 0 ≤ m₀ := le_csInf hne (by rintro _ ⟨τ,hτ,rfl⟩; exact hm τ (Ioo_subset_Icc_self hτ))
    let B := dgvUpperMoment v 1 0
    have hpair (τ : ℝ) (hτ : τ ∈ Ioo t₀ t) : B ≤ D*(κ⁻¹*m τ+1) := by
      apply dgv_upper_moment_of_slices hv hV0 hVroom'
      intro σ
      let τ' : ClosedTime 0 1 := ⟨T τ,hT τ (Ioo_subset_Icc_self hτ)⟩
      exact (hmass σ τ').trans (mul_le_mul_of_nonneg_left
        (add_le_add (hMassLe τ (Ioo_subset_Icc_self hτ)) le_rfl) hD.le)
    have hmin : κ*(B/D-1) ≤ m₀ := by
      apply le_csInf hne
      rintro _ ⟨τ,hτ,rfl⟩
      have hh : B/D ≤ κ⁻¹*m τ+1 := (div_le_iff₀ hD).2
        (by rw [mul_comm]; exact hpair τ hτ)
      have hh' : B/D-1 ≤ κ⁻¹*m τ := by linarith only [hh]
      exact (mul_le_mul_of_nonneg_left hh' hκ.le).trans_eq
        (by rw [← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul])
    have hB : B ≤ D*(κ⁻¹*m₀+1) := by
      have hh : B/D-1 ≤ κ⁻¹*m₀ := (le_inv_mul_iff₀ hκ).2
        hmin
      rw [mul_comm D]
      exact (div_le_iff₀ hD).1 (by linarith only [hh])
    let M₀ := κ⁻¹*m₀
    have hM₀ : 0 ≤ M₀ := mul_nonneg (inv_nonneg.mpr hκ.le) hm₀
    let L := (D+1)*(M₀+1)
    have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le (by linarith only [hD]) (by linarith only [hM₀])
    have hLB : B ≤ L := hB.trans (mul_le_mul_of_nonneg_right (by linarith only [hD])
      (by linarith only [hM₀]))
    have hTz : T z.2 ∈ Icc (1/2:ℝ) 1 := by
      refine ⟨(le_div_iff₀ hH).2 ?_, (hT z.2 ⟨by dsimp [t₀]; linarith only [hst,hz.2.1], hz.2.2⟩).2⟩
      dsimp [t₀,H]
      linarith only [hz.2.1]
    have hz' : (0,T z.2) ∈ closure (Metric.ball (0 : Space n) (1/2)) ×ˢ Icc (1/2:ℝ) 1 :=
      ⟨subset_closure (Metric.mem_ball_self (by norm_num)), hTz⟩
    have hh := hUpper A' V v ⟨hVc,hv⟩ hvL2 hVroom' L hL hLB (0,T z.2) hz'
    have hval : u z ≤ q*(C*L^b) := by
      change q⁻¹ * u (x+r • (0 : Space n),t₀+H*T z.2) ≤ C*L^b at hh
      rw [smul_zero, add_zero, hTback] at hh
      exact (inv_mul_le_iff₀ hq).1 hh
    have hsep : q*(C*L^b) ≤ L₀*(q*M₀^b) + L₀*q := by
      have hpow : (M₀+1)^b ≤ (2:ℝ)^b*(M₀^b+1) := by
        have hmax : M₀+1 ≤ 2*max 1 M₀ := by
          linarith only [le_max_left (1:ℝ) M₀, le_max_right (1:ℝ) M₀]
        refine (Real.rpow_le_rpow (by positivity) hmax hb.le).trans ?_
        rw [Real.mul_rpow (by norm_num) (le_trans zero_le_one (le_max_left _ _)),
          Real.rpow_max zero_le_one hM₀ hb.le, Real.one_rpow]
        exact mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_left (Real.rpow_nonneg hM₀ _)) (le_add_of_nonneg_right zero_le_one))
          (by positivity)
      dsimp only [L, L₀]
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by norm_num)]
      calc
        _ ≤ q*(C*((D+1)^b*(2^b*(M₀^b+1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpow (by positivity)) hC.le) hq.le
        _ = _ := by ring
    have hqMass : q*M₀^b = H^(-(n:ℝ)/lam)*m₀^b :=
      dgv_scaled_upper_mass_power n hsing hr hH hlam hm₀
    have hqerr : q = J*((t-s)/ρ^p.val)^e := by
      have hH' : H = 2*(t-s) := by dsimp only [H,t₀]; ring
      have hr' : r^p.val = ρ^p.val / (2:ℝ)^p.val := Real.div_rpow hρ.le (by norm_num) p.val
      have hscale : H/r^p.val = (2*2^p.val)*((t-s)/ρ^p.val) := by
        rw [hH', hr']
        field_simp [(Real.rpow_pos_of_pos hρ p.val).ne', (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) p.val).ne']
      dsimp only [q,J]
      rw [hscale, Real.mul_rpow (by positivity) (by positivity)]
    have hsep' : q*(C*L^b) ≤
        L₀*(H^(-(n:ℝ)/lam)*m₀^b) + L₀*(J*((t-s)/ρ^p.val)^e) :=
      hsep.trans_eq (by rw [hqMass, hqerr])
    have htime : H^(-(n:ℝ)/lam) ≤ (t-s)^(-(n:ℝ)/lam) :=
      Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hst) (by dsimp [H,t₀]; linarith only [hst])
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hlam.le)
    have hLγ : L₀ ≤ γ := le_mul_of_one_le_right hL₀.le (by linarith only [hJ])
    have hJγ : L₀*J ≤ γ := by dsimp only [γ]; rw [mul_add,mul_one]; exact le_add_of_nonneg_left hL₀.le
    refine hval.trans (hsep'.trans (add_le_add ?_ ?_))
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hLγ htime
        (Real.rpow_nonneg hH.le _) hγ.le) (Real.rpow_nonneg hm₀ _)
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hJγ (Real.rpow_nonneg (by positivity) _)
  · refine ⟨1, zero_lt_one, ?_⟩
    intro A inst
    exact (hdata ⟨inst.ν_pos, inst.Λ_pos⟩).elim

/-- In dimension at least two and for p < 2, the normalized DGV Lemma B.1 bounds a nonnegative
continuous structural weak solution with a local L² path from below by 1/2 on the closed half
cylinder when its unit-window sublevel measure is sufficiently small. -/
private theorem exists_dgv_small_deficit {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : p.val < 2)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ),
      PParabolic.Coefficient.IsParabolic p A U u → HasLocalL2Path U u →
      (∀ z ∈ U, 0 ≤ u z) →
      closure (Metric.ball (0 : Space n) 1) ×ˢ Icc (0:ℝ) 1 ⊆ U →
      (dgvUpperWindow n 1).real {z | u z < 1} ≤ ε →
      ∀ z ∈ closure (Metric.ball (0 : Space n) (1/2)) ×ˢ Icc (1/2:ℝ) 1,
        (1/2:ℝ) ≤ u z := by
  obtain ⟨K, hK, hstep⟩ := exists_dgv_level_bound hn p hp hν hΛ
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let θ := p.val/(n:ℝ)
  let χ := 1+θ
  let d := p.val+2*θ-1
  have hθ : 0 < θ := div_pos p.pos hnR
  have hd : 0 < d := by dsimp [d]; linarith only [hθ, p.one_lt]
  let a := θ/d
  let b := p.val*χ/d
  have ha : 0 < a := div_pos hθ hd
  let N := K*(1/2:ℝ)^(-b)
  have hN : 0 < N := mul_pos hK (Real.rpow_pos_of_pos (by norm_num) _)
  let ε := ((2*N)⁻¹)^(1/a)
  have ht : 0 < 2*N := mul_pos (by norm_num) hN
  have hε : 0 < ε := Real.rpow_pos_of_pos (inv_pos.mpr ht) _
  have hεa : N*ε^a = 1/2 := by
    dsimp only [ε]
    rw [← Real.rpow_mul (inv_nonneg.mpr ht.le), one_div_mul_cancel ha.ne', Real.rpow_one]
    field_simp [hN.ne']
  refine ⟨ε, hε, ?_⟩
  intro A _ U u hu hpath hu0 hroom hsmall
  obtain ⟨G, hG⟩ := hu.2
  let D := Metric.ball (0 : Space n) 1
  have hcl : IsCompact (closure D) := Metric.isBounded_ball.isCompact_closure
  obtain ⟨V, I, _, hIo, hDV, hI, hVI⟩ :=
    generalized_tube_lemma hcl (s := closure D) (t := Icc (0:ℝ) 1)
      isCompact_Icc hG.1.isOpen hroom
  have hI₁ : I ∈ 𝓝 (1:ℝ) := hIo.mem_nhds (hI (right_mem_Icc.mpr (by norm_num)))
  obtain ⟨c, hc, hct⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds hI₁)
  have hroom' : closure D ×ˢ Icc (0:ℝ) c ⊆ U := by
    apply (Set.prod_mono hDV _).trans hVI
    intro x hx
    by_cases h : x ≤ 1
    · exact hI ⟨hx.1, h⟩
    · exact hct ⟨(lt_of_not_ge h).le, hx.2⟩
  let v (z : Space n × ℝ) := 1-u z
  have hvc : ContinuousOn v U := continuousOn_const.sub hu.1
  have hvg : PParabolic.Coefficient.IsWeakSolutionWith p A U v (-G) := by
    simpa only [neg_zero] using hG.const_sub (ν := ν) (Λ := Λ) 1
  have hvpath : HasLocalL2Path U v := by
    intro D' ho hco s t hst hD'U
    obtain ⟨P,hP⟩ := hpath D' ho hco s t hst hD'U
    let : IsFiniteMeasure (spatialMeasure D') := isFiniteMeasure_restrict.mpr
      (hco.isBounded.subset subset_closure).measure_lt_top.ne
    let j : ValueLp D' := (memLp_const (μ := spatialMeasure D') (1:ℝ)).toLp (fun _ => 1)
    have hj : (j : Space n → ℝ) =ᵐ[spatialMeasure D'] fun _ => 1 :=
      (memLp_const (μ := spatialMeasure D') (1:ℝ)).coeFn_toLp
    refine ⟨shiftPath (-P) j, ?_⟩
    intro τ
    simpa only [v, Pi.neg_apply, sub_eq_add_neg, add_comm] using ((hP τ).neg.shift hj)
  have hv1 (z : Space n × ℝ) (hz : z ∈ D ×ˢ Icc (0:ℝ) 1) : v z ≤ 1 :=
    sub_le_self _ (hu0 z (hroom ⟨subset_closure hz.1, hz.2⟩))
  let μ := dgvUpperWindow n 1
  let Q := D ×ˢ Ioo (0:ℝ) 1
  have hμ : μ = volume.restrict Q := by
    change cylinderMeasure D (1-1) 1 = volume.restrict Q
    rw [sub_self]
    exact Measure.prod_restrict _ _
  have hQ : Q ⊆ U := fun z hz => hroom ⟨subset_closure hz.1, Ioo_subset_Icc_self hz.2⟩
  have hQo : IsOpen Q := Metric.isOpen_ball.prod isOpen_Ioo
  let S := Q ∩ {z | u z < 1}
  have hSo : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr fun z hz => inter_mem (hQo.mem_nhds hz.1) ?_
    exact ((hu.1.mono hQ).continuousAt (hQo.mem_nhds hz.1)).preimage_mem_nhds
      (Iio_mem_nhds hz.2)
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr
    Metric.isBounded_ball.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (dgvUpperWindow n 1) := by
    change IsFiniteMeasure (cylinderMeasure D (1-1) 1)
    rw [sub_self]
    exact inferInstanceAs (IsFiniteMeasure ((spatialMeasure D).prod (volume.restrict (Ioo (0:ℝ) 1))))
  have hs : μ.real S ≤ ε := (measureReal_mono (inter_subset_right : S ⊆ {z | u z < 1})
    (measure_ne_top μ _)).trans hsmall
  have hz : ∀ᵐ z ∂μ, z ∈ Q := hμ ▸ ae_restrict_mem hQo.measurableSet
  have hvM : ∀ᵐ z ∂μ, v z ≤ 1 := hz.mono fun z hz => hv1 z ⟨hz.1,Ioo_subset_Icc_self hz.2⟩
  have hvm : AEStronglyMeasurable v μ := by
    rw [hμ]
    exact (hvc.mono hQ).aestronglyMeasurable hQo.measurableSet
  have hi := dgv_upper_moment_integrable hvm (show (0:ℝ) ≤ 0 from le_rfl) zero_le_one hvM
  have hI : dgvUpperMoment v 1 0 ≤ ε := by
    refine (integral_mono_ae hi (integrable_const (1:ℝ) |>.indicator hSo.measurableSet) ?_).trans ?_
    · filter_upwards [hz] with z hz
      by_cases h : u z < 1
      · rw [indicator_of_mem (show z ∈ S from ⟨hz,h⟩)]
        exact max_le ((sub_le_self _ (le_refl 0)).trans (hv1 z ⟨hz.1,Ioo_subset_Icc_self hz.2⟩)) zero_le_one
      · rw [indicator_of_notMem (show z ∉ S from fun h' => h h'.2), sub_zero,
          max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
    · rw [integral_indicator hSo.measurableSet, integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_one]
      exact hs
  have hh := hstep A hc hvc hvg hvpath hroom' (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)
    (le_refl 1) (le_refl 1) hε hI
    (by simpa only [D, sub_self] using hv1)
  intro z hz
  have h := hh z (by simpa only [show (1:ℝ)-1/2=1/2 by norm_num] using hz)
  have hh' : v z ≤ N*ε^a := by
    simpa only [N, a, b, d, θ, χ, show (1:ℝ)-1/2=1/2 by norm_num, Real.one_rpow, mul_one] using h
  rw [hεa] at hh'
  dsimp only [v] at hh'
  linarith only [hh']

/-- A continuous entropy bounded by B and decreasing at speed c whenever
it stays above L reaches L within any waiting time strictly larger than B/c. -/
private theorem dgv_entropy_damping {F : ℝ → ℝ} {a t B L c : ℝ}
    (hat : a < t) (hF : ContinuousOn F (Icc a t)) (hB : F a ≤ B) (hL : 0 ≤ L)
    (hc : 0 < c) (hwait : B < c*(t-a))
    (hdec : ∀ s ∈ Ico a t, (∀ τ ∈ Ioo s t, L < F τ) → F t ≤ F s - c*(t-s)) :
    F t ≤ L := by
  by_contra! hbad
  let S := Icc a t ∩ F ⁻¹' Iic L
  by_cases hS : S.Nonempty
  · have hcompact : IsCompact S := by
      let : CompactSpace (Icc a t) := isCompact_iff_compactSpace.mp isCompact_Icc
      let S' := (fun x : Icc a t => F x) ⁻¹' Iic L
      have hclosed : IsClosed S' :=
        isClosed_Iic.preimage (continuousOn_iff_continuous_domRestrict.mp hF)
      have himg : (fun x : Icc a t => (x:ℝ)) '' S' = S := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨y.property, hy⟩
        · intro hx
          exact ⟨⟨x,hx.1⟩,hx.2,rfl⟩
      rw [← himg]
      exact hclosed.isCompact.image continuous_subtype_val
    obtain ⟨s, hs, hmax⟩ := hcompact.exists_isMaxOn hS continuous_id.continuousOn
    have hst : s < t := lt_of_le_of_ne hs.1.2 (by intro h; exact hbad.not_ge (h ▸ hs.2))
    have hhigh (τ : ℝ) (hτ : τ ∈ Ioo s t) : L < F τ := by
      by_contra! hτ'
      exact hτ.1.not_ge (hmax (show τ ∈ S from ⟨⟨hs.1.1.trans hτ.1.le, hτ.2.le⟩, hτ'⟩))
    have hh := hdec s ⟨hs.1.1,hst⟩ hhigh
    have hc' : 0 < c*(t-s) := mul_pos hc (sub_pos.mpr hst)
    have hsL : F s ≤ L := hs.2
    exact hbad.not_ge (by linarith only [hh,hc',hsL])
  · have hhigh (τ : ℝ) (hτ : τ ∈ Ioo a t) : L < F τ := by
      by_contra! hτ'
      exact hS ⟨τ,Ioo_subset_Icc_self hτ,hτ'⟩
    have hh := hdec a ⟨le_rfl,hat⟩ hhigh
    exact hbad.not_ge (by linarith only [hh,hB,hwait,hL])

/-- A smooth decreasing truncation of the negative-power test and its
logarithmic spatial profile. The derivative of the switch adds coercivity. -/
private theorem exists_dgv_log_multiplier (p : Exponent)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : ℝ) (N J Ψ χ : ℝ → ℝ) (L K : ℝ), 0 < B ∧
      ContDiff ℝ 1 N ∧ ContDiff ℝ 1 J ∧ ContDiff ℝ 1 Ψ ∧
      (∀ r, HasDerivAt J (N r) r) ∧ J 0 = 0 ∧
      (∀ r, 0 ≤ N r ∧ N r ≤ 1 ∧ |deriv N r| ≤ L ∧ |deriv Ψ r| ≤ K) ∧
      (∀ r, 0 ≤ χ r ∧ χ r ≤ 1) ∧
      (∀ r, 0 ≤ r → B*N r = χ r * (r+ε)^(1-p.val) ∧
        B*deriv N r ≤ χ r*(1-p.val)*(r+ε)^(-p.val) ∧
        deriv Ψ r = -(χ r/(r+ε))) ∧
      (∀ r, 1 ≤ r → Ψ r = 0 ∧ J r = J 1) ∧
      (∀ r ∈ Icc (0:ℝ) (1/2), Real.log ((1/2+ε)/(r+ε)) ≤ Ψ r) ∧
      (∀ r, 0 < r → 0 < J r) := by
  let e := 1-p.val
  have he : e < 0 := by dsimp [e]; linarith only [p.one_lt]
  let χ (r : ℝ) := Real.smoothTransition (2-2*r)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hχ0 (r : ℝ) : 0 ≤ χ r := Real.smoothTransition.nonneg _
  have hχ1 (r : ℝ) : χ r ≤ 1 := Real.smoothTransition.le_one _
  have hχz (r : ℝ) (hr : 1 ≤ r) : χ r = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hχo (r : ℝ) (hr : r ≤ 1/2) : χ r = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hχd (r : ℝ) : deriv χ r ≤ 0 := by
    apply Antitone.deriv_nonpos
    exact Real.smoothTransition.monotone.comp_antitone (fun x y h => by linarith)
  let S (r : ℝ) := Real.smoothTransition (2+4*(r/ε))
  let V (r : ℝ) := ε/2 + (r+ε/2)*S r
  have hS : ContDiff ℝ ∞ S := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hV : ContDiff ℝ ∞ V :=
    contDiff_const.add ((contDiff_id.add contDiff_const).mul hS)
  have hVlb (r : ℝ) : ε/2 ≤ V r := by
    rcases le_or_gt r (-ε/2) with hr | hr
    · have hSz : S r = 0 :=
        Real.smoothTransition.zero_of_nonpos (by
          have h := (div_le_iff₀ hε).2 (show r ≤ (-1/2)*ε by linarith)
          linarith)
      simp [V, hSz]
    · exact le_add_of_nonneg_right (mul_nonneg (by linarith) (Real.smoothTransition.nonneg _))
  have hVp (r : ℝ) : 0 < V r := (half_pos hε).trans_le (hVlb r)
  have hVe (r : ℝ) (hr : 0 ≤ r) : V =ᶠ[𝓝 r] fun x => x+ε := by
    filter_upwards [lt_mem_nhds (show -ε/4 < r by linarith)] with x hx
    have hSo : S x = 1 := Real.smoothTransition.one_of_one_le (by
      have h := (lt_div_iff₀ hε).2 (show (-1/4)*ε < x by linarith)
      linarith)
    simp only [V, hSo, mul_one]
    ring
  let B := (ε/2)^e
  have hB : 0 < B := Real.rpow_pos_of_pos (half_pos hε) _
  let N (r : ℝ) := χ r * (V r)^e/B
  have hN : ContDiff ℝ 1 N := by
    have hpow : ContDiff ℝ 1 (fun r => (V r)^e) :=
      (hV.of_le (by simp)).rpow_const_of_ne fun r => (hVp r).ne'
    exact ((hχ.of_le (by simp)).mul hpow).div_const B
  have hN0 (r : ℝ) : 0 ≤ N r :=
    div_nonneg (mul_nonneg (hχ0 r) (Real.rpow_nonneg (hVp r).le _)) hB.le
  have hN1 (r : ℝ) : N r ≤ 1 := by
    apply (div_le_one hB).2
    exact (mul_le_of_le_one_left (Real.rpow_nonneg (hVp r).le _) (hχ1 r)).trans
      (Real.rpow_le_rpow_of_nonpos (half_pos hε) (hVlb r) he.le)
  have hNd (r : ℝ) (hr : 0 ≤ r) :
      B*N r = χ r*(r+ε)^e ∧ B*deriv N r ≤ χ r*e*(r+ε)^(-p.val) := by
    have hve := hVe r hr
    have hv (r : ℝ) (hr : 0 ≤ r) : 0 < r+ε := add_pos_of_nonneg_of_pos hr hε
    have hd := ((hχ.differentiable (by simp) r).hasDerivAt.mul
      (((hasDerivAt_id r).add_const ε).rpow_const (p := e) (Or.inl (hv r hr).ne'))).div_const B
    have heq : N =ᶠ[𝓝 r] fun x => χ x*(x+ε)^e/B :=
      hve.mono (fun x hx => by dsimp [N]; rw [hx])
    refine ⟨?_, ?_⟩
    · rw [heq.eq_of_nhds]
      field_simp [hB.ne']
    · rw [(hd.congr_of_eventuallyEq heq).deriv]
      have hpow : e-1 = -p.val := by dsimp [e]; ring
      have h₀ : deriv χ r * (r+ε)^e ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (hχd r) (Real.rpow_nonneg (hv r hr).le _)
      simp only [id_eq, one_mul, hpow]
      calc
        _ = deriv χ r * (r+ε)^e + χ r*(e*(r+ε)^(-p.val)) := by field_simp [hB.ne']
        _ ≤ _ := by linarith only [h₀]
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := -ε/2) (b := (1:ℝ))).exists_bound_of_continuousOn
    (hN.continuous_deriv (by simp)).continuousOn
  have hNL (r : ℝ) : |deriv N r| ≤ max 0 L := by
    by_cases hr : r ∈ Icc (-ε/2) 1
    · exact (by simpa only [Real.norm_eq_abs] using hL r hr : |deriv N r| ≤ L).trans (le_max_right _ _)
    · have heq : N =ᶠ[𝓝 r] fun _ => if r < -ε/2 then 1 else 0 := by
        by_cases h : r < -ε/2
        · rw [if_pos h]
          filter_upwards [gt_mem_nhds h] with x hx
          have hSz : S x = 0 := Real.smoothTransition.zero_of_nonpos (by
            have hh := (div_lt_iff₀ hε).2 (show x < (-1/2)*ε by linarith)
            linarith)
          have hχx := hχo x (by linarith)
          simp [N, V, hSz, hχx, B, ne_of_gt hB]
        · rw [if_neg h]
          have hr' : 1 < r := by
            by_contra! h'
            exact hr ⟨le_of_not_gt h, h'⟩
          filter_upwards [lt_mem_nhds hr'] with x hx
          simp [N, hχz x hx.le]
      rw [heq.deriv_eq, deriv_const, abs_zero]
      exact le_max_left _ _
  let J (r : ℝ) := ∫ q in (0:ℝ)..r, N q
  let T (r : ℝ) := χ r/V r
  have hT : Continuous T := hχ.continuous.div hV.continuous fun r => (hVp r).ne'
  let Ψ (r : ℝ) := -(∫ q in (1:ℝ)..r, T q)
  have hj (r : ℝ) : HasDerivAt J (N r) r :=
    intervalIntegral.integral_hasDerivAt_right (hN.continuous.intervalIntegrable _ _)
      (hN.continuous.stronglyMeasurableAtFilter volume (𝓝 r)) hN.continuous.continuousAt
  have hψ (r : ℝ) : HasDerivAt Ψ (-T r) r :=
    (intervalIntegral.integral_hasDerivAt_right (hT.intervalIntegrable _ _)
      (hT.stronglyMeasurableAtFilter volume (𝓝 r)) hT.continuousAt).neg
  have hc {f F : ℝ → ℝ} (hF : Continuous F) (hf : ∀ x, HasDerivAt f (F x) x) :
      ContDiff ℝ 1 f := by
    rw [contDiff_one_iff_deriv, show deriv f = F from funext (fun x => (hf x).deriv)]
    exact ⟨fun x => (hf x).differentiableAt,hF⟩
  have hT0 (r : ℝ) : 0 ≤ T r := div_nonneg (hχ0 r) (hVp r).le
  refine ⟨B, N, J, Ψ, χ, max 0 L, (ε/2)⁻¹, hB, hN, hc hN.continuous hj, hc hT.neg hψ,
    hj, intervalIntegral.integral_same,
    fun r => ⟨hN0 r, hN1 r, hNL r, ?_⟩, fun r => ⟨hχ0 r,hχ1 r⟩, ?_, ?_, ?_, ?_⟩
  · rw [(hψ r).deriv, abs_neg, abs_of_nonneg (hT0 r)]
    exact (div_le_div_of_nonneg_right (hχ1 r) (hVp r).le).trans
      (by simpa only [one_div] using one_div_le_one_div_of_le (half_pos hε) (hVlb r))
  · intro r hr
    exact ⟨(hNd r hr).1, (hNd r hr).2, by rw [(hψ r).deriv]; unfold T; rw [show V r = r+ε from (hVe r hr).eq_of_nhds]⟩
  · intro r hr
    have hzero (f : ℝ → ℝ) (hf : ∀ q ∈ Icc 1 r, f q = 0) : ∫ q in (1:ℝ)..r, f q = 0 := by
      rw [intervalIntegral.integral_of_le hr]
      exact setIntegral_eq_zero_of_forall_eq_zero (μ := volume) fun q hq => hf q ⟨hq.1.le,hq.2⟩
    refine ⟨neg_eq_zero.mpr (hzero T (fun q hq => by simp [T, hχz q hq.1])), ?_⟩
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hN.continuous.intervalIntegrable (μ := volume) 0 1) (hN.continuous.intervalIntegrable 1 r)
    rw [hzero N (fun q hq => by simp [N, hχz q hq.1]), add_zero] at hadd
    exact hadd.symm
  · intro r hr
    have hhalf : IntervalIntegrable T volume r (1/2) := hT.intervalIntegrable _ _
    have hlog (x : ℝ) (hx : x ∈ uIcc r (1/2)) :
        HasDerivAt (fun x => Real.log (x+ε)) (T x) x := by
      rw [uIcc_of_le hr.2] at hx
      have hx0 := hr.1.trans hx.1
      have hd := ((hasDerivAt_id x).add_const ε).log (add_pos_of_nonneg_of_pos hx0 hε).ne'
      simpa only [id_eq, T, hχo x hx.2, (hVe x hx0).eq_of_nhds] using hd
    have hlogint := intervalIntegral.integral_eq_sub_of_hasDerivAt hlog hhalf
    rw [Real.log_div (by positivity) (add_pos_of_nonneg_of_pos hr.1 hε).ne', ← hlogint]
    have hpos := intervalIntegral.integral_nonneg (μ := volume) (by norm_num : (1:ℝ)/2 ≤ 1) (fun x _ => hT0 x)
    change _ ≤ -(∫ q in (1:ℝ)..r, T q)
    rw [← intervalIntegral.integral_symm, ← intervalIntegral.integral_add_adjacent_intervals
      hhalf (hT.intervalIntegrable (1/2) 1)]
    linarith only [hpos]
  · intro r hr
    change 0 < ∫ q in (0:ℝ)..r, N q
    apply intervalIntegral.integral_pos hr hN.continuous.continuousOn (fun q _ => hN0 q)
    refine ⟨min (r/2) (1/4), ⟨le_min (half_pos hr).le (by norm_num),
      (min_le_left _ _).trans (half_lt_self hr).le⟩, ?_⟩
    dsimp [N]
    rw [hχo _ ((min_le_right _ _).trans (by norm_num)), one_mul]
    exact div_pos (Real.rpow_pos_of_pos (hVp _) _) hB

/-- A scaled test with a monotone switch retains the negative-power Young
estimate even where the switch is varying. -/
private theorem exists_dgv_log_flux_bound (p : Exponent) (hp : p.val < 2)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (F G D : HilbertVec n) {v ξ χ N H T : ℝ},
      0 < v → 0 ≤ ξ → ξ ≤ 1 → 0 ≤ χ → χ ≤ 1 →
      ν * ‖G‖^p.val ≤ inner ℝ F G → ‖F‖ ≤ Λ * ‖G‖^(p.val - 1) →
      N = χ * v^(1-p.val) → H ≤ χ * (1-p.val)*v^(-p.val) → T = -(χ/v) →
      (ν * (p.val-1) / 2) * (ξ^2 * ‖T • G‖^p.val) - C * ‖D‖^p.val ≤
        -inner ℝ F ((ξ^2 * H) • G + (2 * ξ * N) • D) := by
  obtain ⟨C,hC,hflux⟩ := exists_negative_power_cutoff_bound p hp hν hΛ
    (show 1-p.val < 0 by linarith only [p.one_lt])
  refine ⟨C,hC,?_⟩
  intro n F G D v ξ χ N H T hv hξ0 hξ1 hχ0 hχ1 hcoer hgrowth hN hH hT
  have hh := mul_le_mul_of_nonneg_left (hflux F G D hv hξ0 hξ1 hcoer hgrowth) hχ0
  have hpow : 1-p.val+p.val-1 = 0 := by ring
  have he : 1-p.val-1 = -p.val := by ring
  rw [hpow, he, Real.rpow_zero, one_mul, neg_sub] at hh
  have hTp : ‖T • G‖^p.val ≤ χ * v^(-p.val) * ‖G‖^p.val := by
    rw [hT, norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg hχ0 hv.le),
      Real.mul_rpow (by positivity) (norm_nonneg _), Real.div_rpow hχ0 hv.le, Real.rpow_neg hv.le,
      div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_le_one hχ0 hχ1 p.one_lt.le)
        (inv_nonneg.mpr (Real.rpow_nonneg hv.le _))) (Real.rpow_nonneg (norm_nonneg _) _)
  have hc : 0 ≤ ν*(p.val-1)/2 := div_nonneg (mul_nonneg hν.le (sub_nonneg.mpr p.one_lt.le)) (by norm_num)
  have hco : 0 ≤ inner ℝ F G := (mul_nonneg hν.le (Real.rpow_nonneg (norm_nonneg _) _)).trans hcoer
  have hD₀ : 0 ≤ C * ‖D‖^p.val := by positivity
  calc
    _ ≤ χ * (ν * (p.val-1) / 2 * (ξ^2 * v^(-p.val) * ‖G‖^p.val) - C * ‖D‖^p.val) := by
      have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTp (sq_nonneg ξ)) hc
      have h₂ := mul_le_of_le_one_left hD₀ hχ1
      nlinarith only [h₁,h₂]
    _ ≤ χ * -inner ℝ F ((ξ^2 * (1-p.val) * v^(-p.val)) • G + (2*ξ*v^(1-p.val)) • D) := hh
    _ ≤ _ := by
      simp only [inner_add_right, real_inner_smul_right, hN]
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hH (sq_nonneg ξ)) hco
      nlinarith only [h]

/-- For a nonnegative structural weak solution with an energy profile on a slab with bounded open
base, the smooth spatial cutoff and the differentiable logarithmic test data in DGV §B.4 give
the integrated energy estimate on the tested closed interval. -/
private theorem dgv_log_cutoff_balance {n : ℕ} (p : Exponent)
    {ν Λ : ℝ} {A : StructureOperator n} [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {a c s t : ℝ} (has : a ≤ s) (hst : s < t) (htc : t < c)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a c) u G)
    (hE : HasEnergyOn p D a c u G)
    (P : HPath D s t) (hP : ∀ τ, IsIdentifiedSlice u P τ)
    (hpos : ∀ᵐ z ∂cylinderMeasure D s t, 0 ≤ u z)
    {ξ : Space n → ℝ} (hξ : ContDiff ℝ ∞ ξ) (hcξ : HasCompactSupport ξ)
    (hsξ : tsupport ξ ⊆ D) (hξ01 : ∀ x, 0 ≤ ξ x ∧ ξ x ≤ 1)
    {k ε B : ℝ} (hk : 0 < k) (hε : 0 < ε)
    {N J Ψ χ : ℝ → ℝ} (hN : ContDiff ℝ 1 N) (hJ : ContDiff ℝ 1 J)
    (hΨ : ContDiff ℝ 1 Ψ) (hNJ : ∀ r, HasDerivAt J (N r) r) (hJ0 : J 0 = 0)
    {L K : ℝ} (hbound : ∀ r, 0 ≤ N r ∧ N r ≤ 1 ∧ |deriv N r| ≤ L ∧ |deriv Ψ r| ≤ K)
    (hχ : ∀ r, 0 ≤ χ r ∧ χ r ≤ 1)
    (hdata : ∀ r, 0 ≤ r → B*N r = χ r * (r+ε)^(1-p.val) ∧
        B*deriv N r ≤ χ r*(1-p.val)*(r+ε)^(-p.val) ∧ deriv Ψ r = -(χ r/(r+ε)))
    {C : ℝ}
    (hflux : ∀ (F G D : HilbertVec n) {v ξ χ N H T : ℝ},
      0 < v → 0 ≤ ξ → ξ ≤ 1 → 0 ≤ χ → χ ≤ 1 →
      ν * ‖G‖^p.val ≤ inner ℝ F G → ‖F‖ ≤ Λ * ‖G‖^(p.val - 1) →
      N = χ * v^(1-p.val) → H ≤ χ * (1-p.val)*v^(-p.val) → T = -(χ/v) →
      (ν * (p.val-1) / 2) * (ξ^2 * ‖T • G‖^p.val) - C * ‖D‖^p.val ≤
        -inner ℝ F ((ξ^2 * H) • G + (2 * ξ * N) • D)) :
    let E := fun z => ξ z.1^2 * ‖(deriv Ψ (u z/k)/k) • G z‖^p.val
    let X := fun z : Space n × ℝ => ‖smoothSpatialGradient ξ z.1‖^p.val
    let M := fun τ => ∫ x in D, ξ x^2 * (J 1-J (u (x,τ)/k))
    Integrable E (cylinderMeasure D s t) ∧
      B*k^(2-p.val)*(M t - M s) + (ν*(p.val-1)/2)*(∫ z, E z ∂cylinderMeasure D s t) ≤
        C*(∫ z, X z ∂cylinderMeasure D s t) := by
  intro E X M
  let μx := spatialMeasure D
  let μt := volume.restrict (Ioo s t)
  let μ := cylinderMeasure D s t
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (μx.prod μt))
  have hμ : μ ≤ volume := by
    rw [show μ = volume.restrict (spaceTimeCylinder D s t) from Measure.prod_restrict _ _]
    exact Measure.restrict_le_self
  have hsub : μ ≤ cylinderMeasure D a c :=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo has htc.le) le_rfl)
  let η : Space n → ℝ := ξ * ξ
  have hη : ContDiff ℝ ∞ η := hξ.mul hξ
  have hcη : HasCompactSupport η := hcξ.mul_left
  have hsη : tsupport η ⊆ D := tsupport_mul_subset_right.trans hsξ
  have hη0 (x : Space n) : 0 ≤ η x := mul_nonneg (hξ01 x).1 (hξ01 x).1
  have hηg (x : Space n) : smoothSpatialGradient η x = (2 * ξ x) • smoothSpatialGradient ξ x := by
    rw [FunctionSpaces.Internal.smoothSpatialGradient_mul (hξ.differentiable (by simp))
      (hξ.differentiable (by simp)), ← add_smul, two_mul]
  let N' (r : ℝ) := N (r/k)
  let J' (r : ℝ) := k*J (r/k)
  have hscale : ContDiff ℝ 1 (fun r : ℝ => r/k) := contDiff_id.div_const k
  have hNd (r : ℝ) : HasDerivAt N' (deriv N (r/k)/k) r := by
    simpa only [N', Function.comp_def, id_eq, div_eq_mul_inv, one_mul] using
      ((hN.differentiable (by simp) (r/k)).hasDerivAt.comp r ((hasDerivAt_id r).div_const k))
  have hJd (r : ℝ) : HasDerivAt J' (N' r) r := by
    have hh := ((hNJ (r/k)).comp r ((hasDerivAt_id r).div_const k)).const_mul k
    have hr : k*(N (r/k)*(1/k)) = N' r := by
      dsimp [N']
      field_simp [hk.ne']
    simpa only [Function.comp_def, id_eq, hr, J'] using hh
  let F := fun z => inner ℝ (A z (G z))
    ((η z.1 * deriv N' (u z)) • G z + N' (u z) • smoothSpatialGradient η z.1)
  have hJ'0 : J' 0 = 0 := by simp [J', hJ0]
  have hN'L (r : ℝ) : |deriv N' r| ≤ L/k := by
    rw [(hNd r).deriv, abs_div, abs_of_pos hk]
    exact div_le_div_of_nonneg_right (hbound _).2.2.1 hk.le
  obtain ⟨hFi,hbal⟩ := renormalized_cutoff_balance hD hb has hst htc (ν := ν) (Λ := Λ)
    hu hE P hP hη hcη hsη hη0 (hN.comp hscale) (contDiff_const.mul (hJ.comp hscale)) hJd hJ'0
    (fun r => (hbound (r/k)).1) (fun r => (hbound (r/k)).2.1) hN'L
  have hG := hE.gradient_memLp.mono_measure hsub
  let W (z : Space n × ℝ) := deriv Ψ (u z/k)/k
  have hW : MemLp W ⊤ μ := by
    refine memLp_top_of_bound ?_ (K/k) (Eventually.of_forall fun z => ?_)
    · exact ((hΨ.continuous_deriv (by simp)).comp (continuous_id.div_const k)
        |>.div_const k).comp_aestronglyMeasurable (hE.value_memLp.mono_measure hsub).aestronglyMeasurable
    · rw [Real.norm_eq_abs, show W z = deriv Ψ (u z/k)/k from rfl, abs_div, abs_of_pos hk]
      exact div_le_div_of_nonneg_right (hbound _).2.2.2 hk.le
  have hEi : Integrable E μ := by
    have hwg : MemLp (fun z => W z • G z) p.q μ := hW.smul hG
    have h := hwg.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
    rw [p.q_toReal] at h
    have hηm : MemLp (fun z : Space n × ℝ => η z.1) ⊤ μ :=
      (hη.continuous.memLp_of_hasCompactSupport hcη : MemLp η ⊤ μx).comp_fst μt
    apply (h.mul_of_top_left hηm).congr
    exact Eventually.of_forall fun z => by rw [Pi.mul_apply, mul_comm]; simp only [E, η, Pi.mul_apply, pow_two, W]
  have hXi : Integrable X μ := by
    have hg := FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hξ.of_le (by simp))
    have hgC := FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient hcξ
    have hgm : MemLp (fun x => ‖smoothSpatialGradient ξ x‖^p.val) ⊤ μx :=
      ((Real.continuous_rpow_const p.pos.le).comp hg.norm).memLp_of_hasCompactSupport
        (hgC.norm.rpow_const p.pos.ne')
    exact (hgm.comp_fst μt).integrable (by simp)
  let Z := B*k^(1-p.val)
  have hpoint : ∀ᵐ z ∂μ, (ν*(p.val-1)/2)*E z - C*X z ≤ -Z*F z := by
    filter_upwards [hpos, ae_mono hμ (IsPStructure.coercive (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)),
      ae_mono hμ (IsPStructure.growth (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))] with z hzp hzco hzgr
    let r := u z/k
    let v := k*(r+ε)
    have hr : 0 ≤ r := div_nonneg hzp hk.le
    have hv₀ := add_pos_of_nonneg_of_pos hr hε
    have hv : 0 < v := mul_pos hk hv₀
    obtain ⟨hn,hh,ht⟩ := hdata r hr
    have hn' : Z*N' (u z) = χ r*v^(1-p.val) := by
      change B*k^(1-p.val)*N r = _
      rw [show B*k^(1-p.val)*N r = k^(1-p.val)*(B*N r) by ring, hn,
        Real.mul_rpow hk.le hv₀.le]
      ring
    have hh' : Z*deriv N' (u z) ≤ χ r*(1-p.val)*v^(-p.val) := by
      rw [(hNd _).deriv, show Z*(deriv N (u z/k)/k) =
        (k^(1-p.val)/k)*(B*deriv N r) by unfold Z; ring,
        ← Real.rpow_sub_one hk.ne', show 1-p.val-1 = -p.val by ring,
        show v^(-p.val) = k^(-p.val)*(r+ε)^(-p.val) from Real.mul_rpow hk.le hv₀.le]
      have h := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hk.le (-p.val))
      calc
        _ ≤ k^(-p.val)*(χ r*(1-p.val)*(r+ε)^(-p.val)) := h
        _ = _ := by ring
    have ht' : W z = -(χ r/v) := by
      change deriv Ψ r/k = _
      rw [ht]
      dsimp [v]
      field_simp [hk.ne', hv₀.ne']
    have hh := hflux (A z (G z)) (G z) (smoothSpatialGradient ξ z.1)
      hv (hξ01 z.1).1 (hξ01 z.1).2 (hχ r).1 (hχ r).2 (hzco _) (hzgr _)
      hn' hh' ht'
    convert hh using 1
    simp only [F, hηg, η, Pi.mul_apply, inner_add_right, real_inner_smul_right, pow_two]
    ring
  have hI := integral_mono_ae
    ((hEi.const_mul (ν*(p.val-1)/2)).sub (hXi.const_mul C)) (hFi.const_mul (-Z)) hpoint
  change (∫ z, (ν*(p.val-1)/2)*E z - C*X z ∂μ) ≤ ∫ z, -Z*F z ∂μ at hI
  rw [integral_sub (hEi.const_mul _) (hXi.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul] at hI
  have hηm : MemLp η ⊤ μx := hη.continuous.memLp_of_hasCompactSupport hcη
  have hslic (τ : ClosedTime s t) : Integrable (fun x => η x * J (u (x,τ)/k)) μx := by
    have hu₂ : MemLp (fun x => u (x,τ)) 2 μx := (Lp.memLp (P τ)).ae_eq (hP τ).symm
    have hLJ := FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hJ
      (A := 1) (fun r => by rw [(hNJ r).deriv, abs_of_nonneg (hbound r).1]; exact (hbound r).2.1)
    have hu' : MemLp (fun x => u (x,τ)/k) 2 μx := by
      simpa only [div_eq_mul_inv, mul_comm] using hu₂.const_mul k⁻¹
    exact ((hLJ.comp_memLp hJ0 hu').integrable (by norm_num)).mul_of_top_right hηm
  have hM (τ : ClosedTime s t) : M τ =
      (∫ x, η x * J 1 ∂μx) - (∫ x, η x * J (u (x,τ)/k) ∂μx) := by
    change (∫ x, ξ x ^ 2 * (J 1 - J (u (x,τ)/k)) ∂μx) = _
    simp only [pow_two, ← Pi.mul_apply ξ ξ, ← show η = ξ*ξ from rfl, mul_sub]
    rw [integral_sub ((hηm.integrable (by simp)).mul_const _) (hslic τ)]
  have heq (τ : ℝ) : (∫ x in D, η x * J' (u (x,τ))) =
      k * (∫ x in D, η x * J (u (x,τ)/k)) := by
    rw [← integral_const_mul]
    congr 1
    funext x
    dsimp only [J']
    ring
  have hZk : Z*k = B*k^(2-p.val) := by
    rw [show 2-p.val = (1-p.val)+1 by ring, Real.rpow_add hk, Real.rpow_one]
    dsimp only [Z]
    ring
  refine ⟨hEi,?_⟩
  change (∫ x in D, η x * J' (u (x,t))) - (∫ x in D, η x * J' (u (x,s))) =
    -(∫ z, F z ∂μ) at hbal
  rw [heq, heq] at hbal
  have hbal' := congrArg (Z * ·) hbal
  rw [hM ⟨t,right_mem_Icc.mpr hst.le⟩, hM ⟨s,left_mem_Icc.mpr hst.le⟩, ← hZk]
  nlinarith only [hI,hbal']

/-- In dimension at least one, a continuous value with a spatial weak gradient on the ball cylinder
and a superlevel set of fixed relative measure on each slice give the spatial Poincaré bound
almost everywhere in time for a C¹ profile vanishing above one. -/
private theorem dgv_log_slice_poincare {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    {R β : ℝ} (hR : 0 < R) (hβ : 0 < β) (hβ1 : β ≤ 1) {s t : ℝ}
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : HasEnergyOn p (Metric.ball 0 R) s t u G)
    (huC : ContinuousOn u (spaceTimeCylinder (Metric.ball 0 R) s t))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {L : ℝ} (hL : ∀ r, |deriv f r| ≤ L)
    (hfz : ∀ r, 1 < r → f r = 0)
    (hdonor : ∀ τ ∈ Ioo s t, β * (volume (Metric.ball (0 : Space n) R)).toReal ≤
      (volume (Metric.ball (0 : Space n) R ∩ {x | 1 < u (x,τ)})).toReal) :
    let D := Metric.ball (0 : Space n) R
    let H := fun z : Space n × ℝ => deriv f (u z) • G z
    ∀ᵐ τ ∂volume.restrict (Ioo s t),
      Integrable (fun x => ‖H (x,τ)‖^p.val) (spatialMeasure D) ∧
      (∫ x in D, |f (u (x,τ))|) ≤
        (2*R*(1+β⁻¹)*(n:ℝ) * ((volume D).toReal)^(1/p.val.conjExponent)) *
          (∫ x in D, ‖H (x,τ)‖^p.val)^(1/p.val) := by
  intro D H
  let μ := spatialMeasure D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  have hcub : {x : Space n | ∀ i, |x i| < R} = D := by
    ext x
    simp only [D, mem_ofPred_eq, Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hR, Real.norm_eq_abs]
  filter_upwards [ae_restrict_mem measurableSet_Ioo, Analysis.Internal.ae_memLp_sections p hu.value_memLp,
    Analysis.Internal.ae_memLp_sections p hu.gradient_memLp, hu.weakGradient] with τ hτ huv hG hgrad
  let v : FunctionSpaces.W1pFunction D p.q :=
    ⟨fun x => u (x,τ), fun x i => G (x,τ) i, huv, fun i => hG.eval_piLp i, hgrad⟩
  have hv := FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp huv hf hL
  have hH := FunctionSpaces.Internal.memLp_deriv_smul_of_global_deriv_bound huv.aestronglyMeasurable hG hf hL
  have hHp : Integrable (fun x => ‖H (x,τ)‖^p.val) μ := by
    simpa only [p.q_toReal, H] using hH.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  refine ⟨hHp, ?_⟩
  have hfv : FunctionSpaces.HasWeakGradientOn D (fun x => f (u (x,τ))) (fun x => (H (x,τ)).toVec) := by
    have hh := FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.local_weakGradient_comp p
      (Metric.isOpen_ball : IsOpen D) (Metric.isBounded_ball : Bornology.IsBounded D) v hf hL
    convert hh using 1
    funext x i
    rfl
  let w : FunctionSpaces.Internal.W11Function D :=
    { toFun := fun x => f (u (x,τ))
      grad := fun x => (H (x,τ)).toVec
      memLp := hv.mono_exponent p.q_one_lt.le
      gradMemLp := fun i => (hH.eval_piLp i).mono_exponent p.q_one_lt.le
      hasWeakGradient := hfv }
  let S := D ∩ {x | 1 < u (x,τ)}
  have hSm : MeasurableSet S := by
    apply IsOpen.measurableSet
    refine isOpen_iff_mem_nhds.mpr fun x hx => inter_mem (Metric.isOpen_ball.mem_nhds hx.1) ?_
    have hcont : ContinuousOn (fun x => u (x,τ)) D :=
      huC.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx,hτ⟩)
    exact (hcont.continuousAt (Metric.isOpen_ball.mem_nhds hx.1)).preimage_mem_nhds (Ioi_mem_nhds hx.2)
  have hzero : ∀ᵐ x ∂volume.restrict S, w x = 0 :=
    (ae_restrict_mem hSm).mono fun x hx => hfz _ hx.2
  have hP : (∫ x in D, |f (u (x,τ))|) ≤ 2*R*(1+β⁻¹) *
      ∑ i : Fin n, ∫ x in D, |H (x,τ) i| := by
    have hh := Regularity.Internal.dr6_1_zero_set_poincare hn hR hβ hβ1
    rw [hcub] at hh
    exact hh w S hSm inter_subset_left (hdonor τ hτ) hzero
  have hcoord (i : Fin n) : (∫ x, |H (x,τ) i| ∂μ) ≤ ∫ x, ‖H (x,τ)‖ ∂μ :=
    integral_mono ((hH.eval_piLp i).integrable p.q_one_lt.le).abs
      (hH.integrable p.q_one_lt.le).norm fun x => by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (H (x,τ)) i
  have hsum : (∑ i : Fin n, ∫ x, |H (x,τ) i| ∂μ) ≤ (n:ℝ)*∫ x, ‖H (x,τ)‖ ∂μ := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcoord i)
  have hholder := integral_rpow_product_le (Real.HolderConjugate.conjExponent p.one_lt)
    (fun _ : Space n => (1:ℝ)) (fun x => ‖H (x,τ)‖^p.val)
    (integrable_const _) hHp (fun _ => zero_le_one) (fun _ => by positivity)
  have heq (x : Space n) : (‖H (x,τ)‖^p.val)^(1/p.val) = ‖H (x,τ)‖ := by
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel p.pos.ne', Real.rpow_one]
  have hholder' : (∫ x, ‖H (x,τ)‖ ∂μ) ≤
      ((volume D).toReal)^(1/p.val.conjExponent) * (∫ x in D, ‖H (x,τ)‖^p.val)^(1/p.val) := by
    simpa only [Real.one_rpow, one_mul, heq, integral_const, smul_eq_mul, mul_one,
      μ, spatialMeasure, measureReal_def, Measure.restrict_apply_univ] using hholder
  have hc : 0 ≤ 2*R*(1+β⁻¹) := by positivity
  calc
    _ ≤ _ := hP
    _ ≤ 2*R*(1+β⁻¹)*((n:ℝ)*∫ x, ‖H (x,τ)‖ ∂μ) := mul_le_mul_of_nonneg_left hsum hc
    _ ≤ 2*R*(1+β⁻¹)*((n:ℝ)*(((volume D).toReal)^(1/p.val.conjExponent) *
        (∫ x in D, ‖H (x,τ)‖^p.val)^(1/p.val))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hholder' (Nat.cast_nonneg _)) hc
    _ = _ := by ring

/-- The entropy is dominated by the low-set mass. Above the intermediate
entropy threshold, at least half the mass budget lies below the deeper level. -/
private theorem dgv_entropy_slice_split {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {w j : X → ℝ} {a b J₀ J₁ : ℝ} (hab : a ≤ b)
    (hj : Integrable j μ) (hw : AEMeasurable w μ)
    (h : ∀ᵐ x ∂μ, j x ≤ J₀ ∧ (a ≤ w x → j x ≤ J₁) ∧ (b ≤ w x → j x = 0)) :
    (∫ x, j x ∂μ) ≤ J₁*μ.real {x | w x < b} + (J₀-J₁)*μ.real {x | w x < a} := by
  let S := {x | w x < a}
  let T := {x | w x < b}
  have hSm : NullMeasurableSet S μ := nullMeasurableSet_lt hw aemeasurable_const
  have hTm : NullMeasurableSet T μ := nullMeasurableSet_lt hw aemeasurable_const
  have hi := integral_mono_ae hj
    (((integrable_const J₁).indicator₀ hTm).add ((integrable_const (J₀-J₁)).indicator₀ hSm)) ?_
  · simp only [Pi.add_apply, integral_add ((integrable_const J₁).indicator₀ hTm)
      ((integrable_const (J₀-J₁)).indicator₀ hSm), integral_indicator₀ hTm, integral_indicator₀ hSm,
      integral_const, measureReal_restrict_apply_univ, smul_eq_mul] at hi
    simpa only [mul_comm] using hi
  · filter_upwards [h] with x hx
    by_cases hxa : x ∈ S
    · have hxb : x ∈ T := (show w x < a from hxa).trans_le hab
      rw [Pi.add_apply, indicator_of_mem hxa, indicator_of_mem hxb]
      linarith only [hx.1]
    · have ha' : a ≤ w x := le_of_not_gt hxa
      rw [Pi.add_apply, indicator_of_notMem hxa, add_zero]
      by_cases hxb : x ∈ T
      · rw [indicator_of_mem hxb]
        exact hx.2.1 ha'
      · rw [indicator_of_notMem hxb, hx.2.2 (le_of_not_gt hxb)]

private theorem dgv_entropy_slice_lower {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {w j : X → ℝ} {a J : ℝ} (hj : Integrable j μ) (hw : AEMeasurable w μ)
    (h : ∀ᵐ x ∂μ, 0 ≤ j x ∧ (w x < a → J ≤ j x)) :
    J * μ.real {x | w x < a} ≤ ∫ x, j x ∂μ := by
  let S := {x | w x < a}
  have hSm : NullMeasurableSet S μ := nullMeasurableSet_lt hw aemeasurable_const
  rw [mul_comm, ← show (∫ x in S, J ∂μ) = μ.real S * J by
    rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul], ← integral_indicator₀ hSm]
  apply integral_mono_ae ((integrable_const J).indicator₀ hSm) hj
  filter_upwards [h] with x hx
  by_cases hxs : x ∈ S
  · rw [indicator_of_mem hxs]
    exact hx.2 hxs
  · rw [indicator_of_notMem hxs]
    exact hx.1

/-- Iterate the late-time measure contraction using a fixed waiting time
per level. The initial level can be chosen after the number of steps. -/
private theorem exists_dgv_late_measure_level {d V b σ θ C kmax : ℝ}
    (hd : 0 < d) (hb : 0 < b) (hσ : σ ∈ Ioo (0:ℝ) 1)
    (hθ : θ ∈ Ioo (0:ℝ) 1) (hC : 0 < C) (hkmax : 0 < kmax) :
    ∃ k ∈ Ioc (0:ℝ) kmax, ∀ (Y : ℝ → ℝ → ℝ),
      (∀ k τ, Y k τ ≤ V) →
      (∀ τ, Monotone (fun k => Y k τ)) →
      (∀ k ∈ Ioc (0:ℝ) kmax, ∀ a ∈ Icc (0:ℝ) (1/4), ∀ B,
        b < B → (∀ τ ∈ Icc a 1, Y k τ ≤ B) →
        ∀ τ ∈ Icc (a + C*k^d) 1, Y (σ*k) τ ≤ θ*B) →
      ∀ τ ∈ Icc (1/4:ℝ) 1, Y k τ ≤ b := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, θ^N*V < b := by
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2).mul_const V
    have hmem : ∀ᶠ n : ℕ in atTop, θ^n*V ∈ Iio b :=
      hlim.eventually (Iio_mem_nhds (by simpa only [zero_mul] using hb))
    exact hmem.exists
  let w := 1/(4*(N+1):ℝ)
  have hw : 0 < w := by positivity
  let k₀ := min kmax ((w/C)^(1/d))
  have hk₀ : 0 < k₀ := lt_min hkmax (Real.rpow_pos_of_pos (div_pos hw hC) _)
  have hkw : C*k₀^d ≤ w := by
    have h := Real.rpow_le_rpow hk₀.le (min_le_right kmax ((w/C)^(1/d))) hd.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hd.ne', Real.rpow_one] at h
    calc
      _ ≤ C*(w/C) := mul_le_mul_of_nonneg_left h hC.le
      _ = w := by field_simp [hC.ne']
  let k (i : ℕ) := σ^i*k₀
  let a (i : ℕ) := (i:ℝ)*w
  have hk (i : ℕ) : k i ∈ Ioc (0:ℝ) kmax := by
    refine ⟨mul_pos (pow_pos hσ.1 i) hk₀, ?_⟩
    exact (mul_le_of_le_one_left hk₀.le (pow_le_one₀ hσ.1.le hσ.2.le)).trans
      (min_le_left _ _)
  have hak (i : ℕ) (hi : i ≤ N) : a i ∈ Icc (0:ℝ) (1/4) := by
    refine ⟨by dsimp [a]; positivity, ?_⟩
    have hh : (i:ℝ) ≤ (N:ℝ)+1 := by exact_mod_cast (show i ≤ N+1 by omega)
    dsimp [a,w]
    have hn' : 0 < (4*((N:ℝ)+1)) := by positivity
    rw [mul_one_div]
    exact (div_le_iff₀ hn').2 (by linarith)
  refine ⟨k N, hk N, ?_⟩
  intro Y hY hm hstep
  have hind (i : ℕ) (hi : i ≤ N) :
      ∀ τ ∈ Icc (a i) 1, Y (k i) τ ≤ max b (θ^i*V) := by
    induction i with
    | zero =>
      intro τ hτ
      exact (hY _ _).trans (by simp)
    | succ i ih =>
      have hi' : i ≤ N := by omega
      intro τ hτ
      have ha' : a (i+1) = a i+w := by simp [a, Nat.cast_add, add_mul]
      have hk' : k (i+1) = σ*k i := by simp only [k, pow_succ]; ring
      have hkw' : C*(k i)^d ≤ w := by
        apply le_trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hk i).1.le (mul_le_of_le_one_left hk₀.le
            (pow_le_one₀ hσ.1.le hσ.2.le)) hd.le) hC.le) hkw
      rw [ha'] at hτ
      by_cases hB : b < θ^i*V
      · have hh := hstep (k i) (hk i) (a i) (hak i hi') (θ^i*V) hB
          (fun r hr => (ih hi' r hr).trans_eq (max_eq_right hB.le))
          τ ⟨(add_le_add_right hkw' _).trans hτ.1, hτ.2⟩
        rw [hk', show θ^(i+1)*V = θ*(θ^i*V) by rw [pow_succ]; ring]
        exact hh.trans (le_max_right _ _)
      · have hki : k (i+1) ≤ k i := by
          rw [hk']
          exact mul_le_of_le_one_left (hk i).1.le hσ.2.le
        exact ((hm τ hki).trans ((ih hi' τ ⟨(le_add_of_nonneg_right hw.le).trans hτ.1,hτ.2⟩).trans_eq
          (max_eq_left (le_of_not_gt hB)))).trans (le_max_left _ _)
  intro τ hτ
  exact (hind N le_rfl τ ⟨(hak N le_rfl).2.trans hτ.1,hτ.2⟩).trans_eq (max_eq_left hN.le)

open Equation.LocalEnergy.Scaling in
private theorem dgv_affine_slice_measure {n : ℕ} (y : Space n) {ρ R : ℝ} (hρ : 0 < ρ)
    (S : Set (Space n)) :
    (spatialMeasure (Metric.ball (0 : Space n) R)).real (affineSpace y ρ ⁻¹' S) =
      (ρ^n)⁻¹ * (spatialMeasure (Metric.ball y (ρ*R))).real S := by
  let D := Metric.ball y (ρ*R)
  have he := (affineSpaceEquiv y hρ).measurableEmbedding.map_apply
    (μ := spatialMeasure (Metric.ball (0 : Space n) R)) S
  change Measure.map (affineSpace y ρ) (spatialMeasure (Metric.ball 0 R)) S =
    spatialMeasure (Metric.ball 0 R) (affineSpace y ρ ⁻¹' S) at he
  rw [← affine_metric_ball_preimage y hρ] at he
  change Measure.map (affineSpace y ρ) (volume.restrict (affineSpace y ρ ⁻¹' D)) S = _ at he
  rw [map_affineSpace_restrict y hρ D, Measure.smul_apply, smul_eq_mul] at he
  rw [← affine_metric_ball_preimage y hρ]
  change ((volume.restrict (affineSpace y ρ ⁻¹' D)) (affineSpace y ρ ⁻¹' S)).toReal =
    (ρ^n)⁻¹ * ((volume.restrict D) S).toReal
  rw [← he, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

open Equation.LocalEnergy.Scaling in
/-- Finish Appendix B on an intrinsic backward cylinder ending at the
requested time. The normalized clock leaves the structure constants fixed. -/
private theorem dgv_deficit_to_terminal_bound {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : p.val < 2)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ b kmax : ℝ, 0 < b ∧ kmax ∈ Ioc (0:ℝ) 1 ∧
      ∀ (A : StructureOperator n) [IsPStructure p ν Λ A] (U : Set (Space n × ℝ))
        (u : Space n × ℝ → ℝ),
        PParabolic.Coefficient.IsParabolic p A U u → HasLocalL2Path U u →
        (∀ z ∈ U, 0 ≤ u z) →
        closure (Metric.ball (0 : Space n) 4) ×ˢ Icc (0:ℝ) 1 ⊆ U →
        ∀ k ∈ Ioc (0:ℝ) kmax,
        (∀ τ ∈ Icc (1/4:ℝ) 1, (volume (Metric.ball (0 : Space n) 4 ∩ {x | u (x,τ) < k})).toReal ≤ b) →
        ∀ z ∈ Metric.ball (0 : Space n) 2 ×ˢ Icc (1/2:ℝ) 1, k/2 ≤ u z := by
  obtain ⟨ε,hε,hsmall⟩ := exists_dgv_small_deficit hn p hp hν hΛ
  let r : ℝ := 4
  let kmax := min 1 (((4*r^p.val)⁻¹)^(1/(2-p.val)))
  have hr : 0 < r := by norm_num [r]
  have hkmax : 0 < kmax := lt_min zero_lt_one (Real.rpow_pos_of_pos (inv_pos.mpr (mul_pos (by norm_num) (Real.rpow_pos_of_pos hr _))) _)
  let b := ε*r^n
  refine ⟨b,kmax,by dsimp [b]; positivity,⟨hkmax,min_le_left _ _⟩,?_⟩
  intro A _ U u hu hpath hu0 hroom k hk hmass z hz
  let h := k^(2-p.val)*r^p.val
  have hh : 0 < h := mul_pos (Real.rpow_pos_of_pos hk.1 _) (Real.rpow_pos_of_pos hr _)
  have hh' : h ≤ 1/4 := by
    have hh := Real.rpow_le_rpow hk.1.le (hk.2.trans (min_le_right _ _)) (sub_nonneg.mpr hp.le)
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (sub_pos.mpr hp).ne', Real.rpow_one] at hh
    calc
      _ ≤ (4*r^p.val)⁻¹*r^p.val := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = _ := by field_simp [ne_of_gt (Real.rpow_pos_of_pos hr p.val)]
  let d := z.2-h
  let z₀ : Space n × ℝ := (0,d)
  let e := affineSpaceTime (0 : Space n) d r h
  let V := e ⁻¹' U
  let v := scaledValue (0 : Space n) d r h k u
  let A' := positiveTimedAffineOperator p A z₀ r k h hr hk.1 hh
  have hfactor : positiveAffineTimeMultiplier p r k h hr hk.1 hh = 1 := by
    rw [positiveAffineTimeMultiplier_eq_affineTimeMultiplier]
    unfold affineTimeMultiplier
    exact div_self hh.ne'
  let hA' : IsPStructure p ν Λ A' := by
    have hh' := isPStructure_timedAffineOperator (p := p) (A := A) (ν := ν) (Λ := Λ) z₀ hr hk.1 hh
    simpa only [hfactor, one_mul] using hh'
  have hv : PParabolic.Coefficient.IsWeakSolution p A' V v := by
    have hh' := (isWeakSolution_affine_iff (p := p) (A := A) (ν := ν) (Λ := Λ)
      (U := U) (u := u) (f := 0) z₀ hr hk.1 hh).2 hu.2
    have hzero : positiveAffineSource z₀ r k h (0 : Space n × ℝ → ℝ) hr hk.1 hh = 0 := by
      funext w
      exact mul_zero _
    rw [hzero] at hh'
    exact hh'
  have hv0 (w : Space n × ℝ) (hw : w ∈ V) : 0 ≤ v w :=
    mul_nonneg (inv_nonneg.mpr hk.1.le) (hu0 _ hw)
  have hvc : ContinuousOn v V := by
    have he : Continuous e := by
      change Continuous (fun w : Space n × ℝ => (0+r • w.1, d+h*w.2))
      fun_prop
    exact continuousOn_const.mul (hu.1.comp he.continuousOn fun _ hw => hw)
  have htime (τ : ℝ) (hτ : τ ∈ Icc (0:ℝ) 1) : d+h*τ ∈ Icc (1/4:ℝ) 1 := by
    have hlo := mul_nonneg hh.le hτ.1
    have hhi := mul_le_of_le_one_right hh.le hτ.2
    exact ⟨by dsimp [d]; linarith only [hh',hz.2.1,hlo],
      by dsimp [d]; linarith only [hz.2.2,hhi]⟩
  have hsp : affineSpace (0 : Space n) r ⁻¹' closure (Metric.ball (0 : Space n) 4) =
      closure (Metric.ball (0 : Space n) 1) := by
    change (affineSpaceHomeomorph 0 hr) ⁻¹' closure (Metric.ball (0 : Space n) 4) = _
    rw [Homeomorph.preimage_closure]
    apply congrArg closure
    change affineSpace (0 : Space n) r ⁻¹' Metric.ball 0 r = _
    simpa only [mul_one] using affine_metric_ball_preimage (R := 1) (0 : Space n) hr
  have hvroom : closure (Metric.ball (0 : Space n) 1) ×ˢ Icc (0:ℝ) 1 ⊆ V := by
    intro w hw
    apply hroom
    refine ⟨?_,⟨(by norm_num : (0:ℝ) ≤ 1/4).trans (htime _ hw.2).1,(htime _ hw.2).2⟩⟩
    change w.1 ∈ affineSpace (0 : Space n) r ⁻¹' closure (Metric.ball (0 : Space n) 4)
    rw [hsp]
    exact hw.1
  have hlows (τ : ℝ) (hτ : τ ∈ Ioo (0:ℝ) 1) :
      (spatialMeasure (Metric.ball (0 : Space n) 1)).real {x | v (x,τ) < 1} ≤ ε := by
    let S := {x : Space n | u (x,d+h*τ) < k}
    have heq : {x | v (x,τ) < 1} = affineSpace (0 : Space n) r ⁻¹' S := by
      ext x
      change k⁻¹*u (affineSpace 0 r x,d+h*τ) < 1 ↔ u (affineSpace 0 r x,d+h*τ) < k
      rw [← div_eq_inv_mul, div_lt_one hk.1]
    rw [heq, dgv_affine_slice_measure _ hr, mul_one, measureReal_def, spatialMeasure,
      Measure.restrict_apply' Metric.isOpen_ball.measurableSet, inter_comm S]
    exact (mul_le_mul_of_nonneg_left (hmass _ (htime τ (Ioo_subset_Icc_self hτ))) (by positivity)).trans_eq
      (by dsimp [b]; field_simp [ne_of_gt (pow_pos hr n)])
  have hμ : dgvUpperWindow n 1 =
      (spatialMeasure (Metric.ball (0 : Space n) 1)).prod (volume.restrict (Ioo (0:ℝ) 1)) := by
    change cylinderMeasure (Metric.ball (0 : Space n) 1) (1-1) 1 = _
    rw [sub_self]
    rfl
  let Q := Metric.ball (0 : Space n) 1 ×ˢ Ioo (0:ℝ) 1
  let S := Q ∩ {w | v w < 1}
  have hQo : IsOpen Q := Metric.isOpen_ball.prod isOpen_Ioo
  have hQ : Q ⊆ V := fun w hw => hvroom ⟨subset_closure hw.1,Ioo_subset_Icc_self hw.2⟩
  have hSm : MeasurableSet S := by
    apply IsOpen.measurableSet
    refine isOpen_iff_mem_nhds.mpr fun w hw => inter_mem (hQo.mem_nhds hw.1) ?_
    exact ((hvc.mono hQ).continuousAt (hQo.mem_nhds hw.1)).preimage_mem_nhds (Iio_mem_nhds hw.2)
  have hμQ : dgvUpperWindow n 1 = volume.restrict Q := hμ.trans (Measure.prod_restrict _ _)
  have hmeasure : (dgvUpperWindow n 1).real {w | v w < 1} ≤ ε := by
    rw [hμQ, measureReal_def, Measure.restrict_apply' hQo.measurableSet, inter_comm]
    change (volume S).toReal ≤ ε
    have hh : (volume.restrict Q) S = volume S := by
      rw [Measure.restrict_apply hSm, inter_eq_left.mpr inter_subset_left]
    rw [← hh, ← hμQ, hμ]
    rw [Measure.prod_apply_symm hSm]
    apply (ENNReal.toReal_mono (by simp : ENNReal.ofReal ε ≠ ⊤) ?_).trans_eq
      (ENNReal.toReal_ofReal hε.le)
    calc
      _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal ε ∂volume.restrict (Ioo (0:ℝ) 1) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo (s := Ioo (0:ℝ) 1)] with τ hτ
        let μ := spatialMeasure (Metric.ball (0 : Space n) 1)
        have hpre : (fun x : Space n => (x,τ)) ⁻¹' S =
            Metric.ball (0 : Space n) 1 ∩ {x | v (x,τ) < 1} := by
          ext x
          simp [S,Q,hτ]
        have hme : μ ((fun x : Space n => (x,τ)) ⁻¹' S) = μ {x | v (x,τ) < 1} := by
          rw [hpre, inter_comm, ← Measure.restrict_apply' Metric.isOpen_ball.measurableSet]
          simp [μ, spatialMeasure, Measure.restrict_restrict, Metric.isOpen_ball.measurableSet]
        rw [hme, ← ENNReal.ofReal_toReal
          (show μ {x | v (x,τ) < 1} ≠ ⊤ by
            exact ne_of_lt ((measure_mono (subset_univ _)).trans_lt (by
              simp only [μ, spatialMeasure, Measure.restrict_apply_univ]
              exact Metric.isBounded_ball.measure_lt_top)))]
        exact ENNReal.ofReal_le_ofReal (hlows τ hτ)
      _ = _ := by simp [Real.volume_Ioo]
  have hres := hsmall A' V v ⟨hvc,hv⟩ (local_l2_path_affine z₀ hr hk.1 hh hpath) hv0 hvroom hmeasure
  let w : Space n × ℝ := ((affineSpaceHomeomorph (0 : Space n) hr).symm z.1,1)
  have hw : w ∈ closure (Metric.ball (0 : Space n) (1/2)) ×ˢ Icc (1/2:ℝ) 1 := by
    refine ⟨subset_closure ?_,right_mem_Icc.mpr (by norm_num)⟩
    rw [← affine_metric_ball_preimage (0 : Space n) (R := 1/2) hr]
    change affineSpaceHomeomorph (0 : Space n) hr
      ((affineSpaceHomeomorph (0 : Space n) hr).symm z.1) ∈ Metric.ball 0 (r*(1/2))
    rw [Homeomorph.apply_symm_apply, show r*(1/2:ℝ) = 2 by norm_num [r]]
    exact hz.1
  have hew : e w = z := by
    apply Prod.ext
    · exact (affineSpaceHomeomorph (0 : Space n) hr).apply_symm_apply z.1
    · change d+h*1 = z.2
      dsimp [d]
      ring
  have h := hres w hw
  change (1/2:ℝ) ≤ k⁻¹*u (e w) at h
  rw [hew, ← div_eq_inv_mul] at h
  linarith only [(le_div_iff₀ hk.1).1 h]

private theorem dgv_cube_volume {n : ℕ} {r : ℝ} (hr : 0 < r) :
    (volume (Metric.ball (0 : Space n) r)).toReal = (2*r)^n := by
  have heq : Metric.ball (0 : Space n) r = Set.univ.pi (fun _ : Fin n => Ioo (-r) r) := by
    ext x
    simp only [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr, Set.mem_pi, Set.mem_univ,
      true_implies, Real.norm_eq_abs, abs_lt, mem_Ioo]
  rw [heq, volume_pi_pi]
  simp only [Real.volume_Ioo, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*r)]

private theorem exists_dgv_cutoff_collar {n : ℕ} {b : ℝ} (hb : 0 < b) :
    ∃ R ∈ Ioo (4:ℝ) 8, (volume (Metric.ball (0 : Space n) 8 \ Metric.ball 0 R)).toReal ≤ b/4 := by
  let f (r : ℝ) := (2*r)^n
  have hfc : Continuous f := by fun_prop
  have h (r : ℝ) : r ∈ Ioo (4:ℝ) 8 → f 8-f r < b/4 →
      (volume (Metric.ball (0 : Space n) 8 \ Metric.ball 0 r)).toReal ≤ b/4 := by
    intro hr h
    change volume.real _ ≤ _
    rw [measureReal_sdiff (Metric.ball_subset_ball hr.2.le) Metric.isOpen_ball.measurableSet
      Metric.isBounded_ball.measure_lt_top.ne]
    rw [measureReal_def, measureReal_def, dgv_cube_volume (by norm_num : (0:ℝ)<8),
      dgv_cube_volume (by linarith only [hr.1] : 0 < r)]
    exact h.le
  have hd : ContinuousAt (fun r => f 8-f r) 8 := (continuous_const.sub hfc).continuousAt
  have hnear : {r | f 8-f r < b/4} ∈ 𝓝 (8:ℝ) :=
    hd.preimage_mem_nhds (Iio_mem_nhds (by simpa only [sub_self] using div_pos hb (by norm_num)))
  have he : (Ioo (4:ℝ) 8 ∩ {r | f 8-f r < b/4}).Nonempty := by
    have hne : NeBot (𝓝[<] (8:ℝ)) := nhdsWithin_Iio_neBot le_rfl
    have h₁ : Ioo (4:ℝ) 8 ∈ 𝓝[<] (8:ℝ) := Ioo_mem_nhdsLT (by norm_num)
    exact Filter.nonempty_of_mem (inter_mem h₁ (mem_nhdsWithin_of_mem_nhds hnear))
  obtain ⟨R,hR,hh⟩ := he
  exact ⟨R,hR,h R hR hh⟩

/-- Finite logarithmic measure iteration in the unit clock. -/
private theorem exists_dgv_unit_expansion {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : p.val < 2)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ η ∈ Ioo (0:ℝ) 1, ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ),
      PParabolic.Coefficient.IsParabolic p A U u → HasLocalL2Path U u →
      (∀ z ∈ U, 0 ≤ u z) →
      closure (Metric.ball (0 : Space n) 16) ×ˢ Icc (0:ℝ) 1 ⊆ U →
      (∀ τ ∈ Icc (0:ℝ) 1, α*(volume (Metric.ball (0 : Space n) 1)).toReal <
        (volume (Metric.ball (0 : Space n) 1 ∩ {x | 1 < u (x,τ)})).toReal) →
      ∀ z ∈ Metric.ball (0 : Space n) 2 ×ˢ Icc (1/2:ℝ) 1, η ≤ u z := by
  obtain ⟨b,kmax,hb,hkmax,hfinish⟩ := dgv_deficit_to_terminal_bound hn p hp hν hΛ
  obtain ⟨R,hR,hcollar⟩ := exists_dgv_cutoff_collar (n := n) hb
  obtain ⟨K,hK,hcut⟩ := exists_nested_cube_cutoff n
  let Ω := Metric.ball (0 : Space n) 8
  let D := Metric.ball (0 : Space n) R
  let μ := spatialMeasure Ω
  let V := (volume Ω).toReal
  have hV : 0 < V := by dsimp [V,Ω]; rw [dgv_cube_volume (by norm_num : (0:ℝ)<8)]; positivity
  have hRp : 0 < R := (by norm_num : (0:ℝ)<4).trans hR.1
  have hDΩ : D ⊆ Ω := Metric.ball_subset_ball hR.2.le
  obtain ⟨ξ,hξ,hξc,hξs,hξ01,hξD,hξg⟩ := hcut (0 : Space n) hRp hR.2
  let ηx : Space n → ℝ := fun x => ξ x^2
  have hηx0 (x : Space n) : 0 ≤ ηx x := sq_nonneg _
  have hηx1 (x : Space n) : ηx x ≤ 1 := pow_le_one₀ (hξ01 x).1 (hξ01 x).2
  have hηxc : Continuous ηx := hξ.continuous.pow 2
  let μw := μ.withDensity (fun x => ENNReal.ofReal (ηx x))
  have hμw : μw ≤ μ := by
    calc
      _ ≤ μ.withDensity 1 := withDensity_mono (ae_of_all μ fun x =>
        (ENNReal.ofReal_le_ofReal (hηx1 x)).trans_eq ENNReal.ofReal_one)
      _ = _ := withDensity_one
  have hμD : spatialMeasure D ≤ μw := by
    have hh := withDensity_mono (μ := μ) (ae_of_all μ
      (fun x => show D.indicator (fun _ => (1:ℝ≥0∞)) x ≤ ENNReal.ofReal (ηx x) by
        by_cases hx : x ∈ D
        · simp [hx, ηx, hξD x hx]
        · simp [hx]))
    change μ.withDensity (D.indicator 1) ≤ μw at hh
    rw [withDensity_indicator_one (Metric.isOpen_ball.measurableSet : MeasurableSet D)] at hh
    change (volume.restrict Ω).restrict D ≤ μw at hh
    rw [Measure.restrict_restrict (Metric.isOpen_ball.measurableSet : MeasurableSet D),
      inter_eq_left.mpr hDΩ] at hh
    exact hh
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  let : IsFiniteMeasure μw := isFiniteMeasure_of_le _ hμw
  have hmeasure (S : Set (Space n)) :
      (spatialMeasure D).real S ≤ μw.real S ∧ μw.real S ≤
        (spatialMeasure D).real S+b/4 := by
    constructor
    · exact ENNReal.toReal_mono (measure_ne_top μw S) (hμD S)
    · apply (ENNReal.toReal_mono (measure_ne_top μ S) (hμw S)).trans
      have hDm : MeasurableSet D := Metric.isOpen_ball.measurableSet
      have hh := measureReal_inter_add_sdiff (μ := μ) (s := S) hDm
      have hrest : μ.restrict D = spatialMeasure D := by
        change (volume.restrict Ω).restrict D = volume.restrict D
        rw [Measure.restrict_restrict hDm, inter_eq_left.mpr hDΩ]
      have h₁ : μ.real (S ∩ D) = (spatialMeasure D).real S := by
        rw [← hrest, measureReal_def, measureReal_def, Measure.restrict_apply' hDm]
      have h₂ : μ.real (univ \ D) ≤ b/4 := by
        have hDiff : univ \ D = Dᶜ := by ext x; simp
        rw [hDiff, measureReal_def]
        change ((volume.restrict Ω) Dᶜ).toReal ≤ b/4
        rw [Measure.restrict_apply' (Metric.isOpen_ball.measurableSet : MeasurableSet Ω), inter_comm]
        exact hcollar
      have hm := measureReal_mono (μ := μ) (sdiff_subset_sdiff_left (subset_univ S))
        (measure_ne_top μ (univ \ D))
      change μ.real S ≤ _
      rw [← hh, h₁]
      exact add_le_add le_rfl (hm.trans h₂)
  let β := α*(volume (Metric.ball (0 : Space n) 1)).toReal/V
  have hβ : 0 < β := by
    dsimp [β]
    rw [dgv_cube_volume (by norm_num : (0:ℝ)<1)]
    exact div_pos (mul_pos hα.1 (by positivity)) hV
  have hβV : β*V = α*(volume (Metric.ball (0 : Space n) 1)).toReal :=
    div_mul_cancel₀ _ hV.ne'
  have hβ1 : β ≤ 1 := by
    apply (div_le_one hV).2
    exact (mul_le_of_le_one_left ENNReal.toReal_nonneg hα.2.le).trans
      (measureReal_mono (Metric.ball_subset_ball (by norm_num : (1:ℝ) ≤ 8))
        Metric.isBounded_ball.measure_lt_top.ne)
  let KP := 2*R*(1+β⁻¹)*(n:ℝ)*((volume D).toReal)^(1/p.val.conjExponent)
  have hKP : 0 < KP := by
    dsimp [KP,D]
    rw [dgv_cube_volume hRp]
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    positivity
  obtain ⟨C,hC,hflux⟩ := exists_dgv_log_flux_bound p hp hν hΛ
  let c₀ := ν*(p.val-1)/2
  have hc₀ : 0 < c₀ := div_pos (mul_pos hν (sub_pos.mpr p.one_lt)) (by norm_num)
  let X₀ := (K/(8-R))^p.val
  have hX₀ : 0 ≤ X₀ := Real.rpow_nonneg (div_nonneg hK.le (sub_nonneg.mpr hR.2.le)) _
  let e₀ := (C*X₀*V+1)/c₀
  have he₀ : 0 < e₀ := by dsimp [e₀]; positivity
  have hce : c₀*e₀ = C*X₀*V+1 := by dsimp [e₀]; field_simp [hc₀.ne']
  let P₀ := (KP*e₀^(1/p.val)+1)/(b/4)
  have hP₀ : 0 < P₀ := by dsimp [P₀]; positivity
  have hP₀e : P₀*(b/4) = KP*e₀^(1/p.val)+1 :=
    div_mul_cancel₀ _ (by positivity)
  let r := min (1/4:ℝ) (Real.exp (-P₀)/4)
  have hr : r ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_min (by norm_num) (by positivity),(min_le_left _ _).trans_lt (by norm_num)⟩
  obtain ⟨B,N,J,Ψ,χ,L,K',hB,hN,hJ,hΨ,hNJ,hJ0,hbounds,hχ,hdata,hflat,hlog,hJpos⟩ :=
    exists_dgv_log_multiplier p hr.1
  have hΨlow (v : ℝ) (hv0 : 0 ≤ v) (hv : v < r) : P₀ ≤ Ψ v := by
    have hrq : r ≤ 1/4 := min_le_left _ _
    have h := hlog v ⟨hv0,(hv.le.trans hrq).trans (by norm_num)⟩
    refine le_trans ?_ h
    rw [← Real.log_exp P₀]
    apply Real.log_le_log (Real.exp_pos _)
    apply (le_div_iff₀ (add_pos_of_nonneg_of_pos hv0 hr.1)).2
    have he : Real.exp P₀ * (r+r) ≤ 1/2 := by
      have hh := mul_le_mul_of_nonneg_left (show r+r ≤ Real.exp (-P₀)/4+Real.exp (-P₀)/4
        from add_le_add (min_le_right _ _) (min_le_right _ _)) (Real.exp_pos P₀).le
      calc
        _ ≤ _ := hh
        _ = _ := by
          rw [show Real.exp (-P₀)/4+Real.exp (-P₀)/4 = (1/2)*Real.exp (-P₀) by ring,
            ← mul_assoc, mul_comm (Real.exp P₀) (1/2), mul_assoc, ← Real.exp_add, add_neg_cancel,
            Real.exp_zero,mul_one]
    exact ((mul_le_mul_of_nonneg_left (add_le_add hv.le le_rfl) (Real.exp_pos P₀).le).trans he).trans
      (le_add_of_nonneg_right hr.1.le)
  let j (v : ℝ) := J 1-J v
  have hJmono : Monotone J := monotone_of_deriv_nonneg (hJ.differentiable (by simp))
    fun v => by rw [(hNJ v).deriv]; exact (hbounds v).1
  have hj0 (v : ℝ) : 0 ≤ j v := by
    rcases le_or_gt v 1 with hv | hv
    · exact sub_nonneg.mpr (hJmono hv)
    · exact sub_nonneg.mpr (hflat v hv.le).2.le
  have hjz (v : ℝ) (hv : 1 ≤ v) : j v = 0 := sub_eq_zero.mpr (hflat v hv).2.symm
  have hjanti : Antitone j := fun _ _ h => sub_le_sub_left (hJmono h) _
  have hjtop : 0 < j 0 := by simpa only [j,hJ0,sub_zero] using hJpos 1 zero_lt_one
  have hjr : j r < j 0 := by dsimp [j]; rw [hJ0]; linarith only [hJpos r hr.1]
  let m := (j 0+j r)/2
  have hm : 0 < m := half_pos (add_pos_of_pos_of_nonneg hjtop (hj0 r))
  have hmj : m < j 0 := by dsimp [m]; linarith only [hjr]
  have hmc : {x | m < j x} ∈ 𝓝 (0:ℝ) :=
    (continuous_const.sub hJ.continuous).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hmj)
  obtain ⟨σ,hσ,hσj⟩ : ∃ σ ∈ Ioo (0:ℝ) 1, m < j σ :=
    (Filter.nonempty_of_mem (inter_mem (Ioo_mem_nhdsGT zero_lt_one)
      (mem_nhdsWithin_of_mem_nhds hmc))).imp fun _ h => h
  let θ := m/j σ
  have hθ : θ ∈ Ioo (0:ℝ) 1 := ⟨div_pos hm (hm.trans hσj),(div_lt_one (hm.trans hσj)).2 hσj⟩
  let W := B*j 0*V+1
  have hW : 0 < W := by dsimp [W]; positivity
  obtain ⟨k,hk,hiterate⟩ := exists_dgv_late_measure_level (d := 2-p.val) (V := V)
    (b := b) (σ := σ) (θ := θ) (C := W) (kmax := kmax) (sub_pos.mpr hp) hb hσ hθ hW hkmax.1
  refine ⟨k/2,⟨half_pos hk.1,by linarith only [hk.2.trans hkmax.2]⟩,?_⟩
  intro A _ U u hu hpath hu0 hroom hdonor
  obtain ⟨G,hG⟩ := hu.2
  have hfit (a : ℝ) (ha : a ≤ 16) :
      closure (Metric.ball (0 : Space n) a) ×ˢ Icc (0:ℝ) 1 ⊆ U :=
    (Set.prod_mono (closure_mono (Metric.ball_subset_ball ha)) subset_rfl).trans hroom
  have hΩ : IsCompact (closure Ω) := Metric.isBounded_ball.isCompact_closure
  obtain ⟨V',I,_,hIo,hΩV,hI,hVI⟩ := generalized_tube_lemma hΩ isCompact_Icc
    hG.1.isOpen (hfit 8 (by norm_num))
  have hI₁ := hIo.mem_nhds (hI (right_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 1)))
  obtain ⟨c,hc,hct⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds hI₁)
  have hroomΩ : closure Ω ×ˢ Icc (0:ℝ) c ⊆ U := by
    apply (Set.prod_mono hΩV _).trans hVI
    intro τ hτ
    by_cases h : τ ≤ 1
    · exact hI ⟨hτ.1,h⟩
    · exact hct ⟨(lt_of_not_ge h).le,hτ.2⟩
  have hGΩ := hG.restrict (Metric.isOpen_ball.prod isOpen_Ioo : IsOpen (spaceTimeCylinder Ω 0 c))
    ((Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hroomΩ)
  have hEΩ := hG.1.rawEnergy.2.2 Ω Metric.isOpen_ball hΩ 0 c (by linarith) hroomΩ
  have hGD := hG.1.rawEnergy.2.2 D Metric.isOpen_ball Metric.isBounded_ball.isCompact_closure
    0 1 (by norm_num) (hfit R (by linarith only [hR.2]))
  have hDsub : spaceTimeCylinder D 0 1 ⊆ U :=
    (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans (hfit R (by linarith only [hR.2]))
  have hSliceC (τ : ℝ) (hτ : τ ∈ Icc (0:ℝ) 1) : ContinuousOn (fun x => u (x,τ)) Ω :=
    hu.1.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hx => hfit 8 (by norm_num) ⟨subset_closure hx,hτ⟩)
  have hSlice0 (τ : ℝ) (hτ : τ ∈ Icc (0:ℝ) 1) : ∀ᵐ x ∂μ, 0 ≤ u (x,τ) :=
    (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono
      (fun x hx => hu0 _ (hfit 8 (by norm_num) ⟨subset_closure hx,hτ⟩))
  have hSlice0w (τ : ℝ) (hτ : τ ∈ Icc (0:ℝ) 1) : ∀ᵐ x ∂μw, 0 ≤ u (x,τ) :=
    ae_mono hμw (hSlice0 τ hτ)
  let Y (q τ : ℝ) := μw.real {x | u (x,τ) < q}
  have hYD (q τ : ℝ) : (volume (D ∩ {x | u (x,τ) < q})).toReal ≤ Y q τ := by
    rw [inter_comm, ← Measure.restrict_apply' (Metric.isOpen_ball.measurableSet : MeasurableSet D)]
    exact (hmeasure {x | u (x,τ) < q}).1
  have hμV : μ.real univ = V := measureReal_restrict_apply_univ Ω
  have hYmax (q τ : ℝ) : Y q τ ≤ V :=
    (ENNReal.toReal_mono (measure_ne_top μ _) (hμw _)).trans
      ((measureReal_mono (subset_univ _) (measure_ne_top μ _)).trans_eq hμV)
  have hYmono (τ : ℝ) : Monotone (fun q => Y q τ) :=
    fun _ _ h => measureReal_mono (fun _ hx => lt_of_lt_of_le hx h) (measure_ne_top μw _)
  have hYstep (q : ℝ) (hq : q ∈ Ioc (0:ℝ) kmax) (a : ℝ) (ha : a ∈ Icc (0:ℝ) (1/4)) (Y₀ : ℝ)
      (hY₀ : b < Y₀) (hY : ∀ τ ∈ Icc a 1, Y q τ ≤ Y₀)
      (τ : ℝ) (hτ : τ ∈ Icc (a+W*q^(2-p.val)) 1) : Y (σ*q) τ ≤ θ*Y₀ := by
    let M (t : ℝ) := ∫ x in Ω, ξ x^2 * j (u (x,t)/q)
    let Z := B*q^(2-p.val)
    have hdq : 0 < q^(2-p.val) := Real.rpow_pos_of_pos hq.1 _
    have hZ : 0 < Z := mul_pos hB hdq
    have haτ : a < τ := (lt_add_of_pos_right _ (mul_pos hW hdq)).trans_le hτ.1
    have hτ' : τ ∈ Icc (0:ℝ) 1 := ⟨ha.1.trans haτ.le,hτ.2⟩
    have hM (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
        Integrable (fun x => j (u (x,t)/q)) μw ∧
        M t = ∫ x, j (u (x,t)/q) ∂μw := by
      have hm : AEStronglyMeasurable (fun x => j (u (x,t)/q)) μ :=
        ((continuous_const.sub hJ.continuous).comp_continuousOn ((hSliceC t ht).div_const q)).aestronglyMeasurable
          Metric.isOpen_ball.measurableSet
      refine ⟨Integrable.of_bound (hm.mono_measure hμw) (j 0) ?_,?_⟩
      · filter_upwards [hSlice0w t ht] with x hx
        rw [Real.norm_of_nonneg (hj0 _)]
        exact hjanti (div_nonneg hx hq.1.le)
      · change (∫ x, ηx x * j (u (x,t)/q) ∂μ) =
          ∫ x, j (u (x,t)/q) ∂μ.withDensity (ENNReal.ofReal ∘ ηx)
        rw [integral_withDensity_eq_integral_toReal_smul (ENNReal.measurable_ofReal.comp hηxc.measurable)
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by simp only [Function.comp_apply, smul_eq_mul, ENNReal.toReal_ofReal (hηx0 x)]
    have hsplit (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
        M t ≤ j r * Y q t + (j 0-j r)*Y (r*q) t := by
      rw [(hM t ht).2]
      have hw : AEMeasurable (fun x => u (x,t)/q) μ :=
        ((hSliceC t ht).div_const q).aemeasurable Metric.isOpen_ball.measurableSet
      have hh := dgv_entropy_slice_split (a := r) (b := 1) hr.2.le (hM t ht).1
        (hw.mono_measure hμw)
        (show ∀ᵐ x ∂μw, j (u (x,t)/q) ≤ j 0 ∧
            (r ≤ u (x,t)/q → j (u (x,t)/q) ≤ j r) ∧
            (1 ≤ u (x,t)/q → j (u (x,t)/q) = 0) from
          (hSlice0w t ht).mono (fun x hx =>
            ⟨hjanti (div_nonneg hx hq.1.le),fun h => hjanti h,fun h => hjz _ h⟩))
      simpa only [Y, div_lt_iff₀ hq.1, one_mul] using hh
    have hlower (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : j σ * Y (σ*q) t ≤ M t := by
      rw [(hM t ht).2]
      have hw : AEMeasurable (fun x => u (x,t)/q) μ :=
        ((hSliceC t ht).div_const q).aemeasurable Metric.isOpen_ball.measurableSet
      have hh := dgv_entropy_slice_lower (a := σ) (hM t ht).1 (hw.mono_measure hμw)
        (ae_of_all _ fun x => ⟨hj0 _,fun hx => hjanti hx.le⟩)
      simpa only [Y, div_lt_iff₀ hq.1] using hh
    have hMa : M a ≤ j 0*V := by
      have ha' : a ∈ Icc (0:ℝ) 1 := ⟨ha.1,ha.2.trans (by norm_num)⟩
      rw [(hM a ha').2]
      refine (integral_mono_ae (hM a ha').1 (integrable_const (j 0)) ?_).trans ?_
      · exact (hSlice0w a ha').mono (fun x hx => hjanti (div_nonneg hx hq.1.le))
      · rw [integral_const, smul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left
          ((ENNReal.toReal_mono (measure_ne_top μ _) (hμw univ)).trans_eq hμV) hjtop.le
    have hhigh_low (t : ℝ) (ht : t ∈ Icc a 1) (hhigh : m*Y₀ < M t) :
        b/4 ≤ (spatialMeasure D).real {x | u (x,t) < r*q} := by
      have hs := hsplit t ⟨ha.1.trans ht.1,ht.2⟩
      have hYt := mul_le_mul_of_nonneg_left (hY t ht) (hj0 r)
      have hh : Y₀/2 < Y (r*q) t := by
        apply lt_of_mul_lt_mul_left (a := j 0-j r) _ (sub_nonneg.mpr hjr.le)
        dsimp only [m] at hhigh
        nlinarith only [hs,hYt,hhigh]
      have hm' := (hmeasure {x | u (x,t) < r*q}).2
      linarith only [hh,hm',hY₀]
    obtain ⟨P,hP⟩ := hpath Ω Metric.isOpen_ball hΩ a τ haτ
      ((Set.prod_mono subset_rfl (Icc_subset_Icc ha.1 hτ.2)).trans (hfit 8 (by norm_num)))
    let f (v : ℝ) := J (v/q)
    have hfc : ContDiff ℝ 1 f := hJ.comp (contDiff_id.div_const q)
    have hfd (v : ℝ) : HasDerivAt f (N (v/q)/q) v := by
      simpa only [f, Function.comp_def, id_eq, div_eq_mul_inv, one_mul] using
        (hNJ (v/q)).comp v ((hasDerivAt_id v).div_const q)
    have hfl : ∀ v, |deriv f v| ≤ (1:ℝ≥0)/q := fun v => by
      rw [(hfd v).deriv, abs_of_nonneg (div_nonneg (hbounds _).1 hq.1.le)]
      exact div_le_div_of_nonneg_right (hbounds _).2.1 hq.1.le
    have hf0 : f 0 = 0 := by simp [f,hJ0]
    let Kf : ℝ≥0 := ⟨1/q,one_div_nonneg.mpr hq.1.le⟩
    have hLip := FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hfc (A := Kf) hfl
    have hηc : HasCompactSupport ηx := by
      rw [show ηx = ξ*ξ by funext x; exact pow_two _]
      exact hξc.mul_left
    have hcont : ContinuousOn (fun t => Z*M t) (Icc a τ) := by
      have hh := continuousOn_slice_moment P hP hLip hf0 (hηxc.memLp_of_hasCompactSupport hηc)
      have heq (t : ℝ) (ht : t ∈ Icc a τ) :
          M t = (∫ x in Ω, ηx x * J 1) - (∫ x in Ω, ηx x * f (u (x,t))) := by
        have hηm : MemLp ηx ⊤ μ := hηxc.memLp_of_hasCompactSupport hηc
        rw [← integral_sub ((hηm.integrable (by simp)).mul_const _) ?_]
        · apply integral_congr_ae
          exact Eventually.of_forall fun x => by dsimp [ηx,j,f]; ring
        · have hu₂ : MemLp (fun x => u (x,t)) 2 μ := (Lp.memLp (P ⟨t,ht⟩)).ae_eq (hP ⟨t,ht⟩).symm
          exact ((hLip.comp_memLp hf0 hu₂).integrable (by norm_num)).mul_of_top_right hηm
      have hMc : ContinuousOn M (Icc a τ) := (continuousOn_const.sub hh).congr heq
      exact continuousOn_const.mul hMc
    have hdec (s : ℝ) (hs : s ∈ Ico a τ) (hsup : ∀ t ∈ Ioo s τ, Z*(m*Y₀) < Z*M t) :
        Z*M τ ≤ Z*M s - 1*(τ-s) := by
      obtain ⟨P',hP'⟩ := hpath Ω Metric.isOpen_ball hΩ s τ hs.2
        ((Set.prod_mono subset_rfl (Icc_subset_Icc (ha.1.trans hs.1) hτ.2)).trans (hfit 8 (by norm_num)))
      have hpst : ∀ᵐ z ∂cylinderMeasure Ω s τ, 0 ≤ u z := by
        rw [show cylinderMeasure Ω s τ = volume.restrict (spaceTimeCylinder Ω s τ) from Measure.prod_restrict _ _]
        exact (ae_restrict_mem (Metric.isOpen_ball.prod isOpen_Ioo).measurableSet).mono
          (fun z hz => hu0 _ (hfit 8 (by norm_num) ⟨subset_closure hz.1,
            ⟨ha.1.trans (hs.1.trans hz.2.1.le),hz.2.2.le.trans hτ.2⟩⟩))
      let E (z : Space n × ℝ) := ξ z.1^2 * ‖(deriv Ψ (u z/q)/q) • G z‖^p.val
      let X (z : Space n × ℝ) := ‖smoothSpatialGradient ξ z.1‖^p.val
      obtain ⟨hEi,hEineq⟩ := dgv_log_cutoff_balance p Metric.isOpen_ball Metric.isBounded_ball
        (ha.1.trans hs.1) hs.2 (hτ.2.trans_lt hc) hGΩ hEΩ P' hP' hpst
        hξ hξc hξs hξ01 hq.1 hr.1 hN hJ hΨ hNJ hJ0 hbounds hχ hdata hflux
      change Integrable E (cylinderMeasure Ω s τ) at hEi
      change Z*(M τ-M s)+c₀*(∫ z, E z ∂cylinderMeasure Ω s τ) ≤
        C*(∫ z, X z ∂cylinderMeasure Ω s τ) at hEineq
      let Ψ' (v : ℝ) := Ψ (v/q)
      have hΨ' : ContDiff ℝ 1 Ψ' := hΨ.comp (contDiff_id.div_const q)
      have hΨ'd (v : ℝ) : deriv Ψ' v = deriv Ψ (v/q)/q := by
        have hh := ((hΨ.differentiable (by simp) (v/q)).hasDerivAt).comp v ((hasDerivAt_id v).div_const q)
        simpa only [Ψ', Function.comp_def, id_eq, div_eq_mul_inv, one_mul] using hh.deriv
      have hΨ'L (v : ℝ) : |deriv Ψ' v| ≤ K'/q := by
        rw [hΨ'd,abs_div,abs_of_pos hq.1]
        exact div_le_div_of_nonneg_right (hbounds _).2.2.2 hq.1.le
      have hdonD (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
          β*(volume D).toReal ≤ (volume (D ∩ {x | 1 < u (x,t)})).toReal := by
        calc
          _ ≤ β*V := mul_le_mul_of_nonneg_left (measureReal_mono hDΩ
            Metric.isBounded_ball.measure_lt_top.ne) hβ.le
          _ ≤ (volume (Metric.ball (0 : Space n) 1 ∩ {x | 1 < u (x,t)})).toReal := by
            rw [hβV]
            exact (hdonor t (Ioo_subset_Icc_self ht)).le
          _ ≤ _ := measureReal_mono (inter_subset_inter_left _ (Metric.ball_subset_ball (by linarith only [hR.1])))
            (measure_ne_top_of_subset inter_subset_left Metric.isBounded_ball.measure_lt_top.ne)
      have hPoin := dgv_log_slice_poincare (by omega : 1 ≤ n) p hRp hβ hβ1 hGD
        (hu.1.mono hDsub) hΨ' hΨ'L (fun v hv => (hflat _ ((le_div_iff₀ hq.1).2
          (by linarith only [hq.2.trans hkmax.2,hv]))).1) hdonD
      let μt := volume.restrict (Ioo s τ)
      change Integrable E (μ.prod μt) at hEi
      have hElo : e₀*(τ-s) ≤ ∫ z, E z ∂μ.prod μt := by
        rw [integral_prod_symm _ hEi]
        have hconst : (∫ _ : ℝ, e₀ ∂μt) = e₀*(τ-s) := by
          simp [μt, integral_const, measureReal_def, Real.volume_Ioo,
            sub_nonneg.mpr hs.2.le, mul_comm]
        rw [← hconst]
        apply integral_mono_ae (integrable_const _) hEi.integral_prod_right
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo (s := Ioo s τ),
          ae_mono (Measure.restrict_mono (Ioo_subset_Ioo (ha.1.trans hs.1) hτ.2) le_rfl) hPoin,
          hEi.prod_left_ae] with t ht htP htE
        change t ∈ Ioo s τ at ht
        have ht' : t ∈ Icc a 1 := ⟨hs.1.trans ht.1.le,ht.2.le.trans hτ.2⟩
        have hlo := hhigh_low t ht' (lt_of_mul_lt_mul_left (hsup t ht) hZ.le)
        let μD := spatialMeasure D
        have hμDμ : μD ≤ μ := Measure.restrict_mono hDΩ le_rfl
        let : IsFiniteMeasure μD := isFiniteMeasure_of_le _ hμDμ
        let H (x : Space n) := deriv Ψ' (u (x,t)) • G (x,t)
        have hEq : (fun x => E (x,t)) =ᵐ[μD] (fun x => ‖H x‖^p.val) := by
          filter_upwards [ae_restrict_mem (μ := volume) (Metric.isOpen_ball.measurableSet : MeasurableSet D)]
            with x hx
          simp [E,H,hΨ'd,hξD x hx]
        have hHD : (∫ x, ‖H x‖^p.val ∂μD) ≤ ∫ x, E (x,t) ∂μ := by
          rw [← integral_congr_ae hEq]
          exact setIntegral_mono_set htE (ae_of_all _ fun x => by positivity) (ae_of_all _ hDΩ)
        have hfi : Integrable (fun x => |Ψ' (u (x,t))|) μD := by
          let t' : ClosedTime a τ := ⟨t,⟨ht'.1,ht.2.le⟩⟩
          have hu₂ : MemLp (fun x => u (x,t)) 2 μ := (Lp.memLp (P t')).ae_eq (hP t').symm
          have hi := FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.memLp_comp hu₂ hΨ' hΨ'L
          exact ((hi.integrable (by norm_num)).abs).mono_measure hμDμ
        have hlow :
            P₀*(b/4) ≤ ∫ x, |Ψ' (u (x,t))| ∂μD := by
          have huMeas : AEMeasurable (fun x => u (x,t)) μ :=
            (hSliceC t ⟨ha.1.trans ht'.1,ht'.2⟩).aemeasurable Metric.isOpen_ball.measurableSet
          have hm : AEMeasurable (fun x => u (x,t)) μD := huMeas.mono_measure hμDμ
          have huPosD : ∀ᵐ x ∂μD, 0 ≤ u (x,t) := ae_mono hμDμ (hSlice0 t ⟨ha.1.trans ht'.1,ht'.2⟩)
          have he := dgv_entropy_slice_lower (J := P₀) hfi hm
            (show ∀ᵐ x ∂μD, 0 ≤ |Ψ' (u (x,t))| ∧
                (u (x,t) < r*q → P₀ ≤ |Ψ' (u (x,t))|) from
              huPosD.mono
              (fun x hx => ⟨abs_nonneg _,fun hh => (hΨlow _ (div_nonneg hx hq.1.le)
                ((div_lt_iff₀ hq.1).2 hh)).trans (le_abs_self _)⟩))
          exact (mul_le_mul_of_nonneg_left hlo hP₀.le).trans he
        by_contra! hsmall'
        have hbnd := hlow.trans htP.2
        have hbnd' := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (integral_nonneg (fun _ => by positivity))
            (hHD.trans hsmall'.le) (one_div_nonneg.mpr p.pos.le)) hKP.le
        rw [hP₀e] at hbnd
        linarith only [hbnd,hbnd']
      have hXhi : (∫ z, X z ∂cylinderMeasure Ω s τ) ≤ X₀*V*(τ-s) := by
        have hVprod : (cylinderMeasure Ω s τ).real univ = V*(τ-s) := by
          change (μ.prod μt).real univ = _
          rw [← univ_prod_univ, measureReal_prod_prod]
          simp [measureReal_def, μ, μt, spatialMeasure, Real.volume_Ioo, sub_nonneg.mpr hs.2.le, V]
        have hXm : AEStronglyMeasurable X (cylinderMeasure Ω s τ) :=
          ((Real.continuous_rpow_const p.pos.le).comp
            ((FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient
              (hξ.of_le (by simp))).norm.comp continuous_fst)).aestronglyMeasurable
        let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
        let : IsFiniteMeasure (cylinderMeasure Ω s τ) := inferInstanceAs (IsFiniteMeasure (μ.prod μt))
        have hpoint (z : Space n × ℝ) : X z ≤ X₀ :=
          Real.rpow_le_rpow (norm_nonneg _) (hξg _) p.pos.le
        have hXi := Integrable.of_bound hXm X₀ (ae_of_all _ fun z => by
          rw [Real.norm_of_nonneg (by dsimp [X]; positivity)]
          exact hpoint z)
        have hh := integral_mono hXi (integrable_const X₀) hpoint
        rw [integral_const, smul_eq_mul, hVprod] at hh
        nlinarith only [hh]
      change e₀*(τ-s) ≤ ∫ z, E z ∂cylinderMeasure Ω s τ at hElo
      have hl := mul_le_mul_of_nonneg_left hElo hc₀.le
      have hX := mul_le_mul_of_nonneg_left hXhi hC
      rw [← mul_assoc, hce] at hl
      nlinarith only [hEineq,hl,hX]
    have hwait : Z*(j 0*V) < 1*(τ-a) := by
      have hτw : a+W*q^(2-p.val) ≤ τ := hτ.1
      dsimp [W] at hτw
      dsimp [Z]
      nlinarith only [hτw,hdq]
    have hdamp := dgv_entropy_damping haτ hcont
      (mul_le_mul_of_nonneg_left hMa hZ.le) (mul_nonneg hZ.le (mul_nonneg hm.le (hb.le.trans hY₀.le)))
      zero_lt_one hwait hdec
    rw [show θ*Y₀ = (m*Y₀)/j σ by dsimp [θ]; ring]
    apply (le_div_iff₀ (hm.trans hσj)).2
    rw [mul_comm]
    exact (hlower τ hτ').trans (le_of_mul_le_mul_left hdamp hZ)
  apply hfinish A U u hu hpath hu0 (hfit 4 (by norm_num)) k hk
  intro τ hτ
  exact (measureReal_mono (inter_subset_inter_left _ (Metric.ball_subset_ball hR.1.le))
    (measure_ne_top_of_subset inter_subset_left Metric.isBounded_ball.measure_lt_top.ne)).trans
      ((hYD k τ).trans (hiterate Y hYmax hYmono hYstep τ hτ))

open Equation.LocalEnergy.Scaling in
set_option linter.unusedVariables false in
/-- DGV Theorem 2.3 in the homogeneous singular case. The expansion factor
is selected from the structural data and the two prescribed fractions. -/
theorem _root_.PParabolic.Coefficient.Internal.dgv_expansion_of_positivity {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (hsing : p.val < 2)
    (ν Λ : ℝ) (α δ : ℝ) (hα : α ∈ Ioo 0 1) (hδ : δ ∈ Ioo 0 1) :
    ∃ η ∈ Ioo (0 : ℝ) 1, ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (U : Set (Space n × ℝ)) (u : Space n × ℝ → ℝ)
      (hu : PParabolic.Coefficient.IsParabolic p A U u) (hnonneg : ∀ z ∈ U, 0 ≤ u z)
      (hL2 : HasLocalL2Path U u)
      (htrunc : ∀ k : ℝ, PParabolic.Coefficient.IsWeakSubsolution p A U (fun z => max (u z - k) 0) ∧
        PParabolic.Coefficient.IsWeakSubsolution p A U (fun z => max (k - u z) 0))
      (M ρ : ℝ) (hM : 0 < M) (hρ : 0 < ρ) (y : Space n) (s : ℝ),
      let ℓ := M ^ (2 - p.val) * (δ * ρ) ^ p.val;
      (closure (Metric.ball y (16*ρ)) ×ˢ Icc (s-ℓ) s) ⊆ U →
      (∀ τ ∈ Icc (s-ℓ) s, α * (volume (Metric.ball y (ρ))).toReal <
        (volume ((Metric.ball y (ρ)) ∩ {x | M < u (x,τ)})).toReal) →
      ∀ z ∈ ((Metric.ball y (2*ρ)) ×ˢ Ioc (s-(2:ℝ)^(-p.val)*ℓ) s), η*M ≤ u z := by
  by_cases hstructure : 0 < ν ∧ 0 < Λ
  · have hδp : 0 < δ^p.val := Real.rpow_pos_of_pos hδ.1 _
    obtain ⟨η,hη,hunit⟩ := exists_dgv_unit_expansion hn p hsing
      (mul_pos hδp hstructure.1) (mul_pos hδp hstructure.2) hα
    refine ⟨η,hη,?_⟩
    intro A inst U u hu hnonneg hL2 htrunc M ρ hM hρ y s ℓ hroom hdonor
    have hℓ : 0 < ℓ := mul_pos (Real.rpow_pos_of_pos hM _)
      (Real.rpow_pos_of_pos (mul_pos hδ.1 hρ) _)
    let a := s-ℓ
    let z₀ : Space n × ℝ := (y,a)
    let e := affineSpaceTime y a ρ ℓ
    let V := e ⁻¹' U
    let v := scaledValue y a ρ ℓ M u
    let A' := positiveTimedAffineOperator p A z₀ ρ M ℓ hρ hM hℓ
    have hfactor : positiveAffineTimeMultiplier p ρ M ℓ hρ hM hℓ = δ^p.val := by
      unfold positiveAffineTimeMultiplier affineTimeMultiplier
      dsimp only [ℓ]
      rw [Real.mul_rpow hδ.1.le hρ.le]
      have h := mul_pos (Real.rpow_pos_of_pos hM (2-p.val)) (Real.rpow_pos_of_pos hρ p.val)
      apply (div_eq_iff h.ne').2
      ring
    let hA' : IsPStructure p (δ^p.val*ν) (δ^p.val*Λ) A' := by
      have hh := isPStructure_timedAffineOperator (p := p) (A := A) (ν := ν) (Λ := Λ) z₀ hρ hM hℓ
      simpa only [hfactor] using hh
    have hv : PParabolic.Coefficient.IsWeakSolution p A' V v := by
      have hh := (isWeakSolution_affine_iff (p := p) (A := A) (ν := ν) (Λ := Λ)
        (U := U) (u := u) (f := 0) z₀ hρ hM hℓ).2 hu.2
      have hzero : positiveAffineSource z₀ ρ M ℓ (0 : Space n × ℝ → ℝ) hρ hM hℓ = 0 := by
        funext z
        exact mul_zero _
      rw [hzero] at hh
      exact hh
    have hv0 (w : Space n × ℝ) (hw : w ∈ V) : 0 ≤ v w :=
      mul_nonneg (inv_nonneg.mpr hM.le) (hnonneg _ hw)
    have hvc : ContinuousOn v V := by
      have he : Continuous e := by
        change Continuous (fun w : Space n × ℝ => (y+ρ • w.1,a+ℓ*w.2))
        fun_prop
      exact continuousOn_const.mul (hu.1.comp he.continuousOn fun _ hw => hw)
    have ht (τ : ℝ) (hτ : τ ∈ Icc (0:ℝ) 1) : a+ℓ*τ ∈ Icc (s-ℓ) s := by
      exact ⟨le_add_of_nonneg_right (mul_nonneg hℓ.le hτ.1),by
        dsimp [a]; linarith only [mul_le_of_le_one_right hℓ.le hτ.2]⟩
    have hsp : affineSpace y ρ ⁻¹' closure (Metric.ball y (16*ρ)) =
        closure (Metric.ball (0 : Space n) 16) := by
      rw [mul_comm (16:ℝ) ρ]
      change (affineSpaceHomeomorph y hρ) ⁻¹' closure (Metric.ball y (ρ*16)) = _
      rw [Homeomorph.preimage_closure]
      exact congrArg closure (affine_metric_ball_preimage (R := 16) y hρ)
    have hvroom : closure (Metric.ball (0 : Space n) 16) ×ˢ Icc (0 : ℝ) 1 ⊆ V := by
      intro w hw
      apply hroom
      refine ⟨?_,ht _ hw.2⟩
      change w.1 ∈ affineSpace y ρ ⁻¹' closure (Metric.ball y (16*ρ))
      rw [hsp]
      exact hw.1
    have hd (τ : ℝ) (hτ : τ ∈ Icc (0:ℝ) 1) :
        α*(volume (Metric.ball (0 : Space n) 1)).toReal <
          (volume (Metric.ball (0 : Space n) 1 ∩ {x | 1 < v (x,τ)})).toReal := by
      have hd' := hdonor _ (ht τ hτ)
      have hm (S : Set (Space n)) :
          (volume (Metric.ball (0 : Space n) 1 ∩ (affineSpace y ρ ⁻¹' S))).toReal =
            (ρ^n)⁻¹*(volume (Metric.ball y ρ ∩ S)).toReal := by
        have h := dgv_affine_slice_measure (R := 1) y hρ S
        simpa only [measureReal_def, spatialMeasure, Measure.restrict_apply' Metric.isOpen_ball.measurableSet,
          mul_one, inter_comm] using h
      have hm' := hm univ
      rw [preimage_univ, inter_univ, inter_univ] at hm'
      have heq : {x | 1 < v (x,τ)} = affineSpace y ρ ⁻¹' {x | M < u (x,a+ℓ*τ)} := by
        ext x
        change 1 < M⁻¹*u (affineSpace y ρ x,a+ℓ*τ) ↔ M < u (affineSpace y ρ x,a+ℓ*τ)
        rw [← div_eq_inv_mul, lt_div_iff₀ hM, one_mul]
      rw [heq,hm,hm']
      rw [← mul_left_comm]
      exact mul_lt_mul_of_pos_left hd' (inv_pos.mpr (pow_pos hρ n))
    have hh := hunit A' V v ⟨hvc,hv⟩ (local_l2_path_affine z₀ hρ hM hℓ hL2) hv0 hvroom hd
    intro z hz
    let w : Space n × ℝ := ((affineSpaceHomeomorph y hρ).symm z.1,(z.2-a)/ℓ)
    have hl : (2:ℝ)^(-p.val) < 1/2 := by
      rw [show (1:ℝ)/2 = (2:ℝ)^(-1:ℝ) by norm_num]
      apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      linarith only [p.one_lt]
    have hw : w ∈ Metric.ball (0 : Space n) 2 ×ˢ Icc (1/2:ℝ) 1 := by
      refine ⟨?_,?_⟩
      · rw [← affine_metric_ball_preimage y hρ]
        change affineSpaceHomeomorph y hρ ((affineSpaceHomeomorph y hρ).symm z.1) ∈
          Metric.ball y (ρ*2)
        rw [Homeomorph.apply_symm_apply, mul_comm ρ 2]
        exact hz.1
      · change (z.2-a)/ℓ ∈ Icc (1/2:ℝ) 1
        exact ⟨(le_div_iff₀ hℓ).2 (by
          dsimp [a]
          have h := mul_lt_mul_of_pos_right hl hℓ
          linarith only [h,hz.2.1]),
          (div_le_one hℓ).2 (by dsimp [a]; linarith only [hz.2.2])⟩
    have hew : e w = z := by
      apply Prod.ext
      · exact (affineSpaceHomeomorph y hρ).apply_symm_apply z.1
      · change a+ℓ*((z.2-a)/ℓ) = z.2
        field_simp [hℓ.ne']
        ring
    have h := hh w hw
    change η ≤ M⁻¹*u (e w) at h
    rw [hew, ← div_eq_inv_mul] at h
    exact (le_div_iff₀ hM).1 h
  · refine ⟨1/2,by norm_num,?_⟩
    intro A inst
    exact (hstructure ⟨inst.ν_pos,inst.Λ_pos⟩).elim

end PParabolic.Coefficient.Internal

/-! ### Fixed normalized initial mass

The normalization and restart are used in the proof of the singular lower bound. -/

noncomputable section

open PParabolic Set Filter MeasureTheory
open scoped ENNReal Topology BoundedContinuousFunction
open FunctionSpaces (ValueLp spatialMeasure)
open FunctionSpaces.Evolution

namespace PParabolic.Coefficient.Internal

section Maximum
open _root_.PParabolic.Equation.LocalEnergy.Weak (HasEnergyOn HasCoherentSpatialGradient cylinderMeasure
  testSpatialGradient testTimeDerivative)
open _root_.PParabolic.Equation.Internal.LocalEnergy.Weak
/-- Identify the product and restricted-volume carriers on a cylinder. -/
private theorem cylinder_measure_eq_restrict {n : ℕ} (D : Set (Space n)) (a b : ℝ) :
    cylinderMeasure D a b = volume.restrict (spaceTimeCylinder D a b) := by
  simp only [cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
  rfl

/-- Use the growth bound for the original coefficient flux on a cylinder. -/
private theorem max_memLp_flux {n : ℕ} {p : Exponent} {ν Λ : ℝ}
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} {a b : ℝ} {G : Space n × ℝ → HilbertVec n}
    (hG : MemLp G p.q (cylinderMeasure D a b)) :
    MemLp (fun z => A z (G z)) p.dual.q (cylinderMeasure D a b) :=
  memLp_flux p (ν := ν) (Λ := Λ) A
    (by rw [cylinder_measure_eq_restrict]; exact Measure.restrict_le_self) hG
end Maximum

section OrderedPaste
open _root_.PParabolic.Equation.LocalEnergy.Weak (HasEnergyOn cylinderMeasure
  testSpatialGradient testTimeDerivative)
open _root_.PParabolic.Equation.Internal.LocalEnergy.Weak (HasLocalEnergy
  exists_enclosing_subcylinder continuous_box_max_paste_geometry paste_positive_gap_compact)
/-- A countable compact exhaustion makes the local slice identities simultaneous
before taking an arbitrary spatial test. -/
private theorem full_energy_of_local_and_memLp {n : ℕ} {p : Exponent}
    {E : Set (Space n)} {a b : ℝ} (hE : IsOpen E) (hab : a < b)
    {q : Space n × ℝ → ℝ} {Gq : Space n × ℝ → HilbertVec n}
    (h : Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (spaceTimeCylinder E a b) q Gq)
    (hq : MemLp q p.q (cylinderMeasure E a b)) (hGq : MemLp Gq p.q (cylinderMeasure E a b)) :
    HasEnergyOn p E a b q Gq := by
  let L := spaceTimeCylinder E a b
  let : LocallyCompactSpace L := (hE.prod isOpen_Ioo).locallyCompactSpace
  let K := CompactExhaustion.choice L
  let S (j : ℕ) := (Subtype.val : L → Space n × ℝ) '' K j
  have hc (j : ℕ) : IsCompact (S j) := (K.isCompact j).image continuous_subtype_val
  have hs (j : ℕ) : S j ⊆ L := by
    rintro z ⟨x, _, rfl⟩
    exact x.property
  choose D hD hcD hDE a' b' haa' ha'b' hb'b hSD using
    fun j => exists_enclosing_subcylinder hE hab (hc j) (hs j)
  have he (j : ℕ) : HasEnergyOn p (D j) (a' j) (b' j) q Gq :=
    h.2.2 _ (hD j) (hcD j) _ _ (ha'b' j) fun _ hz =>
      ⟨hDE j hz.1, (haa' j).trans_le hz.2.1, hz.2.2.trans_lt (hb'b j)⟩
  have hae (j : ℕ) : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo (a' j) (b' j) →
      FunctionSpaces.HasWeakGradientOn (D j) (fun x => q (x,t)) (fun x i => Gq (x,t) i) :=
    (ae_restrict_iff' measurableSet_Ioo).mp (he j).weakGradient
  refine ⟨hq, hGq, (ae_restrict_iff' measurableSet_Ioo).mpr ?_⟩
  filter_upwards [ae_all_iff.mpr hae] with t ht htI i φ hφ hcφ hsφ
  by_cases hempty : (tsupport φ).Nonempty
  · have hprod : tsupport φ ×ˢ ({t} : Set ℝ) ⊆ L := by
      intro z hz
      have hzt : z.2 = t := hz.2
      exact ⟨hsφ hz.1, hzt.symm ▸ htI⟩
    have hcomp : IsCompact ((Subtype.val : L → Space n × ℝ) ⁻¹' (tsupport φ ×ˢ {t})) :=
      by
        rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset]
        · exact hcφ.isCompact.prod isCompact_singleton
        · simpa only [Subtype.range_coe] using hprod
    obtain ⟨j, hj⟩ := K.exists_superset_of_isCompact hcomp
    have hinside : tsupport φ ×ˢ ({t} : Set ℝ) ⊆ spaceTimeCylinder (D j) (a' j) (b' j) :=
      fun z hz => hSD j ⟨⟨z, hprod hz⟩, hj hz, rfl⟩
    obtain ⟨x, hx⟩ := hempty
    have hxt : (x,t) ∈ tsupport φ ×ˢ ({t} : Set ℝ) := ⟨hx, mem_singleton t⟩
    have htj : t ∈ Ioo (a' j) (b' j) := (hinside hxt).2
    have hφD : tsupport φ ⊆ D j := by
      intro y hy
      have hyt : (y,t) ∈ tsupport φ ×ˢ ({t} : Set ℝ) := ⟨hy, mem_singleton t⟩
      exact (hinside hyt).1
    have eq1 (U : Set (Space n)) (hsub : tsupport φ ⊆ U) :
        (∫ y in U, q (y,t) * fderiv ℝ φ y (FunctionSpaces.Internal.basisVec i)) =
          ∫ y, q (y,t) * fderiv ℝ φ y (FunctionSpaces.Internal.basisVec i) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      rw [fderiv_of_notMem_tsupport ℝ (fun hy' => hy (hsub hy')), zero_apply, mul_zero]
    have eq2 (U : Set (Space n)) (hsub : tsupport φ ⊆ U) :
        (∫ y in U, Gq (y,t) i * φ y) = ∫ y, Gq (y,t) i * φ y := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      rw [image_eq_zero_of_notMem_tsupport (fun hy' => hy (hsub hy')), mul_zero]
    rw [eq1 _ hsφ, eq2 _ hsφ, ← eq1 _ hφD, ← eq2 _ hφD]
    exact ht j htj i φ hφ hcφ hφD
  · have hzero : φ = 0 := by
      funext y
      exact image_eq_zero_of_notMem_tsupport (fun hy => hempty ⟨y, hy⟩)
    simp [hzero]
end OrderedPaste

section DirichletBinding

open PParabolic.Equation.LocalEnergy.Weak (cylinderMeasure testSpatialGradient testTimeDerivative)
open PParabolic.Equation.Internal.LocalEnergy.Weak.Trace
open PParabolic.FunctionSpaces (DirichletSpace)
open PParabolic.Existence.Internal.Replacement (hasDerivAt_compact_smooth_pairing)

/-- Integration by parts for the scalar pairing of the smooth lift against a fixed pivot test. -/
private theorem lift_pairing_ibp {n : ℕ} {D : Set (Space n)} {a c : ℝ}
    (hDb : Bornology.IsBounded D)
    {F : Space n × ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hcF : HasCompactSupport F)
    (v : ValueLp D) {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ Ioo a c) :
    (∫ t : Time a c, (∫ x, F (x,t.val) * v x ∂spatialMeasure D) * deriv η t.val
      ∂timeMeasure a c) =
      -(∫ t : Time a c, (∫ x, testTimeDerivative F (x,t.val) * v x ∂spatialMeasure D) *
        η t.val ∂timeMeasure a c) := by
  let J (t : ℝ) := ∫ x, F (x,t) * v x ∂spatialMeasure D
  let K (t : ℝ) := ∫ x, testTimeDerivative F (x,t) * v x ∂spatialMeasure D
  obtain ⟨hK, hJK⟩ := hasDerivAt_compact_smooth_pairing hDb F hF hcF v
  change Continuous K at hK
  change ∀ t, HasDerivAt J (K t) t at hJK
  have hJ : Continuous J := continuous_iff_continuousAt.mpr fun t => (hJK t).continuousAt
  have hparts := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := J) (u' := K) (v := η) (v' := deriv η)
    (fun t _ => hJK t) (fun t _ => (hη.differentiable (by norm_num) t).hasDerivAt)
    ((hJ.mul (hη.continuous_deriv (by norm_num))).integrable_of_hasCompactSupport hcη.deriv.mul_left)
    ((hK.mul hη.continuous).integrable_of_hasCompactSupport hcη.mul_left)
    ((hJ.mul hη.continuous).integrable_of_hasCompactSupport hcη.mul_left)
  change (∫ t : Time a c, J t.val * deriv η t.val ∂timeMeasure a c) =
    -(∫ t : Time a c, K t.val * η t.val ∂timeMeasure a c)
  rw [FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (b := a) (T := c)
      (fun t => J t * deriv η t),
    FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (b := a) (T := c)
      (fun t => K t * η t)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo a c)
      (f := fun t => J t * deriv η t)
      (fun t ht => by rw [deriv_of_notMem_tsupport (fun hh => ht (hsη hh)), mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo a c)
      (f := fun t => K t * η t)
      (fun t ht => by rw [image_eq_zero_of_notMem_tsupport (fun hh => ht (hsη hh)), mul_zero])]
  exact hparts

/-- Identify the supplied increment path with the actual coefficient-flux derivative. -/
private theorem dirichlet_increment_derivative {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsEnergyExponent n p) {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a c : ℝ}
    {u F : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hcF : HasCompactSupport F)
    (hG : MemLp G p.q (cylinderMeasure D a c))
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a c) u G)
    (P : HPath D a c)
    (hP : ∀ t : ClosedTime a c, PParabolic.Coefficient.IsIdentifiedSlice (u - F) P t) :
    ∃ d : Time a c → DirichletDual hn p hD hDb, MemLp d p.dual.q (timeMeasure a c) ∧
      FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p hD hDb
        ((isEnergyExponent_iff n p).mp hp) P d ∧
      ∀ᵐ t ∂timeMeasure a c, ∀ v : DirichletSpace hn p hD hDb,
        d t v = (∫ x, -testTimeDerivative F (x,t.val) * v.scalarLp x ∂spatialMeasure D) -
          (∫ x, inner ℝ (A (x,t.val) (G (x,t.val))) (v.gradientLp x) ∂spatialMeasure D) := by
  let : IsFiniteMeasureOnCompacts (cylinderMeasure D a c) :=
    (cylinder_measure_eq_restrict D a c).symm ▸ inferInstanceAs
      (IsFiniteMeasureOnCompacts (volume.restrict (spaceTimeCylinder D a c)))
  have hflux := max_memLp_flux (ν := ν) (Λ := Λ) A hG
  have hFtime := (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative
    hF hcF p.dual.q (cylinderMeasure D a c)).neg
  have hzero : MemLp (0 : Space n × ℝ → ℝ) p.dual.q (cylinderMeasure D a c) := MemLp.zero
  obtain ⟨e, he, heraw⟩ := PParabolic.Coefficient.exists_source_flux_dual
    (hn := hn) (ho := hD) (hb := hDb) hflux hzero
  obtain ⟨d, hd, hdraw⟩ := PParabolic.Coefficient.exists_source_flux_dual
    (hn := hn) (ho := hD) (hb := hDb) hflux hFtime
  refine ⟨d, hd, ?_, hdraw⟩
  let hp' := (isEnergyExponent_iff n p).mp hp
  apply weakIdentity_of_supportedSmooth hp' (P.memLp_interior ∞) hd
  intro ψ hψ hcψ hsψ η hη hcη hsη
  let v := DirichletSpace.ofSupportedSmooth
    (hn := hn) (p := p) (ho := hD) (hb := hDb) ψ hψ hcψ hsψ
  let V := FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp' v
  have hval : (v.scalarLp : Space n → ℝ) =ᵐ[spatialMeasure D] ψ :=
    ofSupportedSmooth_scalar_ae ψ hψ hcψ hsψ
  have hg : (v.gradientLp : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
      FunctionSpaces.smoothSpatialGradient ψ :=
    ofSupportedSmooth_gradient_ae ψ hψ hcψ hsψ
  have hV : (V : Space n → ℝ) =ᵐ[spatialMeasure D] ψ :=
    (DirichletSpace.toValueLp_ae hp' v).trans hval
  have hU :
      (∫ t : Time a c, (∫ x, u (x,t.val) * ψ x ∂spatialMeasure D) * deriv η t.val
        ∂timeMeasure a c) = -(∫ t, e t v * η t.val ∂timeMeasure a c) := by
    rw [hu.integral_tensor_identity (ν := ν) (Λ := Λ) ψ hψ hcψ hsψ η hη hcη hsη]
    congr 1
    apply integral_congr_ae
    filter_upwards [heraw] with t ht
    rw [ht v, integral_congr_ae (hg.mono fun x hx =>
      congrArg (inner ℝ (A (x,t.val) (G (x,t.val)))) hx)]
    simp
  have hL :
      (∫ t : Time a c, inner ℝ (P.interior t) V * deriv η t.val +
        ((∫ x, F (x,t.val) * V x ∂spatialMeasure D) * deriv η t.val)
        ∂timeMeasure a c) =
      ∫ t : Time a c, (∫ x, u (x,t.val) * ψ x ∂spatialMeasure D) * deriv η t.val
        ∂timeMeasure a c := by
    apply integral_congr_ae
    filter_upwards with t
    rw [← add_mul, L2.inner_def, ← integral_add]
    · congr 1
      apply integral_congr_ae
      filter_upwards [hP (Time.toClosed t), hV] with x hx hVx
      change u (x,t.val) - F (x,t.val) = P.interior t x at hx
      simp only [← hx, hVx, Real.inner_apply]
      ring
    · exact L2.integrable_inner _ _
    · let : IsFiniteMeasure (spatialMeasure D) :=
        isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
      obtain ⟨C, hC⟩ := hF.continuous.bounded_above_of_compact_support hcF
      have hFs : MemLp (fun x => F (x,t.val)) 2 (spatialMeasure D) :=
        MemLp.of_bound
          ((hF.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
          C (Eventually.of_forall fun x => hC (x,t.val))
      exact hFs.integrable_mul (Lp.memLp V)
  have hR :
      (∫ t : Time a c, d t v * η t.val ∂timeMeasure a c) =
        ∫ t : Time a c, e t v * η t.val -
          ((∫ x, testTimeDerivative F (x,t.val) * V x ∂spatialMeasure D) * η t.val)
          ∂timeMeasure a c := by
    apply integral_congr_ae
    filter_upwards [hdraw, heraw] with t ht he'
    rw [ht v, he' v]
    simp only [Pi.neg_apply, Pi.zero_apply, zero_mul, integral_zero]
    have hsign : (∫ x, -testTimeDerivative F (x,t.val) * v.scalarLp x ∂spatialMeasure D) =
        -(∫ x, testTimeDerivative F (x,t.val) * V x ∂spatialMeasure D) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [hval.trans hV.symm] with x hx
      rw [hx, neg_mul]
    rw [hsign]
    ring
  change (∫ t : Time a c, inner ℝ (P.interior t) V * deriv η t.val ∂timeMeasure a c) =
    -(∫ t : Time a c, d t v * η t.val ∂timeMeasure a c)
  have hPi : Integrable (fun t : Time a c => inner ℝ (P.interior t) V * deriv η t.val)
      (timeMeasure a c) := by
    have hPi : MemLp (fun t : Time a c => inner ℝ (P.interior t) V) ∞ (timeMeasure a c) := by
      simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using
        (innerSL ℝ V).comp_memLp' (P.memLp_interior ∞)
    exact ((hPi.integrable le_top).mul_of_top_right
      (FunctionSpaces.Internal.Evolution.memLp_time_restriction
        (hη.continuous_deriv (by norm_num)) ∞)).congr
          (Eventually.of_forall fun t => mul_comm (deriv η t.val) (inner ℝ (P.interior t) V))
  have hFi : Integrable (fun t : Time a c =>
      (∫ x, F (x,t.val) * V x ∂spatialMeasure D) * deriv η t.val) (timeMeasure a c) := by
    obtain ⟨_, hder⟩ := hasDerivAt_compact_smooth_pairing hDb F hF hcF V
    have hcont : Continuous (fun t : ℝ => ∫ x, F (x,t) * V x ∂spatialMeasure D) :=
      continuous_iff_continuousAt.mpr fun x => (hder x).continuousAt
    exact (FunctionSpaces.Internal.Evolution.memLp_time_restriction
      (hcont.mul (hη.continuous_deriv (by norm_num))) ∞).integrable le_top
  have hei : Integrable (fun t : Time a c => e t v * η t.val) (timeMeasure a c) := by
    have hev : Integrable (fun t => e t v) (timeMeasure a c) :=
      ((ContinuousLinearMap.apply ℝ ℝ v).comp_memLp' he).integrable p.dual.q_one_lt.le
    exact (hev.mul_of_top_right
      (FunctionSpaces.Internal.Evolution.memLp_time_restriction hη.continuous ∞)).congr
        (Eventually.of_forall fun t => mul_comm (η t.val) (e t v))
  have hKi : Integrable (fun t : Time a c =>
      (∫ x, testTimeDerivative F (x,t.val) * V x ∂spatialMeasure D) * η t.val) (timeMeasure a c) := by
    have hcont : Continuous (fun t : ℝ =>
        ∫ x, testTimeDerivative F (x,t) * V x ∂spatialMeasure D) :=
      (hasDerivAt_compact_smooth_pairing hDb F hF hcF V).1
    exact (FunctionSpaces.Internal.Evolution.memLp_time_restriction
      (hcont.mul hη.continuous) ∞).integrable le_top
  rw [integral_add hPi hFi, hU] at hL
  rw [hR, integral_sub hei hKi]
  linarith only [hL, lift_pairing_ibp hDb hF hcF V hη hcη hsη]


/-- The actual smooth lift and zero-lateral profile give full-cylinder value and gradient energy. -/
private theorem dirichlet_full_energy {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a c : ℝ} (hac : a < c)
    {u F : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hcF : HasCompactSupport F)
    (hu : Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      (spaceTimeCylinder D a c) u G)
    (hzero : HasZeroLateralProfileOn p hD (Ioo a c) (u - F) (G - testSpatialGradient F)) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c u G := by
  obtain ⟨z, hz, hzrep⟩ := hzero
  let Lv : SobolevZero p hD →L[ℝ] Lp ℝ p.q (spatialMeasure D) :=
    (WithLp.fstL p.q ℝ _ _).comp (FunctionSpaces.zeroTraceGraph p hD).subtypeL
  let Lg : SobolevZero p hD →L[ℝ] Lp (HilbertVec n) p.q (spatialMeasure D) :=
    (WithLp.sndL p.q ℝ _ _).comp (FunctionSpaces.zeroTraceGraph p hD).subtypeL
  let : IsFiniteMeasure (spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasureOnCompacts (cylinderMeasure D a c) :=
    (cylinder_measure_eq_restrict D a c).symm ▸ inferInstanceAs
      (IsFiniteMeasureOnCompacts (volume.restrict (spaceTimeCylinder D a c)))
  have hFmem : MemLp F p.q (cylinderMeasure D a c) :=
    hF.continuous.memLp_of_hasCompactSupport hcF
  have hFG : MemLp (testSpatialGradient F) p.q (cylinderMeasure D a c) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient hF hcF _
      (cylinderMeasure D a c)
  have hu₀ : AEStronglyMeasurable u (cylinderMeasure D a c) :=
    (cylinder_measure_eq_restrict D a c).symm ▸ hu.1
  have hG₀ : AEStronglyMeasurable G (cylinderMeasure D a c) :=
    (cylinder_measure_eq_restrict D a c).symm ▸ hu.2.1
  have hvLp : MemLp (u - F) p.q (cylinderMeasure D a c) := by
    have hm := hu₀.sub hFmem.aestronglyMeasurable
    have heq := PParabolic.Analysis.Internal.eLpNorm_prod_eq_of_Lp_sections
      p.q_lt_top.ne hm (fun t => Lv (z t)) (hzrep.mono fun _ ht => ht.1)
    exact (memLp_iff_eLpNorm_of_ne_zero p.q_ne_zero).2
      (heq ▸ (Lv.comp_memLp' hz).eLpNorm_lt_top)
  have hgvLp : MemLp (G - testSpatialGradient F) p.q (cylinderMeasure D a c) := by
    have hm := hG₀.sub hFG.aestronglyMeasurable
    have heq := PParabolic.Analysis.Internal.eLpNorm_prod_eq_of_Lp_sections
      p.q_lt_top.ne hm (fun t => Lg (z t)) (hzrep.mono fun _ ht => ht.2)
    exact (memLp_iff_eLpNorm_of_ne_zero p.q_ne_zero).2
      (heq ▸ (Lg.comp_memLp' hz).eLpNorm_lt_top)
  exact full_energy_of_local_and_memLp hD hac hu
    (by simpa only [sub_add_cancel] using hvLp.add hFmem)
    (by simpa only [sub_add_cancel] using hgvLp.add hFG)

/-- Use the lift's open-neighborhood smoothness to bind the original path and flux globally. -/
private theorem stopped_dirichlet_path_binding {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a c : ℝ} (hac : a < c)
    {u F : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hF : ∃ U : Set (Space n × ℝ), IsOpen U ∧ (closure D ×ˢ Icc a c) ⊆ U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a c) u G)
    (hzero : HasZeroLateralProfileOn p hD (Ioo a c) (u - F) (G - testSpatialGradient F))
    (P : HPath D a c)
    (hP : ∀ t : ClosedTime a c, PParabolic.Coefficient.IsIdentifiedSlice (u - F) P t) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c u G ∧
    ∃ d : Time a c → DirichletDual hn p hD hDb, MemLp d p.dual.q (timeMeasure a c) ∧
      FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p hD hDb
        ((isEnergyExponent_iff n p).mp (hp.isEnergyExponent hn p)) P d ∧
      ∀ᵐ t ∂timeMeasure a c, ∀ v : DirichletSpace hn p hD hDb,
        d t v = (∫ x, -testTimeDerivative F (x,t.val) * v.scalarLp x ∂spatialMeasure D) -
          (∫ x, inner ℝ (A (x,t.val) (G (x,t.val))) (v.gradientLp x) ∂spatialMeasure D) := by
  obtain ⟨U, hU, hfit, hFs⟩ := hF
  let L : PParabolic.Existence.Replacement.SmoothLifting D a c := ⟨F, U, hU, hfit, hFs⟩
  obtain ⟨F₀, hF₀, hcF₀, hloc⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_compact_smooth_lifting_extension hDb L
  have hs (t : ℝ) (ht : t ∈ Icc a c) :
      ∀ᵐ x ∂spatialMeasure D, F₀ (x,t) = F (x,t) ∧
        testSpatialGradient F₀ (x,t) = testSpatialGradient F (x,t) ∧
        testTimeDerivative F₀ (x,t) = testTimeDerivative F (x,t) := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    have hl : F₀ =ᶠ[𝓝 (x,t)] F := hloc (x,t) ⟨subset_closure hx, ht⟩
    exact ⟨hl.eq_of_nhds, by
      unfold testSpatialGradient testTimeDerivative
      rw [hl.fderiv_eq]; exact ⟨rfl, rfl⟩⟩
  have hzero₀ : HasZeroLateralProfileOn p hD (Ioo a c) (u - F₀) (G - testSpatialGradient F₀) := by
    obtain ⟨z, hz, hrep⟩ := hzero
    refine ⟨z, hz, ?_⟩
    filter_upwards [hrep, ae_restrict_mem (measurableSet_Ioo (a := a) (b := c))] with t ht htI
    refine ⟨ht.1.trans ?_, ht.2.trans ?_⟩
    · exact (hs t (Ioo_subset_Icc_self htI)).mono fun x hx => by
        simp only [Pi.sub_apply, hx.1]
    · exact (hs t (Ioo_subset_Icc_self htI)).mono fun x hx => by
        simp only [Pi.sub_apply, hx.2.1]
  have hP₀ (t : ClosedTime a c) :
      PParabolic.Coefficient.IsIdentifiedSlice (u - F₀) P t := by
    filter_upwards [hP t, hs t.val t.property] with x hx hl
    simpa only [Pi.sub_apply, hl.1] using hx
  have hE := dirichlet_full_energy p hD hDb hac hF₀ hcF₀ hu.1.rawEnergy hzero₀
  obtain ⟨d, hd, hder, hdraw⟩ :=
    dirichlet_increment_derivative hn p (hp.isEnergyExponent hn p) (ν := ν) (Λ := Λ)
      A hD hDb hF₀ hcF₀ hE.gradient_memLp hu P hP₀
  refine ⟨hE, d, hd, hder, ?_⟩
  filter_upwards [hdraw] with t ht
  intro v
  rw [ht, integral_congr_ae ((hs t.val (Ioo_subset_Icc_self t.property)).mono fun x hx => by
    rw [hx.2.2])]

/-- The nonpositive smooth data order the literal solution by zero on the full slab. -/
private theorem dirichlet_nonpos_of_ordered_balance {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) 
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a c : ℝ} (hac : a < c)
    {u : Space n × ℝ → ℝ} {G B : Space n × ℝ → HilbertVec n}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a c)
    (hF : ∀ z ∈ closure D ×ˢ Icc a c, F.toFun z ≤ 0)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c u G)
    (hBG : ∀ᵐ z ∂cylinderMeasure D a c, 0 ≤ inner ℝ (B z) (G z))
    (hzero : HasZeroLateralProfileOn p hD (Ioo a c)
      (u - F.toFun) (G - testSpatialGradient F.toFun))
    (P : HPath D a c)
    (hP : ∀ t : ClosedTime a c, PParabolic.Coefficient.IsIdentifiedSlice (u - F.toFun) P t)
    (hPa : ∀ᵐ x ∂spatialMeasure D, P (initialTime hac) x + F.toFun (x, a) ≤ 0)
    (L : HPath D a c)
    (hL : ∀ t : ClosedTime a c, (fun x => F.toFun (x,t.val)) =ᵐ[spatialMeasure D] L t)
    (d : Time a c → DirichletDual hn p hD hDb)
    (hd : MemLp d p.dual.q (timeMeasure a c))
    (hder : FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p hD hDb
      ((isEnergyExponent_iff n p).mp (hp.isEnergyExponent hn p)) (P + L) d)
    (hdraw : ∀ᵐ t ∂timeMeasure a c, ∀ v : DirichletSpace hn p hD hDb,
      d t v = -(∫ x, inner ℝ (B (x,t.val)) (v.gradientLp x) ∂spatialMeasure D)) :
    ∀ t : ClosedTime a c, ∀ᵐ x ∂spatialMeasure D, u (x,t.val) ≤ 0 := by
  classical
  let hp' := (isEnergyExponent_iff n p).mp (hp.isEnergyExponent hn p)
  let W : HPath D a c := P + L
  have hW (t : ClosedTime a c) : PParabolic.Coefficient.IsIdentifiedSlice u W t := by
    filter_upwards [hP t, hL t, Lp.coeFn_add (P t) (L t)] with x hx hLx hW
    change u (x,t.val) = (P t + L t : ValueLp D) x
    change u (x,t.val) - F.toFun (x,t.val) = P t x at hx
    rw [hW, Pi.add_apply, ← hx, hLx, sub_add_cancel]
  obtain ⟨F₀, hF₀, hcF₀, hloc⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_compact_smooth_lifting_extension hDb F
  obtain ⟨l, hl, hlv, _⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_continuous_sobolev_profile_of_compact_smooth
      p hD hDb F₀ hF₀ hcF₀
  obtain ⟨z, hz, hzrep⟩ := hzero
  let z₀ (t : Time a c) := FunctionSpaces.ZeroTraceClass.toSobolev p hD (z t.val)
  let r (t : Time a c) := - l t.val
  have hz₀ : MemLp z₀ p.q (timeMeasure a c) :=
    (FunctionSpaces.ZeroTraceClass.toSobolev p hD).toContinuousLinearMap.comp_memLp'
      (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr hz)
  have hr : MemLp r p.q (timeMeasure a c) :=
    FunctionSpaces.Internal.Evolution.memLp_time_restriction hl.neg p.q
  have hzz : ∀ᵐ t ∂timeMeasure a c, z₀ t ∈ FunctionSpaces.Internal.zeroTraceSubspace p hD :=
    Eventually.of_forall fun t => (z t.val).property
  have hlF (t : Time a c) : ((l t.val).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D]
      fun x => F.toFun (x,t.val) := by
    filter_upwards [hlv t.val, ae_restrict_mem hD.measurableSet] with x hx hDx
    exact hx.trans (hloc (x,t.val) ⟨subset_closure hDx, Ioo_subset_Icc_self t.property⟩).eq_of_nhds
  have hrF (t : Time a c) : ((r t).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D]
      fun x => -F.toFun (x,t.val) := by
    change (-(l t.val).val.fst : Lp ℝ p.q (spatialMeasure D)) =ᵐ[spatialMeasure D] _
    exact (Lp.coeFn_neg (l t.val).val.fst).trans ((hlF t).mono fun _ ht => congrArg Neg.neg ht)
  have hrn : ∀ᵐ t ∂timeMeasure a c, ∀ᵐ x ∂spatialMeasure D, 0 ≤ (r t).val.fst x := by
    filter_upwards with t
    filter_upwards [hrF t, ae_restrict_mem hD.measurableSet] with x hx hDx
    exact hx.symm ▸ neg_nonneg.mpr (hF (x,t.val) ⟨subset_closure hDx, Ioo_subset_Icc_self t.property⟩)
  obtain ⟨w, hw, hwrep⟩ := exists_dirichlet_positivePart_profile_of_nonneg (hb := hDb) hn p z₀ r hz₀ hr hzz hrn
  have hzs := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hzrep
  have hwv : ∀ᵐ t ∂timeMeasure a c, (w t).scalarLp =ᵐ[spatialMeasure D]
      fun x => max (u (x,t.val)) 0 := by
    filter_upwards [hwrep, hzs] with t ht hz'
    filter_upwards [ht, hz'.1, hrF t] with x hx hzv hrx
    change (z₀ t).val.fst x = (u - F.toFun) (x,t.val) at hzv
    rw [hx, hzv, hrx]
    simp only [Pi.sub_apply, sub_neg_eq_add, sub_add_cancel]
  have hshared : ∀ᵐ t ∂timeMeasure a c,
      FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp' (w t) =
        Lp.posPart (W.interior t - 0) := by
    filter_upwards [hwv] with t ht
    rw [sub_zero]
    apply Lp.ext
    filter_upwards [DirichletSpace.toValueLp_ae hp' (w t), ht, Lp.coeFn_posPart (W.interior t),
      hW (Time.toClosed t)] with x hx hval hpos hW'
    change u (x,t.val) = W.interior t x at hW'
    rw [hx, hval, hpos, hW']
  obtain ⟨g, _, hgrep⟩ := PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile
    hD hDb hE
  have hg := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hgrep
  have hco := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr
    (FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hBG)
  have hdle : ∀ᵐ t ∂timeMeasure a c, d t (w t) ≤ 0 := by
    filter_upwards [hdraw, hwv, hg, hco] with t hdt hwt hgt hct
    have hgEq : DirichletSpace.toSobolevContinuousLinearMap (w t) =
        FunctionSpaces.Internal.Replacement.Order.positivePartClass (g t.val) := by
      apply Sobolev.value_injective p hD
      change (w t).scalarLp = (FunctionSpaces.Internal.Replacement.Order.positivePartClass (g t.val)).val.fst
      apply Lp.ext
      filter_upwards [hwt, hgt.1,
        FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae (g t.val)]
        with x hwx hgx hpx
      rw [hwx, hpx, hgx]
    have hwg := FunctionSpaces.Internal.Replacement.Order.positivePartClass_gradient_ae (g t.val)
    rw [← hgEq, DirichletSpace.toSobolevContinuousLinearMap_snd] at hwg
    rw [hdt]
    rw [neg_nonpos]
    apply integral_nonneg_of_ae
    filter_upwards [hwg, hgt.1, hgt.2, hct] with x hx hgx hgx' hcx
    rw [hx]
    simp only [FunctionSpaces.SobolevTruncation.levelGradient, indicator_apply, mem_ofPred_eq, hgx, hgx']
    split_ifs
    · exact hcx
    · simp only [Pi.zero_apply, inner_zero_right, le_refl]
  obtain ⟨_, hchain⟩ := FunctionSpaces.Internal.Evolution.positivePartEnergy_time_identity
    hp' hac W 0 hd hw hder hshared
  have hWa : PParabolic.Analysis.Internal.Analysis.positivePartEnergy (W (initialTime hac)) 0 = 0 := by
    apply (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mpr
    change ∀ᵐ x ∂spatialMeasure D, (P (initialTime hac) + L (initialTime hac) : ValueLp D) x ≤ _
    filter_upwards [hPa, hL (initialTime hac), Lp.coeFn_add (P (initialTime hac)) (L (initialTime hac)),
      Lp.coeFn_zero (E := ℝ) (p := 2) (μ := spatialMeasure D)] with x hx hLx hadd hzero'
    rw [hadd, hzero', Pi.add_apply, ← hLx]
    exact hx
  have hWle (t : ClosedTime a c) : ∀ᵐ x ∂spatialMeasure D, u (x,t.val) ≤ 0 := by
    have hinc := hchain (initialTime hac) t t.property.1
    rw [hWa, sub_zero] at hinc
    have ht : PParabolic.Analysis.Internal.Analysis.positivePartEnergy (W t) 0 = 0 :=
      le_antisymm (hinc.trans_le (integral_nonpos_of_ae (ae_mono Measure.restrict_le_self hdle)))
        (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_nonneg _ _)
    filter_upwards [(PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mp ht,
      hW t, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := spatialMeasure D)] with x hx hu' hzero'
    rwa [← hu', hzero'] at hx
  exact hWle

/-- The order on the smooth data passes to the two actual homogeneous paths. -/
private theorem stopped_dirichlet_order {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a c : ℝ} (hac : a < c)
    {u v : Space n × ℝ → ℝ} {Gu Gv : Space n × ℝ → HilbertVec n}
    (F H : PParabolic.Existence.Replacement.SmoothLifting D a c)
    (hFH : ∀ z ∈ closure D ×ˢ Icc a c, F.toFun z ≤ H.toFun z)
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a c) u Gu)
    (hv : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a c) v Gv)
    (hu₀ : HasZeroLateralProfileOn p hD (Ioo a c)
      (u - F.toFun) (Gu - testSpatialGradient F.toFun))
    (hv₀ : HasZeroLateralProfileOn p hD (Ioo a c)
      (v - H.toFun) (Gv - testSpatialGradient H.toFun))
    (Pu Pv : HPath D a c)
    (hPu : ∀ t : ClosedTime a c, PParabolic.Coefficient.IsIdentifiedSlice (u - F.toFun) Pu t)
    (hPv : ∀ t : ClosedTime a c, PParabolic.Coefficient.IsIdentifiedSlice (v - H.toFun) Pv t)
    (hinit : ∀ᵐ x ∂spatialMeasure D,
      Pu (initialTime hac) x + F.toFun (x, a) ≤ Pv (initialTime hac) x + H.toFun (x, a)) :
    ∀ t : ClosedTime a c, ∀ᵐ x ∂spatialMeasure D, u (x,t.val) ≤ v (x,t.val) := by
  let hp' := (isEnergyExponent_iff n p).mp (hp.isEnergyExponent hn p)
  let J : PParabolic.Existence.Replacement.SmoothLifting D a c :=
    ⟨F.toFun - H.toFun, F.neighborhood ∩ H.neighborhood, F.isOpen.inter H.isOpen,
      fun z hz => ⟨F.contains hz, H.contains hz⟩,
      (F.smooth.mono inter_subset_left).sub (H.smooth.mono inter_subset_right)⟩
  have hJ : ∀ z ∈ closure D ×ˢ Icc a c, J.toFun z ≤ 0 :=
    fun z hz => sub_nonpos.mpr (hFH z hz)
  have hJG (z : Space n × ℝ) (hz : z ∈ closure D ×ˢ Icc a c) :
      testSpatialGradient J.toFun z =
        testSpatialGradient F.toFun z - testSpatialGradient H.toFun z := by
    have hFz := F.smooth.contDiffAt (F.isOpen.mem_nhds (F.contains hz))
    have hHz := H.smooth.contDiffAt (H.isOpen.mem_nhds (H.contains hz))
    change testSpatialGradient (F.toFun - H.toFun) z = _
    apply PiLp.ext
    intro i
    unfold testSpatialGradient
    rw [fderiv_sub (hFz.differentiableAt (by simp)) (hHz.differentiableAt (by simp))]
    rfl
  have hzero : HasZeroLateralProfileOn p hD (Ioo a c)
      (u - v - J.toFun) (Gu - Gv - testSpatialGradient J.toFun) := by
    obtain ⟨zu, hzu, hzUr⟩ := hu₀
    obtain ⟨zv, hzv, hzVr⟩ := hv₀
    refine ⟨zu - zv, hzu.sub hzv, ?_⟩
    filter_upwards [hzUr, hzVr, ae_restrict_mem (measurableSet_Ioo (a := a) (b := c))]
      with t hut hvt ht
    constructor
    · change ((zu t).val.fst - (zv t).val.fst : Lp ℝ p.q (spatialMeasure D)) =ᵐ[spatialMeasure D] _
      filter_upwards [Lp.coeFn_sub (zu t).val.fst (zv t).val.fst, hut.1, hvt.1] with x hx hux hvx
      rw [hx, Pi.sub_apply, hux, hvx]
      change (u (x,t) - F.toFun (x,t)) - (v (x,t) - H.toFun (x,t)) =
        (u (x,t) - v (x,t)) - (F.toFun (x,t) - H.toFun (x,t))
      ring
    · change ((zu t).val.snd - (zv t).val.snd : Lp (HilbertVec n) p.q (spatialMeasure D)) =ᵐ[spatialMeasure D] _
      filter_upwards [Lp.coeFn_sub (zu t).val.snd (zv t).val.snd, hut.2, hvt.2,
        ae_restrict_mem hD.measurableSet] with x hx hux hvx hDx
      rw [hx, Pi.sub_apply, hux, hvx]
      simp only [Pi.sub_apply, hJG (x,t) ⟨subset_closure hDx, Ioo_subset_Icc_self ht⟩]
      abel
  obtain ⟨Eu, _⟩ := stopped_dirichlet_path_binding hn p hp (ν := ν) (Λ := Λ) A hD hDb hac
    ⟨F.neighborhood, F.isOpen, F.contains, F.smooth⟩ hu hu₀ Pu hPu
  obtain ⟨Ev, _⟩ := stopped_dirichlet_path_binding hn p hp (ν := ν) (Λ := Λ) A hD hDb hac
    ⟨H.neighborhood, H.isOpen, H.contains, H.smooth⟩ hv hv₀ Pv hPv
  obtain ⟨Lu, hLu⟩ := PParabolic.Existence.Internal.Replacement.exists_lifting_HPath hD hDb F
  obtain ⟨Lv, hLv⟩ := PParabolic.Existence.Internal.Replacement.exists_lifting_HPath hD hDb H
  have hsU (t : ClosedTime a c) :
      PParabolic.Coefficient.IsIdentifiedSlice (u - 0) (Pu + Lu) t := by
    filter_upwards [hPu t, hLu t, Lp.coeFn_add (Pu t) (Lu t)] with x hx hLx hW
    change (u (x,t.val) - 0) = (Pu t + Lu t : ValueLp D) x
    rw [sub_zero]
    change u (x,t.val) - F.toFun (x,t.val) = Pu t x at hx
    rw [hW, Pi.add_apply, ← hx, hLx, sub_add_cancel]
  have hsV (t : ClosedTime a c) :
      PParabolic.Coefficient.IsIdentifiedSlice (v - 0) (Pv + Lv) t := by
    filter_upwards [hPv t, hLv t, Lp.coeFn_add (Pv t) (Lv t)] with x hx hLx hW
    change (v (x,t.val) - 0) = (Pv t + Lv t : ValueLp D) x
    rw [sub_zero]
    change v (x,t.val) - H.toFun (x,t.val) = Pv t x at hx
    rw [hW, Pi.add_apply, ← hx, hLx, sub_add_cancel]
  obtain ⟨du, hdu, hderU, hdrU⟩ :=
    dirichlet_increment_derivative hn p (hp.isEnergyExponent hn p) (ν := ν) (Λ := Λ) A hD hDb
      (F := 0) contDiff_const HasCompactSupport.zero Eu.gradient_memLp hu (Pu + Lu) hsU
  obtain ⟨dv, hdv, hderV, hdrV⟩ :=
    dirichlet_increment_derivative hn p (hp.isEnergyExponent hn p) (ν := ν) (Λ := Λ) A hD hDb
      (F := 0) contDiff_const HasCompactSupport.zero Ev.gradient_memLp hv (Pv + Lv) hsV
  let d := fun t => du t - dv t
  have hd : MemLp d p.dual.q (timeMeasure a c) := hdu.sub hdv
  have hder : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p hD hDb
      hp' ((Pu - Pv) + (Lu - Lv)) d := by
    rw [show (Pu - Pv) + (Lu - Lv) = (Pu + Lu) - (Pv + Lv) by abel]
    exact hderU.sub hp' hderV hdu hdv
  have hP (t : ClosedTime a c) :
      PParabolic.Coefficient.IsIdentifiedSlice (u - v - J.toFun) (Pu - Pv) t := by
    filter_upwards [hPu t, hPv t, Lp.coeFn_sub (Pu t) (Pv t)] with x hux hvx hx
    change (u (x,t.val) - v (x,t.val)) - (F.toFun (x,t.val) - H.toFun (x,t.val)) =
      (Pu t - Pv t : ValueLp D) x
    change u (x,t.val) - F.toFun (x,t.val) = Pu t x at hux
    change v (x,t.val) - H.toFun (x,t.val) = Pv t x at hvx
    rw [hx, Pi.sub_apply, ← hux, ← hvx]
    ring
  have hL (t : ClosedTime a c) :
      (fun x => J.toFun (x,t.val)) =ᵐ[spatialMeasure D] (Lu - Lv) t := by
    filter_upwards [hLu t, hLv t, Lp.coeFn_sub (Lu t) (Lv t)] with x hux hvx hx
    change F.toFun (x,t.val) - H.toFun (x,t.val) = (Lu t - Lv t : ValueLp D) x
    rw [hx, Pi.sub_apply, hux, hvx]
  let B (z : Space n × ℝ) := A z (Gu z) - A z (Gv z)
  have hBG : ∀ᵐ z ∂cylinderMeasure D a c, 0 ≤ inner ℝ (B z) ((Gu - Gv) z) := by
    rw [cylinder_measure_eq_restrict]
    filter_upwards [ae_mono Measure.restrict_le_self
      (IsPStructure.strictMono (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))] with z hz
    by_cases h : Gu z = Gv z
    · simp [B, Pi.sub_apply, h]
    · exact (hz _ _ h).le
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a c)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hfluxU := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr
    (PParabolic.Analysis.Internal.ae_memLp_sections p.dual
      (max_memLp_flux (ν := ν) (Λ := Λ) A Eu.gradient_memLp))
  have hfluxV := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr
    (PParabolic.Analysis.Internal.ae_memLp_sections p.dual
      (max_memLp_flux (ν := ν) (Λ := Λ) A Ev.gradient_memLp))
  have hdraw : ∀ᵐ t ∂timeMeasure a c, ∀ w : DirichletSpace hn p hD hDb,
      d t w = -(∫ x, inner ℝ (B (x,t.val)) (w.gradientLp x) ∂spatialMeasure D) := by
    filter_upwards [hdrU, hdrV, hfluxU, hfluxV] with t heu hev hfu hfv
    intro w
    have htimezero : testTimeDerivative (0 : Space n × ℝ → ℝ) = 0 := by
      ext z
      simp [testTimeDerivative]
    have hiu := PParabolic.Analysis.Internal.integrable_dual_inner p hfu (Lp.memLp w.gradientLp)
    have hiv := PParabolic.Analysis.Internal.integrable_dual_inner p hfv (Lp.memLp w.gradientLp)
    change du t w - dv t w = _
    rw [heu w, hev w, htimezero]
    simp only [Pi.zero_apply, neg_zero, zero_mul, integral_zero, zero_sub, B, inner_sub_left]
    rw [integral_sub hiu hiv]
    ring
  have hE := PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.sub_value_gradient hD hDb Eu Ev
  have hPa : ∀ᵐ x ∂spatialMeasure D, (Pu - Pv) (initialTime hac) x + J.toFun (x, a) ≤ 0 := by
    filter_upwards [hinit, Lp.coeFn_sub (Pu (initialTime hac)) (Pv (initialTime hac))] with x hx hsub
    change (Pu (initialTime hac) - Pv (initialTime hac) : ValueLp D) x +
      (F.toFun (x,a) - H.toFun (x,a)) ≤ 0
    rw [hsub, Pi.sub_apply]
    linarith
  have horder := dirichlet_nonpos_of_ordered_balance hn p hp hD hDb hac J hJ hE hBG
    hzero (Pu - Pv) hP hPa (Lu - Lv) hL d hd hder hdraw
  exact fun t => (horder t).mono fun x hx => sub_nonpos.mp hx

end DirichletBinding

section FixedMassAssembly

open PParabolic.Equation.LocalEnergy.Weak (cylinderMeasure testSpatialGradient testTimeDerivative)
open PParabolic.FunctionSpaces (DirichletSpace)

/-- A constant lifting on the closed slab. -/
private def constLift {n : ℕ} (D : Set (Space n)) (a c k : ℝ) :
    PParabolic.Existence.Replacement.SmoothLifting D a c :=
  ⟨fun _ => k, univ, isOpen_univ, subset_univ _, contDiffOn_const⟩

private theorem test_spatial_gradient_const {n : ℕ} (k : ℝ) :
    testSpatialGradient (fun _ : Space n × ℝ => k) = 0 := by
  funext z
  apply PiLp.ext
  intro i
  simp [testSpatialGradient, HilbertVec.ofVec]

private theorem const_weak_solution {n : ℕ} {p : Exponent} {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A] {D : Set (Space n)} (hD : IsOpen D) (a c k : ℝ) :
    PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a c) (fun _ => k) 0 := by
  have hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      (spaceTimeCylinder D a c) 0 0 := by
    refine ⟨aestronglyMeasurable_const, aestronglyMeasurable_const, ?_⟩
    intro E _ _ s t _ _
    exact ⟨MemLp.zero, MemLp.zero, Eventually.of_forall fun _ =>
      Equation.Internal.LocalEnergy.Weak.weakGradient_const E 0⟩
  have hsol : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a c) 0 0 := by
    refine ⟨WeakData.of_rawEnergy (ν := ν) (Λ := Λ) (hD.prod isOpen_Ioo) hraw MemLp.zero, ?_⟩
    intro φ
    have hflux : weakIntegrand A 0 0 φ =ᵐ[volume.restrict (spaceTimeCylinder D a c)] 0 := by
      filter_upwards [ae_mono Measure.restrict_le_self (ae_flux_zero p (ν := ν) (Λ := Λ) A)]
        with z hz
      simp [weakIntegrand, hz]
    rw [integral_congr_ae hflux]
    simp
  simpa using hsol.add_const k

private theorem const_zero_profile {n : ℕ} (p : Exponent) {D : Set (Space n)} (hD : IsOpen D)
    (a c k : ℝ) :
    HasZeroLateralProfileOn p hD (Ioo a c)
      ((fun _ => k) - (constLift D a c k).toFun) (0 - testSpatialGradient (constLift D a c k).toFun) := by
  have hg : testSpatialGradient (constLift D a c k).toFun = 0 := test_spatial_gradient_const k
  rw [show ((fun _ => k) - (constLift D a c k).toFun : Space n × ℝ → ℝ) = 0 from sub_self _, hg, sub_zero]
  refine ⟨0, MemLp.zero, Eventually.of_forall fun t => ?_⟩
  exact ⟨Lp.coeFn_zero ℝ p.q (spatialMeasure D), Lp.coeFn_zero (HilbertVec n) p.q (spatialMeasure D)⟩

private theorem const_slice {n : ℕ} {D : Set (Space n)} (a c k : ℝ) (t : ClosedTime a c) :
    PParabolic.Coefficient.IsIdentifiedSlice ((fun _ => k) - (constLift D a c k).toFun)
      (0 : HPath D a c) t := by
  rw [show ((fun _ => k) - (constLift D a c k).toFun : Space n × ℝ → ℝ) = 0 from sub_self _]
  exact (Lp.coeFn_zero ℝ 2 (spatialMeasure D)).symm

private theorem zero_lift_sub {n : ℕ} (D : Set (Space n)) (a c : ℝ) (u : Space n × ℝ → ℝ) :
    u - (constLift D a c 0).toFun = u := by
  funext z
  simp [constLift]

private theorem zero_lift_grad {n : ℕ} (D : Set (Space n)) (a c : ℝ) (G : Space n × ℝ → HilbertVec n) :
    G - testSpatialGradient (constLift D a c 0).toFun = G := by
  rw [show testSpatialGradient (constLift D a c 0).toFun = 0 from test_spatial_gradient_const 0,
    sub_zero]

private theorem zero_lateral_order {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a c : ℝ} (hac : a < c)
    {u v : Space n × ℝ → ℝ} {Gu Gv : Space n × ℝ → HilbertVec n}
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a c) u Gu)
    (hv : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a c) v Gv)
    (hu₀ : HasZeroLateralProfileOn p hD (Ioo a c) u Gu)
    (hv₀ : HasZeroLateralProfileOn p hD (Ioo a c) v Gv)
    (Pu Pv : HPath D a c)
    (hPu : ∀ t : ClosedTime a c, PParabolic.Coefficient.IsIdentifiedSlice u Pu t)
    (hPv : ∀ t : ClosedTime a c, PParabolic.Coefficient.IsIdentifiedSlice v Pv t)
    (hinit : ∀ᵐ x ∂spatialMeasure D, Pu (initialTime hac) x ≤ Pv (initialTime hac) x) :
    ∀ t : ClosedTime a c, ∀ᵐ x ∂spatialMeasure D, u (x,t.val) ≤ v (x,t.val) := by
  refine stopped_dirichlet_order hn p hp (ν := ν) (Λ := Λ) A hD hDb hac (constLift D a c 0)
    (constLift D a c 0) (fun _ _ => le_rfl) hu hv ?_ ?_ Pu Pv ?_ ?_ ?_
  · rw [zero_lift_sub, zero_lift_grad]; exact hu₀
  · rw [zero_lift_sub, zero_lift_grad]; exact hv₀
  · intro t; rw [zero_lift_sub]; exact hPu t
  · intro t; rw [zero_lift_sub]; exact hPv t
  · filter_upwards [hinit] with x hx
    change Pu (initialTime hac) x + 0 ≤ Pv (initialTime hac) x + 0
    linarith

private theorem zero_lateral_le_const {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a c : ℝ} (hac : a < c)
    {u : Space n × ℝ → ℝ} {Gu : Space n × ℝ → HilbertVec n}
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a c) u Gu)
    (hu₀ : HasZeroLateralProfileOn p hD (Ioo a c) u Gu)
    (Pu : HPath D a c)
    (hPu : ∀ t : ClosedTime a c, PParabolic.Coefficient.IsIdentifiedSlice u Pu t)
    (k : ℝ) (hk : 0 ≤ k)
    (hinit : ∀ᵐ x ∂spatialMeasure D, Pu (initialTime hac) x ≤ k) :
    ∀ t : ClosedTime a c, ∀ᵐ x ∂spatialMeasure D, u (x,t.val) ≤ k := by
  refine stopped_dirichlet_order hn p hp (ν := ν) (Λ := Λ) A hD hDb hac (constLift D a c 0)
    (constLift D a c k) (fun _ _ => hk) hu (const_weak_solution (ν := ν) (Λ := Λ) A hD a c k) ?_
    (const_zero_profile p hD a c k) Pu 0 ?_ (const_slice a c k) ?_
  · rw [zero_lift_sub, zero_lift_grad]; exact hu₀
  · intro t; rw [zero_lift_sub]; exact hPu t
  · filter_upwards [hinit, Lp.coeFn_zero ℝ 2 (spatialMeasure D)] with x hx hz
    change Pu (initialTime hac) x + 0 ≤ ((0 : HPath D a c) (initialTime hac) : ValueLp D) x + k
    have h0 : ((0 : HPath D a c) (initialTime hac) : ValueLp D) = 0 := rfl
    rw [h0, hz]
    simp only [Pi.zero_apply]
    linarith

private theorem zero_lateral_nonneg {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) {ν Λ : ℝ} (A : StructureOperator n) [IsPStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a c : ℝ} (hac : a < c)
    {u : Space n × ℝ → ℝ} {Gu : Space n × ℝ → HilbertVec n}
    (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D a c) u Gu)
    (hu₀ : HasZeroLateralProfileOn p hD (Ioo a c) u Gu)
    (Pu : HPath D a c)
    (hPu : ∀ t : ClosedTime a c, PParabolic.Coefficient.IsIdentifiedSlice u Pu t)
    (hinit : ∀ᵐ x ∂spatialMeasure D, 0 ≤ Pu (initialTime hac) x) :
    ∀ t : ClosedTime a c, ∀ᵐ x ∂spatialMeasure D, 0 ≤ u (x,t.val) := by
  refine stopped_dirichlet_order hn p hp (ν := ν) (Λ := Λ) A hD hDb hac (constLift D a c 0)
    (constLift D a c 0) (fun _ _ => le_rfl) (const_weak_solution (ν := ν) (Λ := Λ) A hD a c 0) hu
    (const_zero_profile p hD a c 0) ?_ 0 Pu (const_slice a c 0) ?_ ?_
  · rw [zero_lift_sub, zero_lift_grad]; exact hu₀
  · intro t; rw [zero_lift_sub]; exact hPu t
  · filter_upwards [hinit, Lp.coeFn_zero ℝ 2 (spatialMeasure D)] with x hx hz
    change ((0 : HPath D a c) (initialTime hac) : ValueLp D) x + 0 ≤ Pu (initialTime hac) x + 0
    have h0 : ((0 : HPath D a c) (initialTime hac) : ValueLp D) = 0 := rfl
    rw [h0, hz]
    simp only [Pi.zero_apply]
    linarith

private theorem exists_zero_lateral_solution {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (hsing : p.val < 2) {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A] {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDL : Analysis.HasLipschitzBoundary D) (w₀ : ValueLp D) :
    ∃ (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (P : HPath D 0 6),
      PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D 0 6) u G ∧
      HasZeroLateralProfileOn p hD (Ioo 0 6) u G ∧
      (∀ τ : ClosedTime 0 6, PParabolic.Coefficient.IsIdentifiedSlice u P τ) ∧
      P (initialTime (by norm_num : (0:ℝ) < 6)) = w₀ := by
  let ν₁ : 2 < p.val → ℝ := fun _ => 1
  have : IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A := by
    rw [wienerMonotonicityConstant_of_le_two p hsing.le]
    exact isWienerStructure_of_le_two p hsing.le ν Λ A
  have hlift := PParabolic.Coefficient.Internal.stopped_dirichlet_energy_lift hn p hp ν Λ ν₁ A
    D hD hDb hDL 0 6 (by norm_num) (fun _ => 0)
    ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩ w₀
  obtain ⟨w, ⟨prof, d, hz, hd, hs, hder, hw0, heq, U, GU, hsl, hzero, hid, hsol⟩, -⟩ := hlift
  have h1 : (fun z => U z - (fun _ : Space n × ℝ => (0:ℝ)) z) = U := by
    funext z; simp
  have h2 : (fun z => GU z - testSpatialGradient (fun _ : Space n × ℝ => (0:ℝ)) z) = GU := by
    rw [test_spatial_gradient_const]; funext z; simp
  rw [h1, h2] at hzero
  rw [h1] at hid
  exact ⟨U, GU, w, hsol, hzero, hid, hw0⟩

private theorem tendsto_L1_of_slices {n : ℕ} {D : Set (Space n)} (hDb : Bornology.IsBounded D)
    {T : ℝ} (hT : 0 < T) (u : Space n × ℝ → ℝ) (P : HPath D 0 T)
    (hP : ∀ τ : ClosedTime 0 T, PParabolic.Coefficient.IsIdentifiedSlice u P τ)
    (f : Space n → ℝ) (hf : (P (initialTime hT) : Space n → ℝ) =ᵐ[spatialMeasure D] f) :
    Tendsto (fun τ : ℝ => eLpNorm (fun x => u (x,τ) - f x) 1 (spatialMeasure D))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let μ := spatialMeasure D
  have hμ : μ univ < ⊤ := by
    change volume.restrict D univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hDb.measure_lt_top
  let g : ℝ → ValueLp D := fun τ => P (projIcc 0 T hT.le τ)
  have hgc : Continuous g := P.continuous.comp continuous_projIcc
  have hg0 : g 0 = P (initialTime hT) := by
    change P (projIcc 0 T hT.le 0) = _
    rw [projIcc_left]
    rfl
  let C : ℝ≥0∞ := μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
  have hC : C ≠ ⊤ := by
    apply ENNReal.rpow_ne_top_of_nonneg (by norm_num) hμ.ne
  have hgt : Tendsto (fun τ => ‖g τ - g 0‖ₑ) (𝓝 (0:ℝ)) (𝓝 0) := by
    have h := ((hgc.sub (continuous_const (y := g 0))).enorm).tendsto (0:ℝ)
    simpa using h
  have hupper : Tendsto (fun τ => ‖g τ - g 0‖ₑ * C) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const hgt (Or.inr hC)
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [Ioo_mem_nhdsGT hT] with τ hτ
  let t : ClosedTime 0 T := ⟨τ, Ioo_subset_Icc_self hτ⟩
  have hgt' : g τ = P t := by
    change P (projIcc 0 T hT.le τ) = P t
    rw [projIcc_of_mem hT.le (Ioo_subset_Icc_self hτ)]
  have hae : (fun x => u (x,τ) - f x) =ᵐ[μ] ((g τ - g 0 : ValueLp D) : Space n → ℝ) := by
    rw [hgt', hg0]
    filter_upwards [hP t, hf, Lp.coeFn_sub (P t) (P (initialTime hT))] with x h1 h2 h3
    rw [h3, Pi.sub_apply, h2]
    exact congrArg (· - f x) h1
  rw [eLpNorm_congr_ae hae]
  calc eLpNorm ((g τ - g 0 : ValueLp D) : Space n → ℝ) 1 μ
      ≤ eLpNorm ((g τ - g 0 : ValueLp D) : Space n → ℝ) 2 μ * C :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num)
          (Lp.aestronglyMeasurable _)
    _ = ‖g τ - g 0‖ₑ * C := by rw [Lp.enorm_def]

theorem _root_.PParabolic.Coefficient.Internal.fixed_normalized_initial_mass {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (hsing : p.val < 2) (ν Λ : ℝ) (m₀ : ℝ) (hm₀ : 0 < m₀) (L : ℝ) (hL : 4 < L) (D₀ : ReferenceDomain n) (hD₀ : D₀.carrier = euclideanBall (8*L)) (A : StructureOperator n) [IsPStructure p ν Λ A] (v₀ : Space n → ℝ) (M : ℝ) (hM : ∀ᵐ x ∂volume.restrict D₀.carrier, v₀ x ∈ Icc 0 M) (hsupp : ∀ᵐ x ∂(spatialMeasure D₀.carrier).restrict ((euclideanBall (n := n) 2)ᶜ), v₀ x = 0) (hm : m₀ ≤ ∫ x in D₀.carrier, v₀ x) : let m := ∫ x in D₀.carrier, v₀ x; let datum := fun x => (m₀ / m) * v₀ x; (∫ x in D₀.carrier, datum x) = m₀ ∧ (∀ᵐ x ∂spatialMeasure D₀.carrier, 0 ≤ datum x ∧ datum x ≤ v₀ x) ∧ (∀ᵐ x ∂(spatialMeasure D₀.carrier).restrict ((euclideanBall (n := n) 2)ᶜ), datum x = 0) ∧ ∃ (u v : Space n × ℝ → ℝ) (G Gv : Space n × ℝ → HilbertVec n) (P Pv : HPath D₀.carrier 0 6), PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D₀.carrier 0 6) u G 0 ∧ HasZeroLateralProfileOn p D₀.isOpen (Ioo 0 6) u G ∧ (∀ τ : ClosedTime 0 6, IsIdentifiedSlice u P τ) ∧ (fun x => u (x,0)) =ᵐ[spatialMeasure D₀.carrier] v₀ ∧ PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D₀.carrier 0 6) v Gv 0 ∧ HasZeroLateralProfileOn p D₀.isOpen (Ioo 0 6) v Gv ∧ (∀ τ : ClosedTime 0 6, IsIdentifiedSlice v Pv τ) ∧ (fun x => v (x,0)) =ᵐ[spatialMeasure D₀.carrier] datum ∧ Tendsto (fun τ : ℝ => eLpNorm (fun x => u (x,τ) - v₀ x) 1 (spatialMeasure D₀.carrier)) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧ Tendsto (fun τ : ℝ => eLpNorm (fun x => v (x,τ) - datum x) 1 (spatialMeasure D₀.carrier)) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧ ∀ τ ∈ Icc (0 : ℝ) 6, ∀ᵐ x ∂spatialMeasure D₀.carrier, v (x,τ) ∈ Icc 0 (m₀/m*M) ∧ u (x,τ) ∈ Icc 0 M ∧ v (x,τ) ≤ u (x,τ) := by
  intro m datum
  have hD := D₀.isOpen
  have hDb := D₀.isBounded
  have hDL : Analysis.HasLipschitzBoundary D₀.carrier := by
    rw [hD₀]
    exact PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall
      (by linarith)
  have hint : Integrable v₀ (volume.restrict D₀.carrier) := by
    by_contra h
    have h0 : (∫ x in D₀.carrier, v₀ x) = 0 := integral_undef h
    linarith
  have hmpos : 0 < m := lt_of_lt_of_le hm₀ hm
  have hM0 : 0 ≤ M := by
    by_contra hneg
    have hz : v₀ =ᵐ[volume.restrict D₀.carrier] 0 :=
      hM.mono fun x hx => absurd (hx.1.trans hx.2) hneg
    have h0 : (∫ x in D₀.carrier, v₀ x) = 0 := by
      rw [integral_congr_ae hz]; simp
    linarith
  have hc0 : 0 ≤ m₀ / m := div_nonneg hm₀.le hmpos.le
  have hc1 : m₀ / m ≤ 1 := (div_le_one hmpos).mpr hm
  have : IsFiniteMeasure (spatialMeasure D₀.carrier) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hv₀2 : MemLp v₀ 2 (spatialMeasure D₀.carrier) :=
    MemLp.of_bound hint.aestronglyMeasurable M (hM.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hx.1], hx.2⟩)
  have hd2 : MemLp datum 2 (spatialMeasure D₀.carrier) := hv₀2.const_mul (m₀ / m)
  have h06 : (0:ℝ) < 6 := by norm_num
  obtain ⟨u, G, P, hu, hu₀, hP, hP0⟩ := exists_zero_lateral_solution hn p hp hsing
    (ν := ν) (Λ := Λ) A hD hDb hDL (hv₀2.toLp v₀)
  obtain ⟨v, Gv, Pv, hv, hv₀', hPv, hPv0⟩ := exists_zero_lateral_solution hn p hp hsing
    (ν := ν) (Λ := Λ) A hD hDb hDL (hd2.toLp datum)
  have hPi : (P (initialTime h06) : Space n → ℝ) =ᵐ[spatialMeasure D₀.carrier] v₀ := by
    rw [hP0]; exact hv₀2.coeFn_toLp
  have hPvi : (Pv (initialTime h06) : Space n → ℝ) =ᵐ[spatialMeasure D₀.carrier] datum := by
    rw [hPv0]; exact hd2.coeFn_toLp
  have hM' : ∀ᵐ x ∂spatialMeasure D₀.carrier, v₀ x ∈ Icc 0 M := hM
  refine ⟨?_, ?_, ?_, u, v, G, Gv, P, Pv, hu, hu₀, hP, (hP (initialTime h06)).trans hPi,
    hv, hv₀', hPv, (hPv (initialTime h06)).trans hPvi,
    tendsto_L1_of_slices hDb h06 u P hP v₀ hPi,
    tendsto_L1_of_slices hDb h06 v Pv hPv datum hPvi, ?_⟩
  · change (∫ x in D₀.carrier, m₀ / m * v₀ x) = m₀
    rw [integral_const_mul]
    exact div_mul_cancel₀ m₀ hmpos.ne'
  · filter_upwards [hM'] with x hx
    exact ⟨mul_nonneg hc0 hx.1, mul_le_of_le_one_left hx.1 hc1⟩
  · filter_upwards [hsupp] with x hx
    change m₀ / m * v₀ x = 0
    rw [hx, mul_zero]
  · intro τ hτ
    let t : ClosedTime 0 6 := ⟨τ, hτ⟩
    have hu0 := zero_lateral_nonneg hn p hp (ν := ν) (Λ := Λ) A hD hDb h06 hu hu₀ P hP
      (by filter_upwards [hPi, hM'] with x h1 h2; rw [h1]; exact h2.1) t
    have huM := zero_lateral_le_const hn p hp (ν := ν) (Λ := Λ) A hD hDb h06 hu hu₀ P hP M hM0
      (by filter_upwards [hPi, hM'] with x h1 h2; rw [h1]; exact h2.2) t
    have hv0 := zero_lateral_nonneg hn p hp (ν := ν) (Λ := Λ) A hD hDb h06 hv hv₀' Pv hPv
      (by filter_upwards [hPvi, hM'] with x h1 h2; rw [h1]; exact mul_nonneg hc0 h2.1) t
    have hvM := zero_lateral_le_const hn p hp (ν := ν) (Λ := Λ) A hD hDb h06 hv hv₀' Pv hPv
      (m₀ / m * M) (mul_nonneg hc0 hM0)
      (by filter_upwards [hPvi, hM'] with x h1 h2; rw [h1]
          exact mul_le_mul_of_nonneg_left h2.2 hc0) t
    have hvu := zero_lateral_order hn p hp (ν := ν) (Λ := Λ) A hD hDb h06 hv hu hv₀' hu₀ Pv P hPv hP
      (by filter_upwards [hPvi, hPi, hM'] with x h1 h2 h3; rw [h1, h2]
          exact mul_le_of_le_one_left h3.1 hc1) t
    filter_upwards [hu0, huM, hv0, hvM, hvu] with x a b c d e
    exact ⟨⟨c, d⟩, ⟨a, b⟩, e⟩

end FixedMassAssembly

end PParabolic.Coefficient.Internal

namespace PParabolic.Coefficient.Internal

open FunctionSpaces.Evolution

/-- The closed energy path restricts to each fitted compact cylinder. -/
private theorem local_l2_path_of_identified {n : ℕ} {D : Set (Space n)} {a c : ℝ}
    {u : Space n × ℝ → ℝ} (P : HPath D a c) (hP : ∀ τ, IsIdentifiedSlice u P τ) :
    HasLocalL2Path (spaceTimeCylinder D a c) u := by
  intro E hE hc s t hst hfit
  have hEsub : E ⊆ D := fun x hx => (hfit (show (x,s) ∈ closure E ×ˢ Icc s t from ⟨subset_closure hx, left_mem_Icc.mpr hst.le⟩)).1
  by_cases hempty : E = ∅
  · subst E
    refine ⟨0, fun τ => ?_⟩
    unfold IsIdentifiedSlice Filter.EventuallyEq
    change ∀ᶠ x in ae (volume.restrict (∅ : Set (Space n))), u (x,τ.val) = (0 : HPath ∅ s t) τ x
    rw [Measure.restrict_empty, ae_zero]
    exact Filter.eventually_bot
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hempty
  have hs : a ≤ s := (hfit (show (x,s) ∈ closure E ×ˢ Icc s t from ⟨subset_closure hx, left_mem_Icc.mpr hst.le⟩)).2.1.le
  have ht : t ≤ c := (hfit (show (x,t) ∈ closure E ×ˢ Icc s t from ⟨subset_closure hx, right_mem_Icc.mpr hst.le⟩)).2.2.le
  refine ⟨PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hEsub P) hs ht, ?_⟩
  intro τ
  let τ' : ClosedTime a c := ⟨τ.val, hs.trans τ.property.1, τ.property.2.trans ht⟩
  have hτ : (fun x => u (x,τ.val)) =ᵐ[spatialMeasure E] (P τ' : Space n → ℝ) :=
    ae_mono (Measure.restrict_mono hEsub le_rfl) (hP τ')
  exact hτ.trans (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hEsub (P τ')).symm

/-- On a bounded base the identified L² slices have a continuous total mass. -/
private theorem continuousOn_identified_mass {n : ℕ} {D : Set (Space n)} {a c : ℝ}
    (hb : Bornology.IsBounded D) {u : Space n × ℝ → ℝ}
    (P : HPath D a c) (hP : ∀ τ, IsIdentifiedSlice u P τ) :
    ContinuousOn (realSliceMass D u) (Icc a c) := by
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  change ContinuousOn (fun τ => ∫ x in D, u (x,τ)) (Icc a c)
  simpa only [id_eq, one_mul] using
    (continuousOn_slice_moment P hP (LipschitzWith.id (α := ℝ)) rfl
      (memLp_const (μ := spatialMeasure D) (p := 2) (1 : ℝ)))

set_option linter.unusedVariables false in
/-- The structural integral Harnack estimate retains the normalized initial mass on the receiver. -/
theorem _root_.PParabolic.Coefficient.Internal.normalized_integral_mass_floor {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (hsing : p.val < 2) (ν Λ : ℝ) : ∃ γH : ℝ, 0 < γH ∧ ∀ (L : ℝ) (hL : 4 < L) (D₀ : ReferenceDomain n) (hD₀ : D₀.carrier = euclideanBall (8*L)) (A : StructureOperator n) [IsPStructure p ν Λ A] (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (P : HPath D₀.carrier 0 6) (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D₀.carrier 0 6) u G 0 ∧ HasZeroLateralProfileOn p D₀.isOpen (Ioo 0 6) u G ∧ (∀ τ : ClosedTime 0 6, IsIdentifiedSlice u P τ)) (v₀ : Space n → ℝ) (M : ℝ) (hM : ∀ᵐ x ∂volume.restrict D₀.carrier, v₀ x ∈ Icc 0 M) (hbot : (fun x => u (x,0)) =ᵐ[spatialMeasure D₀.carrier] v₀) (hsupp : ∀ᵐ x ∂(spatialMeasure D₀.carrier).restrict ((euclideanBall (n := n) 2)ᶜ), v₀ x = 0) (hfit : closure (Metric.ball (0 : Space n) (4)) ⊆ D₀.carrier) (hpos : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D₀.carrier 0 6), 0 ≤ u z) (hl1 : Tendsto (fun τ : ℝ => eLpNorm (fun x => u (x,τ) - v₀ x) 1 (spatialMeasure D₀.carrier)) (𝓝[>] (0 : ℝ)) (𝓝 0)), let lam := (n : ℝ) * (p.val - 2) + p.val; let m₀ := 1 + 2 * γH * (6 / (2 : ℝ)^lam) ^ (1 / (2 - p.val)); (∫ x in D₀.carrier, v₀ x) = m₀ → ∀ τ ∈ Ioo (0 : ℝ) 6, m₀ / (2 * γH) ≤ realSliceMass (Metric.ball (0 : Space n) (4)) u τ := by
  obtain ⟨γ, hγ, hH⟩ := dgv_integral_harnack hn p hp hsing ν Λ
  refine ⟨γ, hγ, ?_⟩
  intro L hL D₀ hD₀ A inst u G P hu v₀ M hM hbot hsupp hfit hpos hl1 lam m₀ hm τ hτ
  let B (r : ℝ) := Metric.ball (0 : Space n) r
  let U := spaceTimeCylinder D₀.carrier 0 6
  have hP := hu.2.2
  have hweak : PParabolic.Coefficient.IsWeakSolution p A U u := ⟨G, hu.1⟩
  have hpath : HasLocalL2Path U u := local_l2_path_of_identified P hP
  have htrunc := dgv_structural_truncations hn p hp hsing ν Λ A U u hweak hpos hpath
  have hB₂₄ : B 2 ⊆ B 4 := Metric.ball_subset_ball (by norm_num)
  have hB₄ : B 4 ⊆ D₀.carrier := subset_closure.trans hfit
  have hB₂ : B 2 ⊆ D₀.carrier := hB₂₄.trans hB₄
  have hmass (r : ℝ) (hr : B r ⊆ D₀.carrier) :
      ContinuousOn (realSliceMass (B r) u) (Icc 0 6) := by
    let P' := Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hr P
    apply continuousOn_identified_mass Metric.isBounded_ball P'
    intro t
    have hR : (fun x => u (x,t.val)) =ᵐ[spatialMeasure (B r)] (P t : Space n → ℝ) :=
      ae_mono (Measure.restrict_mono hr le_rfl) (hP t)
    exact hR.trans (Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hr (P t)).symm
  have hbotmass : realSliceMass (B 2) u 0 = m₀ := by
    unfold realSliceMass
    rw [integral_congr_ae (ae_mono (Measure.restrict_mono hB₂ le_rfl) hbot), ← hm]
    have hball : euclideanBall (n := n) 2 ⊆ B 2 := by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right]
      exact (FunctionSpaces.norm_le_spatialLength x).trans_lt hx
    have hz : ∀ᵐ x ∂(spatialMeasure D₀.carrier).restrict (B 2)ᶜ, v₀ x = 0 :=
      ae_mono (Measure.restrict_mono (compl_subset_compl.mpr hball) le_rfl) hsupp
    calc
      (∫ x in B 2, v₀ x) = ∫ x in B 2, v₀ x ∂spatialMeasure D₀.carrier := by
        rw [spatialMeasure, Measure.restrict_restrict Metric.isOpen_ball.measurableSet,
          inter_eq_left.mpr hB₂]
      _ = ∫ x in D₀.carrier, v₀ x := by
        rw [← integral_indicator Metric.isOpen_ball.measurableSet]
        exact integral_congr_ae ((ae_restrict_iff' Metric.isOpen_ball.measurableSet.compl).mp hz |>.mono
          fun x hx => by
            by_cases h : x ∈ B 2
            · exact indicator_of_mem h _
            · rw [indicator_of_notMem h, hx h])
  let C := (6 / (2 : ℝ)^lam) ^ (1 / (2 - p.val))
  have hpair (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 6) :
      realSliceMass (B 2) u r ≤ γ * realSliceMass (B 4) u τ + γ * C := by
    let s := min r τ / 2
    let t := (max r τ + 6) / 2
    have hs0 : 0 < s := half_pos (lt_min hr.1 hτ.1)
    have hsr : s < r := (half_lt_self (lt_min hr.1 hτ.1)).trans_le (min_le_left _ _)
    have hsτ : s < τ := (half_lt_self (lt_min hr.1 hτ.1)).trans_le (min_le_right _ _)
    have hmax : max r τ < 6 := max_lt hr.2 hτ.2
    have hrt : r < t := (le_max_left r τ).trans_lt (by dsimp [t]; linarith only [hmax])
    have hτt : τ < t := (le_max_right r τ).trans_lt (by dsimp [t]; linarith only [hmax])
    have ht6 : t < 6 := by dsimp [t]; linarith
    have hst := hsr.trans hrt
    have hfit' : closure (B 4) ×ˢ Icc s t ⊆ U :=
      prod_mono hfit (fun x hx => ⟨hs0.trans_le hx.1, hx.2.trans_lt ht6⟩)
    have himage (a : ℝ) :
        (realSliceMass (B a) u) '' Ioo s t ⊆ (realSliceMass (B a) u) '' Icc 0 6 := by
      apply image_mono
      intro x hx
      exact ⟨(hs0.trans hx.1).le, (hx.2.trans ht6).le⟩
    have hup := ((isCompact_Icc.image_of_continuousOn (hmass 2 hB₂)).bddAbove).mono
      (himage 2)
    have hlo := ((isCompact_Icc.image_of_continuousOn (hmass 4 hB₄)).bddBelow).mono
      (himage 4)
    have hest := hH A U u hweak hpos hpath htrunc 2 (by norm_num) 0 s t hst
      (by rw [show (2 : ℝ) * 2 = 4 by norm_num]; exact hfit')
    dsimp only at hest
    rw [show (2 : ℝ) * 2 = 4 by norm_num] at hest
    change sSup (realSliceMass (B 2) u '' Ioo s t) ≤
      γ * sInf (realSliceMass (B 4) u '' Ioo s t) +
        γ * ((t-s) / (2:ℝ)^lam) ^ (1 / (2-p.val)) at hest
    refine (le_csSup hup ⟨r, ⟨hsr, hrt⟩, rfl⟩).trans (hest.trans ?_)
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (csInf_le hlo ⟨τ, ⟨hsτ, hτt⟩, rfl⟩) hγ.le
    · apply mul_le_mul_of_nonneg_left _ hγ.le
      exact Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right (by linarith only [ht6, hs0]) (by positivity))
        (by positivity)
  have hlim : Tendsto (realSliceMass (B 2) u) (𝓝[>] (0 : ℝ)) (𝓝 m₀) := by
    rw [← hbotmass]
    refine ((hmass 2 hB₂) 0 (by norm_num)).mono_left ?_
    exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (mem_of_superset (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 6)) Ioo_subset_Icc_self))
  have hnear : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) 6 := Ioo_mem_nhdsGT (by norm_num)
  have hmassle := le_of_tendsto hlim (hnear.mono hpair)
  apply (div_le_iff₀ (mul_pos (by norm_num) hγ)).mpr
  change m₀ ≤ realSliceMass (B 4) u τ * (2 * γ)
  have hm₀ : m₀ = 1 + 2 * γ * C := rfl
  linarith only [hmassle, hm₀]

end PParabolic.Coefficient.Internal

namespace PParabolic.Coefficient.Internal

open PParabolic.FunctionSpaces (DirichletSpace)
open FunctionSpaces.Evolution
open PParabolic.Analysis.Internal.Analysis (positivePartEnergy positivePartEnergy_eq_integral)
open PParabolic.Equation.LocalEnergy.Weak (cylinderMeasure testTimeDerivative testSpatialGradient)

/-- The zero-lateral level test represents the derivative of the positive-part energy. -/
private theorem receiver_level_test {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a c : ℝ} (hac : a < c)
    (hp' : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hzero : HasZeroLateralProfileOn p hD (Ioo a c) u G)
    (P : HPath D a c) (hP : ∀ t, IsIdentifiedSlice u P t)
    (d : Time a c → DirichletDual hn p hD hDb)
    (hd : MemLp d p.dual.q (timeMeasure a c))
    (hder : FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p hD hDb hp' P d)
    (k : ℝ) (hk : 0 ≤ k) :
    ∃ (κ : ValueLp D) (w : Time a c → DirichletSpace hn p hD hDb),
      (κ : Space n → ℝ) =ᵐ[spatialMeasure D] (fun _ => k) ∧
      (∀ᵐ t ∂timeMeasure a c, ∀ᵐ x ∂spatialMeasure D,
        (w t).gradientLp x = if k < u (x,t.val) then G (x,t.val) else 0) ∧
      Integrable (fun t => d t (w t)) (timeMeasure a c) ∧
      ∀ t : ClosedTime a c, positivePartEnergy (P t) κ - positivePartEnergy (P (initialTime hac)) κ =
        ∫ s, d s (w s) ∂timeSliceMeasure (initialTime hac) t := by
  classical
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hkLp : MemLp (fun _ : Space n => k) 2 (spatialMeasure D) := memLp_const k
  let κ := hkLp.toLp _
  have hκ : (κ : Space n → ℝ) =ᵐ[spatialMeasure D] fun _ => k := hkLp.coeFn_toLp
  let F := constLift D a c k
  obtain ⟨F₀, hF₀, hcF₀, hloc⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_compact_smooth_lifting_extension hDb F
  obtain ⟨l, hl, hlv, hlg⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_continuous_sobolev_profile_of_compact_smooth
      p hD hDb F₀ hF₀ hcF₀
  obtain ⟨z, hz, hzrep⟩ := hzero
  let Z (t : Time a c) := FunctionSpaces.ZeroTraceClass.toSobolev p hD (z t.val)
  have hZ : MemLp Z p.q (timeMeasure a c) :=
    (FunctionSpaces.ZeroTraceClass.toSobolev p hD).toContinuousLinearMap.comp_memLp'
      (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr hz)
  let r := l a
  have hrv : ((r.val.fst : Lp ℝ p.q (spatialMeasure D)) : Space n → ℝ) =ᵐ[spatialMeasure D]
      fun _ => k := by
    filter_upwards [hlv a, ae_restrict_mem hD.measurableSet] with x hx hDx
    exact hx.trans (hloc (x,a) ⟨subset_closure hDx, left_mem_Icc.mpr hac.le⟩).eq_of_nhds
  have hrg : ((r.val.snd : Lp (HilbertVec n) p.q (spatialMeasure D)) : Space n → HilbertVec n)
      =ᵐ[spatialMeasure D] 0 := by
    filter_upwards [hlg a, ae_restrict_mem hD.measurableSet] with x hx hDx
    have hh := hloc (x,a) ⟨subset_closure hDx, left_mem_Icc.mpr hac.le⟩
    rw [hx, PParabolic.Equation.LocalEnergy.Weak.smoothSpatialGradient_slice_eq_testSpatialGradient
      (hF₀.differentiable (by simp)) x a]
    unfold testSpatialGradient
    rw [hh.fderiv_eq]
    change _ = (0 : HilbertVec n)
    exact congrFun (test_spatial_gradient_const (n := n) k) (x,a)
  obtain ⟨w, hw, hwrep⟩ :=
    exists_dirichlet_positivePart_profile_of_nonneg (hb := hDb) hn p Z (fun _ => r) hZ
      (memLp_const r) (Eventually.of_forall fun t => (z t.val).property)
      (Eventually.of_forall fun _ => hrv.mono fun _ hx => hx.symm ▸ hk)
  have hzs := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hzrep
  have hwv : ∀ᵐ t ∂timeMeasure a c, (w t).scalarLp =ᵐ[spatialMeasure D]
      fun x => max (u (x,t.val) - k) 0 := by
    filter_upwards [hwrep, hzs] with t ht hz'
    filter_upwards [ht, hz'.1, hrv] with x hx hzv hrx
    change (Z t).val.fst x = u (x,t.val) at hzv
    rw [hx, hzv, hrx]
  have hwg : ∀ᵐ t ∂timeMeasure a c, ∀ᵐ x ∂spatialMeasure D,
      (w t).gradientLp x = if k < u (x,t.val) then G (x,t.val) else 0 := by
    filter_upwards [hwrep, hzs] with t ht hz'
    let Y := Z t - r
    have hgEq : DirichletSpace.toSobolevContinuousLinearMap (w t) =
        FunctionSpaces.Internal.Replacement.Order.positivePartClass Y := by
      apply Sobolev.value_injective p hD
      change (w t).scalarLp = (FunctionSpaces.Internal.Replacement.Order.positivePartClass Y).val.fst
      apply Lp.ext
      filter_upwards [ht, FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae Y,
        Lp.coeFn_sub (Z t).val.fst r.val.fst] with x hwx hpx hYx
      change Y.val.fst x = _ at hYx
      rw [hwx, hpx, hYx, Pi.sub_apply]
    have hgrad := FunctionSpaces.Internal.Replacement.Order.positivePartClass_gradient_ae Y
    rw [← hgEq, DirichletSpace.toSobolevContinuousLinearMap_snd] at hgrad
    filter_upwards [hgrad, Lp.coeFn_sub (Z t).val.fst r.val.fst, Lp.coeFn_sub (Z t).val.snd r.val.snd,
      hz'.1, hz'.2, hrv, hrg] with x hx hy hg hzv hzg hkv hkg
    change Y.val.fst x = _ at hy
    change Y.val.snd x = _ at hg
    change (Z t).val.fst x = _ at hzv
    change (Z t).val.snd x = _ at hzg
    simp only [Pi.sub_apply, hzv, hkv] at hy
    simp only [Pi.sub_apply, hzg, hkg, Pi.zero_apply, sub_zero] at hg
    have hmem : x ∈ {y | 0 < Y.val.fst y} ↔ k < u (x,t.val) := by
      change 0 < Y.val.fst x ↔ _
      rw [hy, sub_pos]
    rw [hx, FunctionSpaces.SobolevTruncation.levelGradient]
    by_cases hlt : k < u (x,t.val)
    · rw [indicator_of_mem (hmem.mpr hlt), if_pos hlt, hg]
    · rw [indicator_of_notMem (fun hm => hlt (hmem.mp hm)), if_neg hlt]
  have hshared : ∀ᵐ t ∂timeMeasure a c,
      FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp' (w t) = Lp.posPart (P.interior t - κ) := by
    filter_upwards [hwv] with t ht
    apply Lp.ext
    filter_upwards [DirichletSpace.toValueLp_ae hp' (w t), ht, Lp.coeFn_posPart (P.interior t - κ),
      hP (Time.toClosed t), Lp.coeFn_sub (P.interior t) κ, hκ] with x hx hval hpos hP' hsub hkx
    change u (x,t.val) = P.interior t x at hP'
    rw [hx, hval, hpos, hsub, Pi.sub_apply, hkx, hP']
  obtain ⟨hi, hchain⟩ := FunctionSpaces.Internal.Evolution.positivePartEnergy_time_identity
    hp' hac P κ hd hw hder hshared
  exact ⟨κ, w, hκ, hwg, hi, fun t => hchain (initialTime hac) t t.property.1⟩

private theorem receiver_level_energy {n : ℕ} {D : Set (Space n)} {a c : ℝ}
    {u : Space n × ℝ → ℝ} (P : HPath D a c) (hP : ∀ t, IsIdentifiedSlice u P t)
    {κ : ValueLp D} {k : ℝ} (hκ : (κ : Space n → ℝ) =ᵐ[spatialMeasure D] fun _ => k)
    (t : ClosedTime a c) :
    positivePartEnergy (P t) κ = ∫ x in D, (1/2 : ℝ) * (max (u (x,t.val) - k) 0)^2 := by
  rw [positivePartEnergy_eq_integral]
  apply integral_congr_ae
  filter_upwards [hκ, hP t, Lp.coeFn_posPart (P t - κ), Lp.coeFn_sub (P t) κ]
    with x hxκ hxP hpos hsub
  rw [hpos, hsub, Pi.sub_apply, hxκ, ← hxP]

private def receiverSignPrimitive (k x : ℝ) : ℝ :=
  ((max x 0)^2 - (max (x - k) 0)^2) / (2 * k)

private theorem receiver_sign_primitive_bounds {k x : ℝ} (hk : 0 < k) (hx : 0 ≤ x) :
    0 ≤ receiverSignPrimitive k x ∧ x - k ≤ receiverSignPrimitive k x ∧
      receiverSignPrimitive k x ≤ x := by
  unfold receiverSignPrimitive
  rw [max_eq_left hx]
  have hk' : 0 < 2 * k := mul_pos (by norm_num) hk
  by_cases h : k ≤ x
  · rw [max_eq_left (sub_nonneg.mpr h)]
    refine ⟨(le_div_iff₀ hk').mpr ?_, (le_div_iff₀ hk').mpr ?_, (div_le_iff₀ hk').mpr ?_⟩
    all_goals nlinarith only [sq_nonneg k, mul_nonneg hk.le (sub_nonneg.mpr h)]
  · have h' := (le_of_not_ge h)
    rw [max_eq_right (sub_nonpos.mpr h'), zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero]
    refine ⟨div_nonneg (sq_nonneg _) hk'.le,
      (sub_nonpos.mpr h').trans (div_nonneg (sq_nonneg _) hk'.le), (div_le_iff₀ hk').mpr ?_⟩
    nlinarith only [mul_nonneg hx (sub_nonneg.mpr h'), mul_nonneg hx hk.le]

set_option linter.unusedVariables false in
/-- The regularized positive sign test bounds the mass at every closed positive time. -/
theorem _root_.PParabolic.Coefficient.Internal.normalized_mass_upper {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (hsing : p.val < 2) (ν Λ : ℝ) (m₀ : ℝ) (hm₀ : 0 < m₀) (L : ℝ) (hL : 4 < L) (D₀ : ReferenceDomain n) (hD₀ : D₀.carrier = euclideanBall (8*L)) (A : StructureOperator n) [IsPStructure p ν Λ A] (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (P : HPath D₀.carrier 0 6) (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D₀.carrier 0 6) u G 0 ∧ HasZeroLateralProfileOn p D₀.isOpen (Ioo 0 6) u G ∧ (∀ τ : ClosedTime 0 6, IsIdentifiedSlice u P τ)) (hpos : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D₀.carrier 0 6), 0 ≤ u z) (hm : realSliceMass (D₀.carrier) u 0 = m₀) : ∀ τ ∈ Ioc (0 : ℝ) 6, realSliceMass (D₀.carrier) u τ ≤ m₀ := by
  classical
  intro τ hτ
  let D := D₀.carrier
  have hD := D₀.isOpen
  have hDb := D₀.isBounded
  have h06 : (0 : ℝ) < 6 := by norm_num
  let t : ClosedTime 0 6 := ⟨τ, hτ.1.le, hτ.2⟩
  let t₀ := initialTime h06
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 6)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let F := constLift D 0 6 0
  have hz : HasZeroLateralProfileOn p hD (Ioo 0 6)
      (u - F.toFun) (G - testSpatialGradient F.toFun) := by
    rw [zero_lift_sub, zero_lift_grad]
    exact hu.2.1
  have hP' : ∀ t', IsIdentifiedSlice (u - F.toFun) P t' := by
    rw [zero_lift_sub]
    exact hu.2.2
  obtain ⟨hE, d, hd, hder, hdraw⟩ := stopped_dirichlet_path_binding hn p hp
    (ν := ν) (Λ := Λ) A hD hDb h06 ⟨F.neighborhood, F.isOpen, F.contains, F.smooth⟩
    hu.1 hz P hP'
  have htimezero : testTimeDerivative F.toFun = 0 := by
    ext z
    simp [F, constLift, testTimeDerivative]
  have hdraw' : ∀ᵐ s ∂timeMeasure 0 6, ∀ w : DirichletSpace hn p hD hDb,
      d s w = -(∫ x, inner ℝ (A (x,s.val) (G (x,s.val))) (w.gradientLp x) ∂spatialMeasure D) := by
    simpa only [htimezero, Pi.zero_apply, neg_zero, zero_mul, integral_zero, zero_sub] using hdraw
  have hpos' : ∀ᵐ z ∂cylinderMeasure D 0 6, 0 ≤ u z :=
    (cylinder_measure_eq_restrict D 0 6).symm ▸ hpos
  have hnonneg := PParabolic.Coefficient.Internal.nonneg_identified_slices hDb h06 P hu.2.2 hpos'
  have hflux := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr
    (PParabolic.Analysis.Internal.ae_memLp_sections p.dual
      (max_memLp_flux (ν := ν) (Λ := Λ) A hE.gradient_memLp))
  have hco : ∀ᵐ z ∂cylinderMeasure D 0 6, 0 ≤ inner ℝ (A z (G z)) (G z) := by
    rw [cylinder_measure_eq_restrict]
    filter_upwards [ae_restrict_of_ae
      (IsPStructure.coercive (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))] with z h
    exact (mul_nonneg (IsPStructure.ν_pos (p := p) (Λ := Λ) (𝒜 := A)).le
      (Real.rpow_nonneg (norm_nonneg _) _)).trans (h (G z))
  have hco' := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr
    (FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hco)
  obtain ⟨κ₀, w₀, hκ₀, hw₀, hi₀, hchain₀⟩ :=
    receiver_level_test hn p hD hDb h06 _ hu.2.1 P hu.2.2 d hd hder 0 le_rfl
  change realSliceMass D u t.val ≤ m₀
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let V := (spatialMeasure D).real univ
  have hV : 0 ≤ V := measureReal_nonneg
  let k := ε / (V + 1)
  have hk : 0 < k := div_pos hε (by positivity)
  have hkV : k * V ≤ ε := by
    calc
      k * V ≤ k * (V + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hk.le
      _ = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨κk, wk, hκk, hwk, hik, hchaink⟩ :=
    receiver_level_test hn p hD hDb h06 _ hu.2.1 P hu.2.2 d hd hder k hk.le
  have horder : ∀ᵐ s ∂timeMeasure 0 6, d s (w₀ s) ≤ d s (wk s) := by
    filter_upwards [hdraw', hflux, hco', hw₀, hwk] with s hd' hf hc h0 h1
    rw [hd', hd', neg_le_neg_iff]
    apply integral_mono_ae
      (PParabolic.Analysis.Internal.integrable_dual_inner p hf (Lp.memLp (wk s).gradientLp))
      (PParabolic.Analysis.Internal.integrable_dual_inner p hf (Lp.memLp (w₀ s).gradientLp))
    filter_upwards [hc, h0, h1] with x hx h0x h1x
    rw [h0x, h1x]
    by_cases h : k < u (x,s.val)
    · rw [if_pos h, if_pos (hk.trans h)]
    · rw [if_neg h, inner_zero_right]
      split_ifs
      · exact hx
      · rw [inner_zero_right]
  have henergy := integral_mono_ae
    (hi₀.mono_measure Measure.restrict_le_self) (hik.mono_measure Measure.restrict_le_self)
    (ae_mono (μ := timeSliceMeasure t₀ t) Measure.restrict_le_self horder)
  change (∫ s, d s (w₀ s) ∂timeSliceMeasure (initialTime h06) t) ≤
    ∫ s, d s (wk s) ∂timeSliceMeasure (initialTime h06) t at henergy
  rw [← hchain₀ t, ← hchaink t] at henergy
  let J := receiverSignPrimitive k
  have hmoment (q : ClosedTime 0 6) :
      (∫ x in D, J (u (x,q.val))) =
        (positivePartEnergy (P q) κ₀ - positivePartEnergy (P q) κk) / k := by
    rw [receiver_level_energy P hu.2.2 hκ₀ q, receiver_level_energy P hu.2.2 hκk q]
    have hm (r : ℝ) : Integrable (fun x => (1/2 : ℝ) * (max (u (x,q.val) - r) 0)^2)
        (spatialMeasure D) := by
      have hmem : MemLp (fun x => max (u (x,q.val) - r) 0) 2 (spatialMeasure D) := by
        have hmem : MemLp (fun x => u (x,q.val) - r) 2 (spatialMeasure D) :=
          ((Lp.memLp (P q)).ae_eq (hu.2.2 q).symm).sub (memLp_const r)
        exact hmem.pos_part
      exact (hmem.integrable_sq).const_mul _
    rw [← integral_sub (hm 0) (hm k), ← integral_div]
    apply integral_congr_ae
    filter_upwards with x
    simp only [J, receiverSignPrimitive, sub_zero]
    ring
  have hJle : (∫ x in D, J (u (x,t.val))) ≤ ∫ x in D, J (u (x,t₀.val)) := by
    rw [hmoment t, hmoment t₀]
    apply div_le_div_of_nonneg_right _ hk.le
    linarith only [henergy]
  have hUi (q : ClosedTime 0 6) : Integrable (fun x => u (x,q.val)) (spatialMeasure D) :=
    ((Lp.memLp (P q)).integrable (by norm_num)).congr ((hu.2.2 q).symm)
  have hJi (q : ClosedTime 0 6) : Integrable (fun x => J (u (x,q.val))) (spatialMeasure D) := by
    have hcJ : Continuous J := by unfold J receiverSignPrimitive; fun_prop
    apply (hUi q).mono' (hcJ.comp_aestronglyMeasurable (hUi q).aestronglyMeasurable)
    filter_upwards [hnonneg q] with x hx
    obtain ⟨h1, _, h2⟩ := receiver_sign_primitive_bounds hk hx
    rwa [Real.norm_eq_abs, abs_of_nonneg h1]
  have hlow : (∫ x in D, u (x,t.val) - k) ≤ ∫ x in D, J (u (x,t.val)) :=
    integral_mono_ae ((hUi t).sub (integrable_const k)) (hJi t)
      ((hnonneg t).mono fun _ hx => (receiver_sign_primitive_bounds hk hx).2.1)
  have hupp : (∫ x in D, J (u (x,t₀.val))) ≤ realSliceMass D u 0 :=
    integral_mono_ae (hJi t₀) (hUi t₀)
      ((hnonneg t₀).mono fun _ hx => (receiver_sign_primitive_bounds hk hx).2.2)
  have hsum := hlow.trans (hJle.trans hupp)
  change (∫ x, u (x,t.val) - k ∂spatialMeasure D) ≤ realSliceMass D u 0 at hsum
  rw [integral_sub (hUi t) (integrable_const k), integral_const, smul_eq_mul] at hsum
  change realSliceMass D u t.val - V * k ≤ realSliceMass D u 0 at hsum
  change realSliceMass D u 0 = m₀ at hm
  linarith only [hsum, hm, hkV, mul_comm V k]

end PParabolic.Coefficient.Internal

namespace PParabolic.Coefficient.Internal

open PParabolic.Equation.LocalEnergy.Scaling (affineSpaceTime affineSpaceTimeHomeomorph)
open PParabolic.Equation.Internal.LocalEnergy.Scaling (affineSpaceTime_preimage_cylinder)
open PParabolic.FunctionSpaces (quantitativePhysicalBall)

/-- Transport the normalized homogeneous continuity theorem to a neighborhood of an interior point. -/
private theorem receiver_chart_continuity {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (hsing : p.val < 2) {ν Λ : ℝ} (A : StructureOperator n)
    [IsPStructure p ν Λ A] {Q : Set (Space n × ℝ)} (hQ : IsOpen Q)
    {u : Space n × ℝ → ℝ} (hu : PParabolic.Coefficient.IsWeakSolution p A Q u)
    {M : ℝ} (hM : ∀ᵐ z ∂volume.restrict Q, u z ∈ Icc 0 M)
    (z₀ : Q) :
    ∃ (O : Set (Space n × ℝ)) (v : Space n × ℝ → ℝ),
      IsOpen O ∧ z₀.val ∈ O ∧ O ⊆ Q ∧ ContinuousOn v O ∧ v =ᵐ[volume.restrict O] u := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hQ z₀.val z₀.property
  let r := δ / 4
  let q := max 1 M
  have hr : 0 < r := by dsimp [r]; positivity
  have hq : 0 < q := zero_lt_one.trans_le (le_max_left _ _)
  let O := spaceTimeCylinder (quantitativePhysicalBall z₀.val.1 (r * 2))
    (z₀.val.2 + r * (-2)) (z₀.val.2 + r * 2)
  have hO : IsOpen O := (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _).prod isOpen_Ioo
  have hzO : z₀.val ∈ O := by
    refine ⟨?_, ?_, ?_⟩
    · change spatialLength (z₀.val.1 - z₀.val.1) < r * 2
      rw [sub_self]
      have hz : spatialLength (0 : Space n) = 0 := by simp [Analysis.spatialLength_eq_norm]
      rw [hz]
      positivity
    · linarith only [hr]
    · linarith only [hr]
  have hOQ : O ⊆ Q := by
    intro z hz
    apply hball
    have hx := FunctionSpaces.Internal.quantitativePhysicalBall_subset_ball _ _ hz.1
    have ht := hz.2
    change z.2 ∈ Ioo (z₀.val.2 + r * (-2)) (z₀.val.2 + r * 2) at ht
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(Metric.mem_ball.mp hx).trans (by dsimp [r]; linarith only [hδ]),
      by rw [Real.dist_eq, abs_lt]; dsimp [r] at ht; constructor <;> linarith only [ht.1, ht.2, hδ]⟩
  let U := euclideanBall (n := n) 2 ×ˢ Ioo (-2 : ℝ) 2
  let e := affineSpaceTimeHomeomorph z₀.val.1 z₀.val.2 hr hr
  have hpre : e ⁻¹' O = U := affineSpaceTime_preimage_cylinder z₀.val.1 z₀.val.2 hr hr 2 (-2) 2
  let B := positiveTimedAffineOperator p A z₀.val r q r hr hq hr
  let clock := positiveAffineTimeMultiplier p r q r hr hq hr
  let : IsPStructure p (clock * ν) (clock * Λ) B :=
    isPStructure_timedAffineOperator (ν := ν) (Λ := Λ) z₀.val hr hq hr
  let w := fun z => u (e z) / q
  have hw : PParabolic.Coefficient.IsWeakSolution p B U w := by
    have h := (isWeakSolution_affine_iff (ν := ν) (Λ := Λ) z₀.val hr hq hr).mpr (hu.restrict hO hOQ)
    have hsrc : positiveAffineSource z₀.val r q r (0 : Space n × ℝ → ℝ) hr hq hr = 0 := by
      funext z
      simp [positiveAffineSource, affineSource]
    change PParabolic.Coefficient.IsWeakSolution p B (e ⁻¹' O)
      (fun z => q⁻¹ * u (e z)) (positiveAffineSource z₀.val r q r 0 hr hq hr) at h
    rw [hpre, hsrc] at h
    simpa only [w, div_eq_inv_mul] using h
  have hw01 : ∀ᵐ z ∂volume.restrict U, w z ∈ Icc 0 1 := by
    rw [← hpre]
    exact ((ae_affine_preimage_iff z₀.val hr hr O (fun z => u z ∈ Icc 0 M)).mpr
      (ae_mono (Measure.restrict_mono hOQ le_rfl) hM)).mono fun z hz =>
        ⟨div_nonneg hz.1 hq.le, (div_le_one hq).mpr (hz.2.trans (le_max_right _ _))⟩
  obtain ⟨_, _, _, _, hh⟩ :=
    homogeneous_singular_interior_holder hn p hp hsing (clock * ν) (clock * Λ)
  obtain ⟨v, hvc, hvw, _⟩ := hh B w hw hw01
  let v' := fun z => q * v (e.symm z)
  refine ⟨O, v', hO, hzO, hOQ, ?_, ?_⟩
  · apply continuousOn_const.mul (hvc.comp e.symm.continuous.continuousOn ?_)
    intro z hz
    change e.symm z ∈ U
    rw [← hpre]
    simpa only [mem_preimage, e.apply_symm_apply] using hz
  · apply (ae_affine_preimage_iff z₀.val hr hr O (fun z => v' z = u z)).mp
    change ∀ᵐ z ∂volume.restrict (e ⁻¹' O), v' (e z) = u (e z)
    rw [hpre]
    filter_upwards [hvw] with z hz
    change q * v (e.symm (e z)) = u (e z)
    rw [e.symm_apply_apply, hz]
    exact mul_div_cancel₀ _ hq.ne'

/-- Continuous local representatives agree on open overlaps and glue on the open slab. -/
private theorem receiver_glue_charts {n : ℕ}
    {Q : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ}
    (hchart : ∀ z₀ : Q, ∃ (O : Set (Space n × ℝ)) (v : Space n × ℝ → ℝ),
      IsOpen O ∧ z₀.val ∈ O ∧ O ⊆ Q ∧ ContinuousOn v O ∧ v =ᵐ[volume.restrict O] u) :
    ∃ v : Space n × ℝ → ℝ, ContinuousOn v Q ∧ v =ᵐ[volume.restrict Q] u := by
  classical
  choose O w hO hcenter hsub hcont hw using hchart
  have hcover : Q ⊆ ⋃ j, O j := fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩, hcenter ⟨z,hz⟩⟩
  let v (z : Space n × ℝ) := if h : ∃ j, z ∈ O j then w h.choose z else u z
  have heq (j : Q) : EqOn v (w j) (O j) := by
    intro z hz
    let h : ∃ i, z ∈ O i := ⟨j,hz⟩
    rw [show v z = w h.choose z from dif_pos h]
    have hwi : w h.choose =ᵐ[volume.restrict (O h.choose ∩ O j)] u :=
      ae_mono (Measure.restrict_mono inter_subset_left le_rfl) (hw h.choose)
    have hwj : w j =ᵐ[volume.restrict (O h.choose ∩ O j)] u :=
      ae_mono (Measure.restrict_mono inter_subset_right le_rfl) (hw j)
    exact Measure.eqOn_open_of_ae_eq (hwi.trans hwj.symm)
      ((hO h.choose).inter (hO j)) ((hcont h.choose).mono inter_subset_left)
      ((hcont j).mono inter_subset_right) ⟨h.choose_spec, hz⟩
  refine ⟨v, continuousOn_of_locally_continuousOn ?_, ?_⟩
  · intro z hz
    let j : Q := ⟨z,hz⟩
    exact ⟨O j, hO j, hcenter j, ((hcont j).congr (heq j)).mono inter_subset_right⟩
  · obtain ⟨S, hSc, hScov⟩ := (HereditarilyLindelofSpace.isLindelof Q).elim_countable_subcover O hO hcover
    apply ae_mono (Measure.restrict_mono hScov le_rfl)
    apply (ae_eq_restrict_biUnion_iff O hSc v u).mpr
    intro j hj
    have hvw : v =ᵐ[volume.restrict (O j)] w j :=
      (ae_restrict_mem (hO j).measurableSet).mono fun _ hz => heq j hz
    exact hvw.trans (hw j)

set_option linter.unusedVariables false in
/-- The locally continuous receiver agrees with the prescribed path at each positive slice. -/
theorem _root_.PParabolic.Coefficient.Internal.receiver_positive_time_representative {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (hsing : p.val < 2) (ν Λ : ℝ) (L : ℝ) (hL : 4 < L) (D₀ : ReferenceDomain n) (hD₀ : D₀.carrier = euclideanBall (8*L)) (A : StructureOperator n) [IsPStructure p ν Λ A] (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (P : HPath D₀.carrier 0 6) (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D₀.carrier 0 6) u G 0 ∧ HasZeroLateralProfileOn p D₀.isOpen (Ioo 0 6) u G ∧ (∀ τ : ClosedTime 0 6, IsIdentifiedSlice u P τ)) (hbounded : ∃ M : ℝ, ∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀.carrier 0 6)), u z ∈ Icc 0 M) : ∃ v : Space n × ℝ → ℝ, PParabolic.Coefficient.IsParabolic p A (spaceTimeCylinder D₀.carrier 0 6) v ∧ v =ᵐ[(volume.restrict (spaceTimeCylinder D₀.carrier 0 6))] u ∧ ∀ (D : Set (Space n)), IsOpen D → IsCompact (closure D) → closure D ⊆ D₀.carrier → ∀ τ : ClosedTime (0 : ℝ) 6, τ.val ∈ Ioo (0 : ℝ) 6 → (fun x => v (x,τ.val)) =ᵐ[spatialMeasure D] (P τ : Space n → ℝ) := by
  let Q := spaceTimeCylinder D₀.carrier 0 6
  have hQ : IsOpen Q := D₀.isOpen.prod isOpen_Ioo
  obtain ⟨M, hM⟩ := hbounded
  obtain ⟨v, hvc, hvu⟩ := receiver_glue_charts
    (receiver_chart_continuity hn p hp hsing (ν := ν) (Λ := Λ) A hQ ⟨G, hu.1⟩ hM)
  have hraw := hu.1.1.rawEnergy
  have hvraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Q v G := by
    refine ⟨hraw.1.congr hvu.symm, hraw.2.1, ?_⟩
    intro D hD hc a b hab hfit
    have hsub : spaceTimeCylinder D a b ⊆ Q :=
      fun z hz => hfit ⟨subset_closure hz.1, Ioo_subset_Icc_self hz.2⟩
    have hAE : u =ᵐ[Equation.LocalEnergy.Weak.cylinderMeasure D a b] v := by
      rw [show Equation.LocalEnergy.Weak.cylinderMeasure D a b =
        volume.restrict (spaceTimeCylinder D a b) from Measure.prod_restrict D (Ioo a b)]
      exact ae_mono (Measure.restrict_mono hsub le_rfl) hvu.symm
    exact Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae
      (h := hraw.2.2 D hD hc a b hab hfit) hAE EventuallyEq.rfl
  have hvweak : PParabolic.Coefficient.IsWeakSolutionWith p A Q v G 0 := by
    refine ⟨PParabolic.Coefficient.WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hQ hvraw MemLp.zero, ?_⟩
    intro φ
    have he : weakIntegrand A v G φ.val =ᵐ[volume.restrict Q] weakIntegrand A u G φ.val := by
      filter_upwards [hvu] with z hz
      simp only [weakIntegrand, hz]
    rw [integral_congr_ae he]
    exact hu.1.2 φ
  refine ⟨v, ⟨hvc, G, hvweak⟩, hvu, ?_⟩
  intro D hD hc hfit τ hτ
  let a := τ.val / 2
  let b := (τ.val + 6) / 2
  have ha : 0 < a := half_pos hτ.1
  have hb : b < 6 := by dsimp [b]; linarith only [hτ.2]
  have hτa : a < τ.val := half_lt_self hτ.1
  have hτb : τ.val < b := by dsimp [b]; linarith only [hτ.2]
  have hab := hτa.trans hτb
  have hQ' : closure D ×ˢ Icc a b ⊆ Q :=
    prod_mono hfit (fun r hr => ⟨ha.trans_le hr.1, hr.2.trans_lt hb⟩)
  obtain ⟨R, hR⟩ :=
    PParabolic.Coefficient.Internal.continuous_slice_path_of_compact_closure hD hc (hvc.mono hQ')
  have hsub : D ⊆ D₀.carrier := subset_closure.trans hfit
  let P' := PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hsub P) ha.le hb.le
  have hP' (s : ClosedTime a b) : IsIdentifiedSlice u P' s := by
    let s' : ClosedTime 0 6 := ⟨s.val, ha.le.trans s.property.1, s.property.2.trans hb.le⟩
    have hs : (fun x => u (x,s.val)) =ᵐ[spatialMeasure D] (P s' : Space n → ℝ) :=
      ae_mono (Measure.restrict_mono hsub le_rfl) (hu.2.2 s')
    exact hs.trans (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hsub (P s')).symm
  have hAE : v =ᵐ[Equation.LocalEnergy.Weak.cylinderMeasure D a b] u := by
    rw [show Equation.LocalEnergy.Weak.cylinderMeasure D a b =
      volume.restrict (spaceTimeCylinder D a b) from Measure.prod_restrict D (Ioo a b)]
    exact ae_mono (Measure.restrict_mono
      ((Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hQ') le_rfl) hvu
  let : IsFiniteMeasure (spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr (hc.isBounded.subset subset_closure).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hsec := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr
    (FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hAE)
  have heq : R = P' := by
    apply FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hab
    filter_upwards [hsec] with s hs
    apply Lp.ext
    have hs' : (fun x => v (x,s.val)) =ᵐ[spatialMeasure D] fun x => u (x,s.val) := hs
    exact (hR (Time.toClosed s)).symm.trans (hs'.trans (hP' (Time.toClosed s)))
  let s : ClosedTime a b := ⟨τ.val,hτa.le,hτb.le⟩
  have hs : (fun x => v (x,τ.val)) =ᵐ[spatialMeasure D] (R s : Space n → ℝ) := hR s
  rw [heq] at hs
  exact hs.trans (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hsub (P τ))

set_option linter.unusedVariables false in
/-- A fixed upper bound on the positive-time receiver turns its mass floor
into a uniform strict superlevel density on every indicated slice. -/
theorem _root_.PParabolic.Coefficient.Internal.normalized_positive_measure_level {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (hsing : p.val < 2) (ν Λ : ℝ) (m₀ N₀ : ℝ) (hm₀ : 0 < m₀) (hN₀ : 0 < N₀) : ∃ S : ℝ, 0 < S ∧ let V := (volume (Metric.ball (0 : Space n) (4))).toReal; let k := N₀ / (2 * V); let α := N₀ / (4 * S * V); α ∈ Ioo 0 1 ∧ ∀ (L : ℝ) (hL : 4 < L) (D₀ : ReferenceDomain n) (hD₀ : D₀.carrier = euclideanBall (8*L)) (A : StructureOperator n) [IsPStructure p ν Λ A] (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (P : HPath D₀.carrier 0 6) (hu : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D₀.carrier 0 6) u G 0 ∧ HasZeroLateralProfileOn p D₀.isOpen (Ioo 0 6) u G ∧ (∀ τ : ClosedTime 0 6, IsIdentifiedSlice u P τ)) (hfit : closure (Metric.ball (0 : Space n) (8)) ⊆ D₀.carrier) (hc : ContinuousOn u (spaceTimeCylinder D₀.carrier 0 6)) (hpos : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D₀.carrier 0 6), 0 ≤ u z) (hlower : ∀ τ ∈ Ioo (0 : ℝ) 6, N₀ ≤ realSliceMass (Metric.ball (0 : Space n) (4)) u τ) (hupper : ∀ τ ∈ Ioo (0 : ℝ) 6, realSliceMass (D₀.carrier) u τ ≤ m₀), ∀ τ ∈ Icc (1/4 : ℝ) 5, (∀ x ∈ Metric.ball (0 : Space n) (4), u (x,τ) ≤ S) ∧ 2 * α * V ≤ (volume ((Metric.ball (0 : Space n) (4)) ∩ {x | k < u (x,τ)})).toReal ∧ α * V < (volume ((Metric.ball (0 : Space n) (4)) ∩ {x | k < u (x,τ)})).toReal := by
  obtain ⟨γ, hγ, hUpper⟩ := dgv_local_upper hn p hp hsing ν Λ
  let B (r : ℝ) := Metric.ball (0 : Space n) r
  let V := (volume (B 4)).toReal
  have hVfin : volume (B 4) < ⊤ := Metric.isBounded_ball.measure_lt_top
  have hV : 0 < V :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Space n) (show (0 : ℝ) < 4 by norm_num)).ne' hVfin.ne
  let lam := (n : ℝ) * (p.val - 2) + p.val
  have hlam : 0 < lam := by
    have hh := (div_lt_iff₀ (show 0 < (n : ℝ) + 1 by positivity)).1
      (hp.singular_threshold_and_energy hn p).1
    dsimp only [lam]
    linarith only [hh]
  let d : ℝ := 1 / 16
  let C := γ * d ^ (-(n : ℝ) / lam) * m₀ ^ (p.val / lam) +
    γ * (d / (4 : ℝ) ^ p.val) ^ (1 / (2 - p.val))
  let S := max (N₀ / V) C
  have hS : 0 < S := (div_pos hN₀ hV).trans_le (le_max_left _ _)
  let k := N₀ / (2 * V)
  let α := N₀ / (4 * S * V)
  have hα : 0 < α := div_pos hN₀ (by positivity)
  have hNV : N₀ ≤ S * V := (div_le_iff₀ hV).mp (le_max_left _ _)
  have hα₁ : α < 1 := (div_lt_one (by positivity)).mpr (by
    linarith only [hNV, hN₀, show 4 * S * V = 4 * (S * V) by ring])
  refine ⟨S, hS, ⟨hα, hα₁⟩, ?_⟩
  intro L hL D₀ hD₀ A inst u G P hu hfit hc hpos hlower hupper τ hτ
  let U := spaceTimeCylinder D₀.carrier 0 6
  have hU : IsOpen U := D₀.isOpen.prod isOpen_Ioo
  have hnonneg : ∀ z ∈ U, 0 ≤ u z := by
    have heq : u =ᵐ[volume.restrict U] fun z => max (u z) 0 :=
      hpos.mono (fun _ hz => (max_eq_left hz).symm)
    have h := Measure.eqOn_open_of_ae_eq heq hU hc (hc.sup continuousOn_const)
    exact fun z hz => (le_max_right (u z) 0).trans_eq (h hz).symm
  have hweak : PParabolic.Coefficient.IsWeakSolution p A U u := ⟨G, hu.1⟩
  have hpath : HasLocalL2Path U u := local_l2_path_of_identified P hu.2.2
  have htrunc := dgv_structural_truncations hn p hp hsing ν Λ A U u hweak hpos hpath
  let s := τ - d
  have hd : 0 < d := by norm_num [d]
  have hst : s < τ := sub_lt_self _ hd
  have hleft : 0 < 2 * s - τ := by dsimp [s, d]; linarith only [hτ.1]
  have hτ' : τ ∈ Ioo (0 : ℝ) 6 := ⟨by linarith only [hτ.1], by linarith only [hτ.2]⟩
  have hroom : (closure (B (2 * 4))) ×ˢ Icc (2 * s - τ) τ ⊆ U := by
    rw [show (2 : ℝ) * 4 = 8 by norm_num]
    exact prod_mono hfit (fun r hr => ⟨hleft.trans_le hr.1, hr.2.trans_lt hτ'.2⟩)
  have hB₈ : B 8 ⊆ D₀.carrier := subset_closure.trans hfit
  have hB₄ : B 4 ⊆ D₀.carrier := (Metric.ball_subset_ball (by norm_num)).trans hB₈
  have hi (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 6) :
      IntegrableOn (fun x => u (x,r)) D₀.carrier :=
    slice_integrable_of_path D₀.isBounded P hu.2.2 ⟨r, Ioo_subset_Icc_self hr⟩
  have hposSlice (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 6) :
      ∀ᵐ x ∂volume.restrict D₀.carrier, 0 ≤ u (x,r) :=
    (ae_restrict_iff' D₀.isOpen.measurableSet).mpr
      (ae_of_all _ (fun x hx => hnonneg (x,r) ⟨hx, hr⟩))
  let M := (realSliceMass (B 8) u) '' Ioo (2 * s - τ) τ
  have hwindow : Ioo (2 * s - τ) τ ⊆ Ioo (0 : ℝ) 6 :=
    fun r hr => ⟨hleft.trans hr.1, hr.2.trans hτ'.2⟩
  have hlo : ∀ a ∈ M, 0 ≤ a := by
    rintro _ ⟨r, hr, rfl⟩
    exact integral_nonneg_of_ae (ae_mono (Measure.restrict_mono hB₈ le_rfl)
      (hposSlice r (hwindow hr)))
  have hs : s ∈ Ioo (2 * s - τ) τ := ⟨by linarith only [hst], hst⟩
  have hMle : sInf M ≤ m₀ := calc
    sInf M ≤ realSliceMass (B 8) u s :=
      csInf_le ⟨0, hlo⟩ ⟨s, hs, rfl⟩
    _ ≤ realSliceMass D₀.carrier u s :=
      setIntegral_mono_set (hi s (hwindow hs)) (hposSlice s (hwindow hs))
        (ae_of_all _ (fun _ hx => hB₈ hx))
    _ ≤ m₀ := hupper s (hwindow hs)
  have hMnonneg : 0 ≤ sInf M := le_csInf ⟨_, ⟨s, hs, rfl⟩⟩ hlo
  have hconcentration : ∀ x ∈ B 4, u (x,τ) ≤ S := by
    intro x hx
    have hbound := hUpper A U u ⟨hc, hweak⟩ hnonneg hpath htrunc
      4 (by norm_num) 0 s τ hst hroom (x,τ) ⟨hx, right_mem_Icc.mpr hst.le⟩
    rw [show τ - s = d by dsimp [s]; ring, show (2 : ℝ) * 4 = 8 by norm_num] at hbound
    change u (x,τ) ≤ γ * d ^ (-(n : ℝ) / lam) * (sInf M) ^ (p.val / lam) +
      γ * (d / (4 : ℝ) ^ p.val) ^ (1 / (2 - p.val)) at hbound
    have hpower := Real.rpow_le_rpow hMnonneg hMle (div_pos p.pos hlam).le
    have hC : u (x,τ) ≤ C := hbound.trans (add_le_add
      (mul_le_mul_of_nonneg_left hpower (mul_nonneg hγ.le (Real.rpow_nonneg hd.le _))) le_rfl)
    exact hC.trans (le_max_right _ _)
  let E := B 4 ∩ {x | k < u (x,τ)}
  have hEsub : E ⊆ B 4 := inter_subset_left
  have hsection : ContinuousOn (fun x => u (x,τ)) (B 4) :=
    hc.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun x hx => ⟨hB₄ hx, hτ'⟩)
  have hE : MeasurableSet E := (hsection.isOpen_inter_preimage
    Metric.isOpen_ball (isOpen_Ioi (a := k))).measurableSet
  have hEc : MeasurableSet (B 4 \ E) := Metric.isOpen_ball.measurableSet.diff hE
  have hEi : volume E ≠ ⊤ := ((measure_mono hEsub).trans_lt hVfin).ne
  have hEci : volume (B 4 \ E) ≠ ⊤ := ((measure_mono sdiff_subset).trans_lt hVfin).ne
  have hi₄ := (hi τ hτ').mono_set hB₄
  have hlow :
      (∫ x in B 4 \ E, u (x,τ)) ≤ k * V := calc
    (∫ x in B 4 \ E, u (x,τ)) ≤ ∫ _ in B 4 \ E, k :=
      setIntegral_mono_on (hi₄.mono_set sdiff_subset) (integrableOn_const hEci) hEc
        (fun x hx => le_of_not_gt (fun hk => hx.2 ⟨hx.1, hk⟩))
    _ ≤ k * V := by
      rw [setIntegral_const, smul_eq_mul, mul_comm k V]
      exact mul_le_mul_of_nonneg_right (measureReal_mono sdiff_subset hVfin.ne)
        (div_nonneg hN₀.le (by positivity))
  have hhigh :
      (∫ x in E, u (x,τ)) ≤ S * (volume E).toReal := calc
    (∫ x in E, u (x,τ)) ≤ ∫ _ in E, S :=
      setIntegral_mono_on (hi₄.mono_set hEsub) (integrableOn_const hEi) hE
        (fun x hx => hconcentration x (hEsub hx))
    _ = S * (volume E).toReal := by rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
  have hmass : N₀ ≤ k * V + S * (volume E).toReal := by
    have hsplit := integral_inter_add_sdiff hE hi₄
    rw [inter_eq_right.mpr hEsub] at hsplit
    calc
      N₀ ≤ realSliceMass (B 4) u τ := hlower τ hτ'
      _ = (∫ x in E, u (x,τ)) + ∫ x in B 4 \ E, u (x,τ) := hsplit.symm
      _ ≤ S * (volume E).toReal + k * V := add_le_add hhigh hlow
      _ = k * V + S * (volume E).toReal := add_comm _ _
  have hkV : k * V = N₀ / 2 := by dsimp [k]; field_simp [hV.ne']
  have hαV : 2 * α * V = (N₀ / 2) / S := by dsimp [α]; field_simp [hS.ne', hV.ne']; ring
  have hdensity : 2 * α * V ≤ (volume E).toReal := by
    rw [hαV, div_le_iff₀ hS, mul_comm]
    linarith only [hmass, hkV]
  exact ⟨hconcentration, hdensity, (show α * V < 2 * α * V by
    linarith only [mul_pos hα hV, show 2 * α * V = 2 * (α * V) by ring]).trans_le hdensity⟩

set_option linter.unusedVariables false in
/-- For p < 2, the prescribed intrinsic clock puts the closed receiving windows inside the reference
cylinder. -/
theorem _root_.PParabolic.Coefficient.Internal.dgv_expansion_clock {n : ℕ} (p : Exponent) (hsing : p.val < 2) (k : ℝ) (hk : 0 < k) (L : ℝ) (hL : 4 < L) (D₀ : ReferenceDomain n) (hD₀ : D₀.carrier = euclideanBall (8*L)) (hfit : closure (Metric.ball (0 : Space n) (64)) ⊆ D₀.carrier) : let δ := min (1/2 : ℝ) ((4 * (4 : ℝ)^p.val * k^(2-p.val))^(-1/p.val)); let ℓ := k^(2-p.val) * (4*δ)^p.val; δ ∈ Ioo 0 1 ∧ ℓ ∈ Ioc 0 (1/4) ∧ ∀ τ ∈ Icc (5/4 : ℝ) 5, Icc (τ-ℓ) τ ⊆ Icc 1 5 ∧ ((Metric.ball (0 : Space n) (64)) ×ˢ Icc (τ-ℓ) τ) ⊆ spaceTimeCylinder D₀.carrier 0 6 := by
  let c := 4 * (4 : ℝ)^p.val * k^(2-p.val)
  let d := c^(-1/p.val)
  let δ := min (1/2 : ℝ) d
  let ℓ := k^(2-p.val) * (4*δ)^p.val
  change δ ∈ Ioo 0 1 ∧ ℓ ∈ Ioc 0 (1/4) ∧ ∀ τ ∈ Icc (5/4 : ℝ) 5,
    Icc (τ-ℓ) τ ⊆ Icc 1 5 ∧
      Metric.ball (0 : Space n) 64 ×ˢ Icc (τ-ℓ) τ ⊆ spaceTimeCylinder D₀.carrier 0 6
  have hkpow : 0 < k^(2-p.val) := Real.rpow_pos_of_pos hk _
  have hc : 0 < c := by dsimp only [c]; positivity
  have hd : 0 < d := Real.rpow_pos_of_pos hc _
  have hδ : 0 < δ := lt_min (by norm_num) hd
  have hδ₁ : δ < 1 := (min_le_left (1/2 : ℝ) d).trans_lt (by norm_num)
  have hdp : d^p.val = c⁻¹ := by
    dsimp only [d]
    rw [← Real.rpow_mul hc.le, div_mul_cancel₀ _ p.pos.ne', Real.rpow_neg_one]
  have hℓ : 0 < ℓ := mul_pos hkpow (Real.rpow_pos_of_pos (by positivity) _)
  have hℓ₄ : ℓ ≤ 1/4 := calc
    ℓ = k^(2-p.val) * ((4 : ℝ)^p.val * δ^p.val) := by
      dsimp only [ℓ]
      rw [Real.mul_rpow (by norm_num) hδ.le]
    _ ≤ k^(2-p.val) * ((4 : ℝ)^p.val * d^p.val) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hδ.le (min_le_right _ _) p.pos.le) (Real.rpow_nonneg (by norm_num) _))
        hkpow.le
    _ = 1/4 := by
      rw [hdp, ← mul_assoc, ← div_eq_mul_inv, div_eq_iff hc.ne']
      dsimp only [c]
      ring
  refine ⟨⟨hδ, hδ₁⟩, ⟨hℓ, hℓ₄⟩, ?_⟩
  intro τ hτ
  have htime : Icc (τ-ℓ) τ ⊆ Icc (1 : ℝ) 5 := by
    intro t ht
    exact ⟨(show 1 ≤ τ - ℓ by linarith only [hτ.1, hℓ₄]).trans ht.1, ht.2.trans hτ.2⟩
  exact ⟨htime, prod_mono (subset_closure.trans hfit)
    (htime.trans (Icc_subset_Ioo (by norm_num) (by norm_num)))⟩


private theorem receiver_cube_fit {n : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    closure (Metric.ball (0 : Space n) R) ⊆ {x | spatialLength x ≤ R * Real.sqrt n} := by
  intro x hx
  have hnorm : ‖x‖ ≤ R := by
    have hc : closure (Metric.ball (0 : Space n) R) ⊆ Metric.closedBall 0 R :=
      closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
    simpa only [Metric.mem_closedBall, dist_zero_right] using hc hx
  have hs : ∑ i : Fin n, x i ^ 2 ≤ (n : ℝ) * R ^ 2 := by
    calc
      _ ≤ ∑ _ : Fin n, R ^ 2 := Finset.sum_le_sum fun i _ => by
        have hi : |x i| ≤ R := (show |x i| ≤ ‖x‖ by
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i).trans hnorm
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hi 2
      _ = _ := by simp
  change Real.sqrt (∑ i : Fin n, x i ^ 2) ≤ _
  calc
    _ ≤ Real.sqrt ((n : ℝ) * R ^ 2) := Real.sqrt_le_sqrt hs
    _ = _ := by
      rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hR, mul_comm]

private theorem receiver_ae_range {n : ℕ} {D : Set (Space n)} {a b M : ℝ}
    {v : Space n × ℝ → ℝ}
    (hv : AEStronglyMeasurable v (volume.restrict (spaceTimeCylinder D a b)))
    (hs : ∀ τ ∈ Ioo a b, ∀ᵐ x ∂spatialMeasure D, v (x,τ) ∈ Icc 0 M) :
    ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D a b), v z ∈ Icc 0 M := by
  let μ := spatialMeasure D
  let σ : Measure ℝ := volume.restrict (Ioo a b)
  have hm : μ.prod σ = volume.restrict (spaceTimeCylinder D a b) :=
    Measure.prod_restrict D (Ioo a b)
  rw [← hm] at hv ⊢
  let f := hv.mk v
  have hf : Measurable f := hv.stronglyMeasurable_mk.measurable
  have hset : MeasurableSet {z | f z ∈ Icc 0 M} := hf measurableSet_Icc
  have hsec : ∀ᵐ τ ∂σ, ∀ᵐ x ∂μ, v (x,τ) = f (x,τ) :=
    FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hv.ae_eq_mk
  have hτ : ∀ᵐ τ ∂σ, τ ∈ Ioo a b := ae_restrict_mem measurableSet_Ioo
  have hbound : ∀ᵐ z ∂μ.prod σ, f z ∈ Icc 0 M := by
    refine (Measure.ae_prod_iff_ae_ae hset).2 ((Measure.ae_ae_comm hset).2 ?_)
    filter_upwards [hsec, hτ] with τ he hmem
    filter_upwards [he, hs τ hmem] with x hx hrange
    exact hx ▸ hrange
  filter_upwards [hv.ae_eq_mk, hbound] with z hz h
  exact hz.symm ▸ h

/-- Extend the continuous interior representative by the given endpoint values. -/
private theorem receiver_closed_path_representative {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (hsing : p.val < 2) (ν Λ L : ℝ) (hL : 4 < L)
    (D : ReferenceDomain n) (hD : D.carrier = euclideanBall (8*L))
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (P : HPath D.carrier 0 6)
    (hw : PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D.carrier 0 6) v G)
    (hzero : HasZeroLateralProfileOn p D.isOpen (Ioo 0 6) v G)
    (hP : ∀ t : ClosedTime 0 6, IsIdentifiedSlice v P t)
    (hbound : ∃ M : ℝ, ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D.carrier 0 6),
      v z ∈ Icc 0 M) :
    ∃ w : Space n × ℝ → ℝ,
      PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D.carrier 0 6) w G ∧
      HasZeroLateralProfileOn p D.isOpen (Ioo 0 6) w G ∧
      (∀ t : ClosedTime 0 6, IsIdentifiedSlice w P t) ∧
      ContinuousOn w (spaceTimeCylinder D.carrier 0 6) ∧
      w =ᵐ[volume.restrict (spaceTimeCylinder D.carrier 0 6)] v := by
  let Q := spaceTimeCylinder D.carrier 0 6
  have hQ : IsOpen Q := D.isOpen.prod isOpen_Ioo
  obtain ⟨v', hv', hv'e, hv'P⟩ :=
    receiver_positive_time_representative hn p hp hsing ν Λ L hL D hD A v G P
      ⟨hw, hzero, hP⟩ hbound
  let w (z : Space n × ℝ) := if z.2 ∈ Ioo (0 : ℝ) 6 then v' z else v z
  have he : EqOn w v' Q := fun z hz => if_pos hz.2
  have hwe : w =ᵐ[volume.restrict Q] v' :=
    (ae_restrict_iff' hQ.measurableSet).mpr (ae_of_all _ he)
  have hwae : w =ᵐ[volume.restrict Q] v := hwe.trans hv'e
  have hPw (t : ClosedTime 0 6) : IsIdentifiedSlice w P t := by
    by_cases ht : t.val ∈ Ioo (0 : ℝ) 6
    · let E (r : {r : ℚ // (r : ℝ) < 8 * L}) : Set (Space n) :=
        euclideanBall (r.val : ℝ)
      have hcover : D.carrier = ⋃ r, E r := by
        rw [hD]
        ext x
        constructor
        · intro hx
          obtain ⟨r, hrx, hrL⟩ := exists_rat_btwn (show spatialLength x < 8*L from hx)
          exact mem_iUnion.mpr ⟨⟨r, hrL⟩, hrx⟩
        · intro hx
          obtain ⟨r, hr⟩ := mem_iUnion.mp hx
          exact (show spatialLength x < (r.val : ℝ) from hr).trans r.property
      let f : Space n → ℝ := P t
      change ∀ᵐ x ∂volume.restrict D.carrier, w (x,t.val) = f x
      rw [hcover, ae_restrict_iUnion_iff]
      intro r
      have hfit : closure (E r) ⊆ D.carrier := by
        intro x hx
        have hc : closure (E r) ⊆ {y | spatialLength y ≤ (r.val : ℝ)} :=
          closure_minimal (fun y hy => (show spatialLength y < (r.val : ℝ) from hy).le)
            (isClosed_le Analysis.continuous_spatialLength continuous_const)
        rw [hD]
        exact (hc hx).trans_lt r.property
      have h := hv'P (E r) (Analysis.isOpen_euclideanBall _)
        (Analysis.isBounded_euclideanBall _).isCompact_closure hfit t ht
      filter_upwards [h] with x hx
      change (if t.val ∈ Ioo (0 : ℝ) 6 then v' (x,t.val) else v (x,t.val)) = f x
      rw [if_pos ht]
      exact hx
    · simpa only [IsIdentifiedSlice, w, if_neg ht] using hP t
  have hr := hw.1.rawEnergy
  have hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Q w G := by
    refine ⟨hr.1.congr hwae.symm, hr.2.1, ?_⟩
    intro E hE hc a b hab hfit
    have hsub : spaceTimeCylinder E a b ⊆ Q :=
      fun z hz => hfit ⟨subset_closure hz.1, Ioo_subset_Icc_self hz.2⟩
    have hAE : v =ᵐ[Equation.LocalEnergy.Weak.cylinderMeasure E a b] w := by
      rw [show Equation.LocalEnergy.Weak.cylinderMeasure E a b = volume.restrict (spaceTimeCylinder E a b)
        from Measure.prod_restrict E (Ioo a b)]
      exact ae_mono (Measure.restrict_mono hsub le_rfl) hwae.symm
    exact Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae
      (h := hr.2.2 E hE hc a b hab hfit) hAE EventuallyEq.rfl
  have hw' : PParabolic.Coefficient.IsWeakSolutionWith p A Q w G := by
    refine ⟨WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hQ hraw MemLp.zero, ?_⟩
    intro φ
    have h := hwae.mono (fun z hz => show weakIntegrand A w G φ.val z =
        weakIntegrand A v G φ.val z by simp only [weakIntegrand, hz])
    rw [integral_congr_ae h]
    exact hw.2 φ
  refine ⟨w, hw', ?_, hPw, hv'.1.congr he, hwae⟩
  obtain ⟨W, hW, hrep⟩ := hzero
  refine ⟨W, hW, ?_⟩
  have hsec : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 6),
      ∀ᵐ x ∂spatialMeasure D.carrier, w (x,t) = v (x,t) := by
    have hm : (spatialMeasure D.carrier).prod (volume.restrict (Ioo (0 : ℝ) 6)) =
        volume.restrict Q := Measure.prod_restrict _ _
    rw [← hm] at hwae
    exact FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hwae
  filter_upwards [hrep, hsec] with t ht ht'
  exact ⟨ht.1.trans (EventuallyEq.symm ht'), ht.2⟩

private theorem receiver_normalized {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (hsing : p.val < 2) (ν Λ : ℝ) :
    let L := 9 * Real.sqrt (n : ℝ)
    let D := euclideanBall (n := n) (8*L)
    let Q := spaceTimeCylinder D 0 6
    4 < L ∧ ∃ (m₀ c₁ : ℝ), 0 < m₀ ∧ 0 < c₁ ∧
    ∀ (A : StructureOperator n) [IsPStructure p ν Λ A]
      (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (P : HPath D 0 6)
      (v₀ : Space n → ℝ) (M : ℝ),
      PParabolic.Coefficient.IsWeakSolutionWith p A Q u G →
      HasZeroLateralProfileOn p (Analysis.isOpen_euclideanBall (n := n) (8*L)) (Ioo 0 6) u G →
      (∀ t : ClosedTime 0 6, IsIdentifiedSlice u P t) →
      (fun x => u (x,0)) =ᵐ[spatialMeasure D] v₀ →
      (∀ᵐ x ∂spatialMeasure D, v₀ x ∈ Icc 0 M) →
      (∀ᵐ x ∂(spatialMeasure D).restrict ((euclideanBall (n := n) 2)ᶜ), v₀ x = 0) →
      m₀ ≤ (∫ x in D, v₀ x) → ContinuousOn u Q →
      ∀ z ∈ euclideanBall (n := n) 2 ×ˢ Icc (5/4 : ℝ) 5, 2*c₁ ≤ u z := by
  intro L D Q
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt : 1 ≤ Real.sqrt (n : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by linarith)
  have hL : 4 < L := by dsimp only [L]; linarith
  let D₀ := ReferenceDomain.ofBall (n := n) (8*L) (by linarith)
  have hD₀ : D₀.carrier = D := rfl
  have hfit₆₄ : closure (Metric.ball (0 : Space n) 64) ⊆ D := fun x hx => by
    have h := receiver_cube_fit (show (0 : ℝ) ≤ 64 by norm_num) hx
    change spatialLength x ≤ 64 * Real.sqrt n at h
    change spatialLength x < 8 * L
    exact h.trans_lt (by dsimp only [L]; linarith)
  have hfit (R : ℝ) (hR : R ≤ 64) : closure (Metric.ball (0 : Space n) R) ⊆ D :=
    (closure_mono (Metric.ball_subset_ball hR)).trans hfit₆₄
  have h06 : (0 : ℝ) < 6 := by norm_num
  have hQ : IsOpen Q := D₀.isOpen.prod isOpen_Ioo
  obtain ⟨γH, hγH, hfloor⟩ := normalized_integral_mass_floor hn p hp hsing ν Λ
  let lam := (n : ℝ) * (p.val - 2) + p.val
  let m₀ := 1 + 2 * γH * (6 / (2 : ℝ)^lam) ^ (1 / (2 - p.val))
  let N₀ := m₀ / (2 * γH)
  have hm₀ : 0 < m₀ := by dsimp only [m₀]; positivity
  have hN₀ : 0 < N₀ := by dsimp only [N₀]; positivity
  obtain ⟨S, hS, hα, hlevel⟩ := normalized_positive_measure_level hn p hp hsing ν Λ m₀ N₀ hm₀ hN₀
  let V := (volume (Metric.ball (0 : Space n) 4)).toReal
  let k := N₀ / (2 * V)
  let α := N₀ / (4 * S * V)
  have hV : 0 < V := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : Space n) (show (0 : ℝ) < 4 by norm_num)).ne'
    Metric.isBounded_ball.measure_lt_top.ne
  have hk : 0 < k := div_pos hN₀ (by positivity)
  obtain ⟨hδ, hℓ, hclock⟩ := dgv_expansion_clock p hsing k hk L hL D₀ hD₀ hfit₆₄
  let δ := min (1/2 : ℝ) ((4 * (4 : ℝ)^p.val * k^(2-p.val))^(-1/p.val))
  let ℓ := k^(2-p.val) * (4*δ)^p.val
  obtain ⟨η, hη, hexpand⟩ := dgv_expansion_of_positivity hn p hp hsing ν Λ α δ hα hδ
  let c₁ := η * k / 2
  refine ⟨hL, m₀, c₁, hm₀, half_pos (mul_pos hη.1 hk), ?_⟩
  intro A inst u G P v₀ M hu hu₀ huP hbot hM hsupp hmass hc
  let m := ∫ x in D, v₀ x
  let d := fun x => (m₀ / m) * v₀ x
  obtain ⟨hdmass, hdorder, hdsupp, _, v, _, Gv, _, Pv, _, _, _, _,
      hv, hv₀, hvP, hvbot, _, hvl1, hbounds⟩ :=
    fixed_normalized_initial_mass hn p hp hsing ν Λ m₀ hm₀ L hL D₀ hD₀ A v₀ M hM hsupp hmass
  have hinit : ∀ᵐ x ∂spatialMeasure D, Pv (initialTime h06) x ≤ P (initialTime h06) x := by
    have he₁ := (hvP (initialTime h06)).symm.trans hvbot
    have he₂ := (huP (initialTime h06)).symm.trans hbot
    filter_upwards [he₁, he₂, hdorder] with x hx₁ hx₂ hx
    rw [hx₁, hx₂]
    exact hx.2
  have hvle := zero_lateral_order hn p hp (ν := ν) (Λ := Λ) A
    D₀.isOpen D₀.isBounded h06 hv hu hv₀ hu₀ Pv P hvP huP hinit
  have hvrange : ∀ᵐ z ∂volume.restrict Q, v z ∈ Icc 0 (m₀ / m * M) :=
    receiver_ae_range hv.1.rawEnergy.1 (fun t ht =>
      (hbounds t (Ioo_subset_Icc_self ht)).mono fun _ hz => hz.1)
  have hvpos := hvrange.mono (fun _ hz => hz.1)
  have hdm : ∀ᵐ x ∂spatialMeasure D, d x ∈ Icc 0 (m₀ / m * M) := by
    have hscale : 0 ≤ m₀ / m := div_nonneg hm₀.le (hm₀.le.trans hmass)
    filter_upwards [hM] with x hx
    exact ⟨mul_nonneg hscale hx.1, mul_le_mul_of_nonneg_left hx.2 hscale⟩
  have hvfloor := hfloor L hL D₀ hD₀ A v Gv Pv ⟨hv, hv₀, hvP⟩ d
    (m₀ / m * M) hdm hvbot hdsupp (hfit 4 (by norm_num)) hvpos hvl1 hdmass
  have hvbotmass : realSliceMass D v 0 = m₀ := (integral_congr_ae hvbot).trans hdmass
  have hvupper := normalized_mass_upper hn p hp hsing ν Λ m₀ hm₀ L hL D₀ hD₀ A v Gv Pv
    ⟨hv, hv₀, hvP⟩ hvpos hvbotmass
  obtain ⟨w, hw, hw₀, hwP, hwc, hwe⟩ := receiver_closed_path_representative hn p hp hsing
    ν Λ L hL D₀ hD₀ A v Gv Pv hv hv₀ hvP ⟨_, hvrange⟩
  have hwpos : ∀ᵐ z ∂volume.restrict Q, 0 ≤ w z := by
    filter_upwards [hwe, hvpos] with z he hz
    exact he.symm ▸ hz
  have hnonneg : ∀ z ∈ Q, 0 ≤ w z := by
    have heq : w =ᵐ[volume.restrict Q] fun z => max (w z) 0 :=
      hwpos.mono (fun _ hz => (max_eq_left hz).symm)
    have h := Measure.eqOn_open_of_ae_eq heq hQ hwc (hwc.sup continuousOn_const)
    exact fun z hz => (le_max_right (w z) 0).trans_eq (h hz).symm
  have hslice (t : ClosedTime 0 6) :
      (fun x => w (x,t.val)) =ᵐ[spatialMeasure D] fun x => v (x,t.val) :=
    (hwP t).trans (EventuallyEq.symm (hvP t))
  have hwfloor t (ht : t ∈ Ioo (0 : ℝ) 6) : N₀ ≤ realSliceMass (Metric.ball 0 4) w t := by
    have he := ae_mono (Measure.restrict_mono (subset_closure.trans (hfit 4 (by norm_num))) le_rfl)
      (hslice ⟨t, Ioo_subset_Icc_self ht⟩)
    exact (hvfloor t ht).trans_eq (integral_congr_ae he).symm
  have hwupper t (ht : t ∈ Ioo (0 : ℝ) 6) : realSliceMass D w t ≤ m₀ := by
    exact (integral_congr_ae (hslice ⟨t, Ioo_subset_Icc_self ht⟩)).trans_le
      (hvupper t ⟨ht.1, ht.2.le⟩)
  have hdonor := hlevel L hL D₀ hD₀ A w Gv Pv ⟨hw, hw₀, hwP⟩
    (hfit 8 (by norm_num)) hwc hwpos hwfloor hwupper
  have hpath : HasLocalL2Path Q w := local_l2_path_of_identified Pv hwP
  have htrunc := dgv_structural_truncations hn p hp hsing ν Λ A Q w ⟨Gv, hw⟩ hwpos hpath
  intro z hz
  have hτ : z.2 ∈ Ioo (0 : ℝ) 6 := ⟨by linarith only [hz.2.1], by linarith only [hz.2.2]⟩
  have hx : z.1 ∈ Metric.ball (0 : Space n) 8 := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (FunctionSpaces.norm_le_spatialLength z.1).trans_lt
      ((show spatialLength z.1 < 2 from hz.1).trans (by norm_num))
  have hzD : z.1 ∈ D := hfit 8 (by norm_num) (subset_closure hx)
  obtain ⟨hwindow, _⟩ := hclock z.2 hz.2
  have hroom : closure (Metric.ball (0 : Space n) (16*(4:ℝ))) ×ˢ Icc (z.2-ℓ) z.2 ⊆ Q :=
    prod_mono (by norm_num; exact hfit₆₄)
      (hwindow.trans (Icc_subset_Ioo (by norm_num) (by norm_num)))
  have hlate : z.2 ∈ Ioc (z.2-(2 : ℝ)^(-p.val)*ℓ) z.2 :=
    ⟨sub_lt_self _ (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hℓ.1), le_rfl⟩
  have hwlow := hexpand A Q w ⟨hwc, Gv, hw⟩ hnonneg hpath htrunc k 4 hk (by norm_num) 0 z.2
    (by simpa only [mul_comm δ 4] using hroom)
    (fun t ht => (hdonor t (Icc_subset_Icc_left (by norm_num)
      (hwindow (by simpa only [mul_comm δ 4] using ht)))).2.2)
    z ⟨by norm_num at hx ⊢; exact hx, by simpa only [mul_comm δ 4] using hlate⟩
  let t : ClosedTime 0 6 := ⟨z.2, Ioo_subset_Icc_self hτ⟩
  have horder : ∀ᵐ x ∂spatialMeasure D, w (x,z.2) ≤ u (x,z.2) := by
    filter_upwards [hslice t, hvle t] with x he hle
    exact he.trans_le hle
  have hsec (f : Space n × ℝ → ℝ) (hf : ContinuousOn f Q) :
      ContinuousOn (fun x => f (x,z.2)) D :=
    hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx,hτ⟩)
  have hmin : (fun x => min (w (x,z.2)) (u (x,z.2))) =ᵐ[spatialMeasure D]
      fun x => w (x,z.2) := horder.mono (fun _ h => min_eq_left h)
  have hpt := Measure.eqOn_open_of_ae_eq hmin D₀.isOpen
    ((hsec w hwc).inf (hsec u hc)) (hsec w hwc) hzD
  have hle : w z ≤ u z := by
    change min (w z) (u z) = w z at hpt
    exact hpt.symm ▸ min_le_right _ _
  calc
    2 * c₁ = η * k := by dsimp only [c₁]; ring
    _ ≤ w z := hwlow
    _ ≤ u z := hle

open _root_.PParabolic.Equation.LocalEnergy.Scaling (affineSpace affineTime scaledGradient)
open _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling
  (affineSpace_preimage_ball affineTime_preimage_Ioo integral_affineSpace scaledValue)

-- Centered Euclidean balls transform by their literal radii.
private theorem receiver_ball_preimage {n : ℕ} {r : ℝ} (hr : 0 < r) (R : ℝ) :
    affineSpace (0 : Space n) r ⁻¹' euclideanBall (R*r) = euclideanBall R := by
  simpa only [FunctionSpaces.Internal.quantitativePhysicalBall_zero, mul_comm r R] using
    affineSpace_preimage_ball (0 : Space n) hr R

set_option linter.unusedVariables false in
/-- The structural singular receiver on the full physical receiving band. -/
theorem _root_.PParabolic.Coefficient.Internal.structural_dgv_receiver {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (hsing : p.val < 2) (ν Λ : ℝ) : ∃ (L m₀ c₁ : ℝ), L = 9 * Real.sqrt n ∧ 4 < L ∧ 0 < m₀ ∧ 0 < c₁ ∧ ∀ (A : StructureOperator n) [IsPStructure p ν Λ A] (r q t₀ : ℝ) (hr : 0 < r) (hq : 0 < q) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n), let s := q ^ (2 - p.val) * r ^ p.val; let T := t₀ + 6*s; let B := euclideanBall (n := n) (8*L*r); let Q := spaceTimeCylinder B t₀ T; ∀ (hB : IsOpen B) (P : HPath B t₀ T) (v₀ : Space n → ℝ), PParabolic.Coefficient.IsWeakSolutionWith p A Q u G → HasZeroLateralProfileOn p hB (Ioo t₀ T) u G → (∀ τ : ClosedTime t₀ T, IsIdentifiedSlice u P τ) → (fun x => u (x,t₀)) =ᵐ[spatialMeasure B] v₀ → (∃ M : ℝ, ∀ᵐ x ∂spatialMeasure B, v₀ x ∈ Icc 0 M) → (∀ᵐ x ∂(spatialMeasure B).restrict ((euclideanBall (n := n) (2*r))ᶜ), v₀ x = 0) → m₀*q*r^n ≤ (∫ x in B, v₀ x) → ContinuousOn u Q → ∀ z ∈ euclideanBall (n := n) (2*r) ×ˢ Icc (t₀+5*s/4) (t₀+5*s), 2*c₁*q ≤ u z := by
  obtain ⟨hL, m₀, c₁, hm₀, hc₁, hnormalized⟩ := receiver_normalized hn p hp hsing ν Λ
  let L := 9 * Real.sqrt (n : ℝ)
  let D := euclideanBall (n := n) (8*L)
  refine ⟨L, m₀, c₁, rfl, hL, hm₀, hc₁, ?_⟩
  intro A inst r q t₀ hr hq u G s T B Q hB P v₀ hu hu₀ hP hbot hbounds hsupp hmass hc
  obtain ⟨M, hM⟩ := hbounds
  have hs : 0 < s := mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _)
  let z₀ : Space n × ℝ := (0,t₀)
  let X := affineSpace (0 : Space n) r
  let e := affineSpaceTimeHomeomorph (0 : Space n) t₀ hr hs
  let U := spaceTimeCylinder D 0 6
  let w := scaledValue (0 : Space n) t₀ r s q u
  let H := scaledGradient (0 : Space n) t₀ r s q G
  let A' := rescaledOperator p A z₀ r q hr hq
  let d : Space n → ℝ := fun x => q⁻¹ * v₀ (X x)
  let : IsPStructure p ν Λ A' := isPStructure_rescaledOperator p ν Λ A z₀ r q hr hq
  have hxD : X ⁻¹' B = D := receiver_ball_preimage hr (8*L)
  have hx₂ : X ⁻¹' euclideanBall (2*r) = euclideanBall 2 := receiver_ball_preimage hr 2
  have ha : t₀ + s * 0 = t₀ := by ring
  have hb : t₀ + s * 6 = T := by dsimp only [T]; ring
  have ht : affineTime t₀ s ⁻¹' Ioo t₀ T = Ioo (0 : ℝ) 6 := by
    simpa only [ha, hb] using affineTime_preimage_Ioo t₀ hs 0 6
  have he : e ⁻¹' Q = U := by
    change (X ⁻¹' B) ×ˢ (affineTime t₀ s ⁻¹' Ioo t₀ T) = _
    rw [hxD, ht]
    rfl
  have hw : PParabolic.Coefficient.IsWeakSolutionWith p A' U w H := by
    have hex := (isWeakSolutionWith_rescaled_iff (p := p) (A := A) (ν := ν) (Λ := Λ)
      (U := Q) (u := u) (G := G) (f := 0) z₀ hr hq).2 hu
    change PParabolic.Coefficient.IsWeakSolutionWith p A' (e ⁻¹' Q) w H
      (positiveAffineSource z₀ r q s 0 hr hq hs) at hex
    have hsrc : positiveAffineSource z₀ r q s 0 hr hq hs = 0 := by
      funext z
      simp [positiveAffineSource, affineSource]
    rwa [he, hsrc] at hex
  have hw₀ : HasZeroLateralProfileOn p (Analysis.isOpen_euclideanBall (8*L)) (Ioo 0 6) w H := by
    have h : ∃ ho : IsOpen (X ⁻¹' B),
        HasZeroLateralProfileOn p ho (affineTime t₀ s ⁻¹' Ioo t₀ T) w H :=
      ⟨_, HasZeroLateralProfileOn.affine hn z₀ hr hq hs hB
        (Analysis.isBounded_euclideanBall (8*L*r)) hu₀⟩
    rw [hxD, ht] at h
    exact h.choose_spec
  have hwP : ∃ P' : HPath D 0 6, ∀ t : ClosedTime 0 6, IsIdentifiedSlice w P' t := by
    have hpath : ∃ R : HPath B (t₀+s*0) (t₀+s*6),
        ∀ t : ClosedTime (t₀+s*0) (t₀+s*6), IsIdentifiedSlice u R t := by
      rw [ha, hb]
      exact ⟨P, hP⟩
    obtain ⟨R, hR⟩ := hpath
    have hpull : ∃ R' : HPath (X ⁻¹' B) 0 6,
        ∀ t : ClosedTime 0 6, IsIdentifiedSlice w R' t :=
      ⟨positiveAffinePath z₀ hr hs q hq R, fun t =>
        (isIdentifiedSlice_affine_iff z₀ hr hq hs R t).2 (hR _)⟩
    rwa [hxD] at hpull
  obtain ⟨P', hP'⟩ := hwP
  have hwbot : (fun x => w (x,0)) =ᵐ[spatialMeasure D] d := by
    rw [← hxD]
    have h := (ae_affine_slice_iff z₀ hr B (fun x => u (x,t₀) = v₀ x)).2 hbot
    filter_upwards [h] with x hx
    change q⁻¹ * u (X x,t₀+s*0) = q⁻¹ * v₀ (X x)
    rw [ha, hx]
  have hdbounds : ∀ᵐ x ∂spatialMeasure D, d x ∈ Icc 0 (q⁻¹ * M) := by
    rw [← hxD]
    have h := (ae_affine_slice_iff z₀ hr B (fun x => v₀ x ∈ Icc 0 M)).2 hM
    filter_upwards [h] with x hx
    exact ⟨mul_nonneg (inv_nonneg.mpr hq.le) hx.1,
      mul_le_mul_of_nonneg_left hx.2 (inv_nonneg.mpr hq.le)⟩
  have hdsupp : ∀ᵐ x ∂(spatialMeasure D).restrict ((euclideanBall (n := n) 2)ᶜ), d x = 0 := by
    have hm₂ := (Analysis.isOpen_euclideanBall (n := n) 2).measurableSet.compl
    have hm₂' := (Analysis.isOpen_euclideanBall (n := n) (2*r)).measurableSet.compl
    change ∀ᵐ x ∂(volume.restrict D).restrict ((euclideanBall (n := n) 2)ᶜ), d x = 0
    rw [Measure.restrict_restrict hm₂, ← hxD, ← hx₂, ← preimage_compl, ← preimage_inter]
    change ∀ᵐ x ∂(volume.restrict B).restrict ((euclideanBall (n := n) (2*r))ᶜ), v₀ x = 0 at hsupp
    rw [Measure.restrict_restrict hm₂'] at hsupp
    have h := (ae_affine_slice_iff z₀ hr ((euclideanBall (n := n) (2*r))ᶜ ∩ B)
      (fun x => v₀ x = 0)).2 hsupp
    filter_upwards [h] with x hx
    change q⁻¹ * v₀ (X x) = 0
    rw [hx, mul_zero]
  have hdmass : m₀ ≤ ∫ x in D, d x := by
    have hrn : 0 < r^n := pow_pos hr _
    rw [← hxD]
    change m₀ ≤ ∫ x in X ⁻¹' B, q⁻¹ * v₀ (X x)
    rw [integral_const_mul, integral_affineSpace (0 : Space n) hr B v₀]
    calc
      m₀ = q⁻¹ * ((r^n)⁻¹ * (m₀*q*r^n)) := by field_simp [hq.ne', hrn.ne']
      _ ≤ q⁻¹ * ((r^n)⁻¹ * ∫ x in B, v₀ x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass (inv_nonneg.mpr hrn.le))
          (inv_nonneg.mpr hq.le)
  have hwc : ContinuousOn w U := by
    change ContinuousOn (fun z => q⁻¹ * u (e z)) U
    exact continuousOn_const.mul
      (hc.comp e.continuous.continuousOn (fun x hx => show x ∈ e ⁻¹' Q from he.symm ▸ hx))
  have hlower := hnormalized A' w H P' d (q⁻¹*M) hw hw₀ hP' hwbot hdbounds hdsupp hdmass hwc
  intro z hz
  let y : Space n × ℝ := (r⁻¹ • z.1, (z.2 - t₀) / s)
  have hyx : X y.1 = z.1 := by
    change (0 : Space n) + r • (r⁻¹ • z.1) = z.1
    rw [zero_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hyt : t₀ + s * y.2 = z.2 := by
    change t₀ + s * ((z.2 - t₀) / s) = z.2
    rw [mul_div_left_comm, div_self hs.ne', mul_one, add_sub_cancel]
  have hy₂ : y.1 ∈ euclideanBall (n := n) 2 := by
    rw [← hx₂]
    change X y.1 ∈ euclideanBall (2*r)
    exact hyx.symm ▸ hz.1
  have hyt' : y.2 ∈ Icc (5/4 : ℝ) 5 := by
    have hzl : t₀ + 5*s/4 ≤ z.2 := hz.2.1
    have hzu : z.2 ≤ t₀ + 5*s := hz.2.2
    constructor
    · exact (le_div_iff₀ hs).2 (by linarith only [hzl])
    · exact (div_le_iff₀ hs).2 (by linarith only [hzu])
  have hl := hlower y ⟨hy₂, hyt'⟩
  change 2*c₁ ≤ q⁻¹ * u (X y.1,t₀+s*y.2) at hl
  rw [hyx, hyt, ← div_eq_inv_mul] at hl
  exact (le_div_iff₀ hq).1 hl

set_option linter.unusedVariables false in
/-- The structural singular receiver contains the closed receiving window for every donor time. -/
theorem _root_.PParabolic.Coefficient.Internal.singular_uniform_receiving_fit {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p) (hsing : p.val < 2) : ∃ (L η : ℝ), L = 9 * Real.sqrt n ∧ 4 < L ∧ 0 < η ∧ η < 1/4 ∧ closure (Metric.ball (0 : Space n) (64)) ⊆ euclideanBall (n := n) (8*L) ∧ ∀ (r s : ℝ), 0 < r → 0 < s → ∀ t_d ∈ Icc (-9*s/2) (-3*s/2), Icc (-η*s-t_d) (η*s-t_d) ⊆ Icc (5*s/4) (5*s) ∧ closure (euclideanBall (n := n) r) ⊆ euclideanBall (n := n) (2*r) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt : 1 ≤ Real.sqrt (n : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by linarith only [hnR])
  refine ⟨9 * Real.sqrt n, 1/8, rfl, by linarith only [hsqrt],
    by norm_num, by norm_num, ?_, ?_⟩
  · intro x hx
    have hxlen : spatialLength x ≤ 64 * Real.sqrt n :=
      receiver_cube_fit (by norm_num) hx
    change spatialLength x < 8 * (9 * Real.sqrt (n : ℝ))
    linarith only [hxlen, hsqrt]
  · intro r s hr hs t_d hd
    refine ⟨?_, ?_⟩
    · intro t ht
      exact ⟨by linarith only [ht.1, hd.2, hs], by linarith only [ht.2, hd.1, hs]⟩
    · have hclosed : closure (euclideanBall (n := n) r) ⊆
          {x : Space n | spatialLength x ≤ r} :=
        closure_minimal (fun x hx => (show spatialLength x < r from hx).le)
          (isClosed_le Analysis.continuous_spatialLength continuous_const)
      intro x hx
      have hxlen : spatialLength x ≤ r := hclosed hx
      change spatialLength x < 2 * r
      exact hxlen.trans_lt (by linarith only [hr])

end PParabolic.Coefficient.Internal
