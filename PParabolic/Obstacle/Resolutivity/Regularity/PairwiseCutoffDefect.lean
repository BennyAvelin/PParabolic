/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.LocallyUniformLimit
public import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
public import PParabolic.Regularity.LocalEnergy.Weak.BoundedDifferenceSource
public import PParabolic.Equation.Weak.RawOpen
import PParabolic.Equation.Weak.TruncatedEnergySteps
public import PParabolic.Existence.Resolutivity.Flux.HolderAndDegenerate
public import PParabolic.Equation.Operator.Flux.Singular
public import PParabolic.Regularity.Resolutivity.Flux.WeightedHolder
public import PParabolic.Obstacle.Shifted.StrongShiftedFluxConvergence
public import PParabolic.Analysis.LpSections
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceDensity
import PParabolic.Regularity.Resolutivity.Argument.MollifierLimit
import PParabolic.Analysis.SmoothApproximation.SpatialSectionsNorm
public import PParabolic.FunctionSpaces.Sobolev.CompactSobolevZeroTrace
import PParabolic.Regularity.Continuity.Argument.CompactExhaustion
import Mathlib.Tactic
public import PParabolic.Comparison.DifferenceEnergy.PowerCalculus
import PParabolic.Regularity.Analysis.SmoothApproximation.MixedCompact
import PParabolic.Regularity.Analysis.SmoothApproximation.FiniteSelectionProducer
import PParabolic.Regularity.Analysis.SmoothApproximation.TimeDerivativeConvolution
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity

public section
noncomputable section
open Set MeasureTheory Filter Topology ContinuousLinearMap
open Classical
open scoped ENNReal Topology Convolution
open Wiener.LocalEnergy.Weak

namespace Wiener.Resolutivity

private theorem uniform_bound_of_uniform_cauchy
    {α : Type*} [TopologicalSpace α] {K : Set α} (hK : IsCompact K)
    (u : ℕ → α → ℝ) (hu : ∀ j, ContinuousOn (u j) K)
    (hCauchy : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ i ≥ J, ∀ j ≥ J,
      ∀ x ∈ K, |u i x-u j x| < ε) :
    ∃ M : ℝ, ∀ j x, x ∈ K → |u j x| ≤ M := by
  have hboundEach (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, |u j x| ≤ C := by
    have himage : BddAbove ((fun x : α => |u j x|) '' K) :=
      hK.bddAbove_image ((hu j).abs)
    obtain ⟨C, hC⟩ := himage
    refine ⟨max 0 C, le_max_left _ _, ?_⟩
    intro x hx
    exact le_trans (hC ⟨x, hx, rfl⟩) (le_max_right _ _)
  choose C hCnonneg hC using hboundEach
  obtain ⟨J, hJ⟩ := hCauchy 1 (by norm_num)
  let M := max (∑ j ∈ Finset.range J, C j) (C J+1)
  refine ⟨M, ?_⟩
  intro j x hx
  by_cases hj : j < J
  · have hsum : C j ≤ ∑ k ∈ Finset.range J, C k :=
      Finset.single_le_sum (fun k hk => hCnonneg k) (Finset.mem_range.mpr hj)
    exact le_trans (hC j x hx) (le_trans hsum (le_max_left _ _))
  · have hJj : J ≤ j := Nat.le_of_not_gt hj
    have hdiff := hJ J le_rfl j hJj x hx
    have hdiff' : |u j x-u J x| < 1 := by
      simpa only [abs_sub_comm] using hdiff
    have htriangle : |u j x| ≤ |u j x-u J x|+|u J x| := by
      calc
        |u j x| = |(u j x-u J x)+u J x| := by congr 1; ring
        _ ≤ |u j x-u J x|+|u J x| := by
          rw [← Real.norm_eq_abs, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
          exact norm_add_le _ _
    have htail : |u j x| ≤ C J+1 := by linarith [hC J x hx]
    exact le_trans htail (le_max_right _ _)

private theorem dr101_local_uniform_bound {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : ℕ → PParabolic.Space n × ℝ → ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    {K : Set (PParabolic.Space n × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hv : ∀ j, ContinuousOn (v j) U)
    (hlim : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      TendstoUniformlyOn v u atTop E) :
    ∃ M : ℝ, ∀ j z, z ∈ K → |v j z| ≤ M := by
  have hCauchy : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ i ≥ J, ∀ j ≥ J,
      ∀ z ∈ K, |v i z-v j z| < ε := by
    intro ε hε
    let r : ℝ := ε/3
    have hr : 0 < r := by dsimp [r]; linarith
    obtain ⟨J,hJ⟩ := Filter.eventually_atTop.mp
      ((Metric.tendstoUniformlyOn_iff.mp (hlim K hK hKU)) r hr)
    refine ⟨J,?_⟩
    intro i hi j hj z hz
    have h1 := hJ i hi z hz
    have h2 := hJ j hj z hz
    have h1' : dist (v i z) (u z) < r := by simpa only [dist_comm] using h1
    have h2' : dist (u z) (v j z) < r := h2
    have hdist : dist (v i z) (v j z) < ε := by
      calc
        dist (v i z) (v j z) ≤ dist (v i z) (u z) + dist (u z) (v j z) :=
          dist_triangle _ _ _
        _ < r+r := add_lt_add h1' h2'
        _ < ε := by dsimp [r]; linarith
    have habs : dist (v i z) (v j z) = |v i z-v j z| := Real.dist_eq _ _
    rw [← habs]
    exact hdist
  exact uniform_bound_of_uniform_cauchy hK (fun j => v j) (fun j => (hv j).mono hKU) hCauchy

private theorem dr101_integral_add_zero_local {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f g : α → ℝ) (hg : Integrable g μ)
    (hzero : (∫ x, g x ∂μ) = 0) :
    (∫ x, f x + g x ∂μ) = ∫ x, f x ∂μ := by
  by_cases hf : Integrable f μ
  · rw [integral_add hf hg, hzero, add_zero]
  · rw [integral_undef ((integrable_add_iff_integrable_left' hg).not.mpr hf),
      integral_undef hf]

private theorem dr101_integral_const_mul_testTimeDerivative_open {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {φ : PParabolic.Analysis.smoothTestSubmodule U} (k : ℝ) :
    (∫ z, k * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume.restrict U) = 0 := by
  have hglobalProd : (∫ z, k * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z
      ∂(volume : Measure (PParabolic.Space n)).prod volume) = 0 := by
    simpa only [Measure.restrict_univ] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integral_const_mul_timeDerivative_eq_zero
        (φ.property.1.of_le (by simp)) φ.property.2.1 univ k
  have hglobal : (∫ z, k * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume) = 0 := by
    rw [Measure.volume_eq_prod]
    exact hglobalProd
  have hrestrict : (∫ z, k * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume.restrict U) =
      ∫ z, k * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hd := fderiv_of_notMem_tsupport ℝ (fun hm => hz (φ.property.2.2 hm))
    simp only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, hd, zero_apply, mul_zero]
  rw [hrestrict]
  exact hglobal

private theorem dr101_integral_weakIntegrand_add_const_open {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (φ : PParabolic.Analysis.smoothTestSubmodule U) (k : ℝ) :
    (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => v y+k) G φ.val z ∂volume.restrict U) =
      ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val z ∂volume.restrict U := by
  have hprod : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val)
      ((volume : Measure (PParabolic.Space n)).prod volume) := by
    simpa only [Measure.restrict_univ] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integrable_timeDerivative
        (φ.property.1.of_le (by simp)) φ.property.2.1 univ
  have hglobal : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) volume := by
    rw [Measure.volume_eq_prod]
    exact hprod
  have hi : Integrable (fun z => (-k) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z)
      (volume.restrict U) :=
    (hglobal.mono_measure Measure.restrict_le_self).const_mul (-k)
  have heq : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => v y+k) G φ.val =ᵐ[volume.restrict U]
      fun z => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val z + (-k) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z := by
    filter_upwards [] with z
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand]
    ring
  rw [integral_congr_ae heq]
  exact dr101_integral_add_zero_local _ _ hi
    (dr101_integral_const_mul_testTimeDerivative_open (φ := φ) (-k))

private theorem dr101_rawEnergy_add_const {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) (k : ℝ) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (fun z => u z+k) G := by
  refine ⟨h.1.add aestronglyMeasurable_const, h.2.1, ?_⟩
  intro D hD hDc a b hab hDU
  exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_const_bounded (h := (h.2.2 D hD hDc a b hab hDU))
    (hDc.isBounded.subset subset_closure) k)

private theorem dr101_rawEnergy_restrict {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) (hVU : V ⊆ U) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p V u G := by
  refine ⟨h.1.mono_measure (Measure.restrict_mono hVU le_rfl),
    h.2.1.mono_measure (Measure.restrict_mono hVU le_rfl), ?_⟩
  intro D hD hDc a b hab hQV
  exact h.2.2 D hD hDc a b hab (fun z hz => hVU (hQV hz))

private theorem dr101_rawHomogeneous_add_const_supersolution {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U u G) (k : ℝ) :
    PParabolic.IsWeakSupersolutionWith p U (fun z => u z+k) G := by
  refine ⟨dr101_rawEnergy_add_const h.1 k, ?_⟩
  intro φ hφ
  calc
    0 ≤ ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => u z+k) G φ.val z ∂volume.restrict U := by
      rw [dr101_integral_weakIntegrand_add_const_open]
      exact le_of_eq ((h.2 φ).2.symm)

private theorem dr101_rawHomogeneous_neg_supersolution {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U u G) :
    PParabolic.IsWeakSupersolutionWith p U (fun z => -u z) (fun z => -G z) := by
  have hnegEnergy : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (fun z => -u z) (fun z => -G z) := by
    rcases h.1 with ⟨hu,hG,hlocal⟩
    refine ⟨hu.neg,hG.neg,?_⟩
    intro D hD hDc a b hab hDU
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient (h := (hlocal D hD hDc a b hab hDU)))
  refine ⟨hnegEnergy,?_⟩
  intro φ _hφ
  have hneg : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => -u z) (fun z => -G z) φ.val =
      fun z => -PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z := by
    funext z
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,PParabolic.Equation.Internal.Evolution.pFlux_neg,inner_neg_left]
    ring
  rw [hneg,integral_neg,(h.2 φ).2]
  simp

private theorem dr101_rawSupersolution_add_const {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.IsWeakSupersolutionWith p U u G) (k : ℝ) :
    PParabolic.IsWeakSupersolutionWith p U (fun z => u z+k) G := by
  refine ⟨dr101_rawEnergy_add_const h.1 k,?_⟩
  intro φ hφ
  calc
    0 ≤ ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => u z+k) G φ.val z ∂volume.restrict U := by
      rw [dr101_integral_weakIntegrand_add_const_open]
      exact h.2 φ hφ

private theorem dr101_rawEnergy_restrict_supersolution {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.IsWeakSupersolutionWith p U u G) (hVU : V ⊆ U) :
    PParabolic.IsWeakSupersolutionWith p V u G := by
  refine ⟨dr101_rawEnergy_restrict h.1 hVU, ?_⟩
  intro φ hφ
  let φU : PParabolic.Analysis.smoothTestSubmodule U :=
    ⟨φ.val, φ.property.1, φ.property.2.1, φ.property.2.2.trans hVU⟩
  have hpos := h.2 φU (fun z => hφ z)
  have heq : (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict V) =
      ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φU.val z ∂volume.restrict U := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val
        (fun hs => hz (φ.property.2.2 hs))),
      setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φU.val
        (fun hs => hz (φU.property.2.2 hs)))]
  rw [heq]
  exact hpos

private theorem dr101_rawHomogeneous_restrict {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U u G) (hVU : V ⊆ U) :
    PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p V u G := by
  refine ⟨dr101_rawEnergy_restrict h.1 hVU, ?_⟩
  intro φ
  let φU : PParabolic.Analysis.smoothTestSubmodule U :=
    ⟨φ.val, φ.property.1, φ.property.2.1, φ.property.2.2.trans hVU⟩
  have hUφ := h.2 φU
  have hInt : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val) (volume.restrict V) :=
    hUφ.1.mono_measure (Measure.restrict_mono hVU le_rfl)
  have hEq :
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict V) =
        ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φU.val z ∂volume.restrict U := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val
        (fun hs => hz (φ.property.2.2 hs))),
      setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φU.val
        (fun hs => hz (φU.property.2.2 hs)))]
  exact ⟨hInt, hEq.trans hUφ.2⟩

private theorem dr101_exists_compact_open_neighborhood {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U) {K : Set (PParabolic.Space n × ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ K ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ U := by
  obtain ⟨W, hWo, hKW, hWc⟩ := exists_isOpen_superset_and_isCompact_closure hK
  obtain ⟨V₀, hV₀, hKV₀, hV₀U⟩ :=
    hK.exists_isOpen_closure_subset (hU.mem_nhdsSet.mpr hKU)
  let V := V₀ ∩ W
  have hVopen : IsOpen V := hV₀.inter hWo
  have hKV : K ⊆ V := fun z hz => ⟨hKV₀ hz, hKW hz⟩
  have hVsubV₀ : closure V ⊆ closure V₀ := closure_mono inter_subset_left
  have hVsubW : closure V ⊆ closure W := closure_mono inter_subset_right
  have hVsubU : closure V ⊆ U := hVsubV₀.trans hV₀U
  have hVcompact : IsCompact (closure V) := hWc.of_isClosed_subset isClosed_closure hVsubW
  exact ⟨V, hVopen, hKV, hVcompact, hVsubU⟩

private theorem dr101_eLpNorm_bound_of_power_integral {n : ℕ} (p : PParabolic.Exponent)
    {K : Set (PParabolic.Space n × ℝ)} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} {A : ℝ}
    (hA : 0 ≤ A)
    (hbound : (∫⁻ z, ENNReal.ofReal (‖G z‖ ^ p.val)
      ∂volume.restrict K) ≤ ENNReal.ofReal A) :
    eLpNorm G p.q (volume.restrict K) ≤ ENNReal.ofReal (A ^ (1/p.val)) := by
  have hEq : (fun z : PParabolic.Space n × ℝ => ‖G z‖ₑ ^ p.val) =
      (fun z => ENNReal.ofReal (‖G z‖ ^ p.val)) := by
    funext z
    rw [← ofReal_norm (G z), ENNReal.ofReal_rpow_of_nonneg
      (norm_nonneg (G z)) p.pos.le]
  have hlin : (∫⁻ z, ‖G z‖ₑ ^ p.val ∂volume.restrict K) ≤ ENNReal.ofReal A := by
    rw [hEq]
    exact hbound
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal p.q_ne_zero ENNReal.ofReal_ne_top,
    p.q_toReal]
  calc
    _ ≤ (ENNReal.ofReal A) ^ (1/p.val) :=
      ENNReal.rpow_le_rpow hlin (one_div_nonneg.mpr p.pos.le)
    _ = ENNReal.ofReal (A ^ (1/p.val)) :=
      ENNReal.ofReal_rpow_of_nonneg hA (one_div_nonneg.mpr p.pos.le)

private theorem dr101_defect_tendsto {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {v : ℕ → PParabolic.Space n × ℝ → ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    (hv : ∀ j, ContinuousOn (v j) U)
    (hlim : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      TendstoUniformlyOn v u atTop E)
    {G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n} {H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hG : ∀ j, PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U (v j) (G j))
    (hH : PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U u H)
    {K : Set (PParabolic.Space n × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) :
    (∀ j, Integrable (fun z =>
      inner ℝ (PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) (G j z-H z)) (volume.restrict K)) ∧
    Tendsto (fun j => ∫ z in K,
      inner ℝ (PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) (G j z-H z)) atTop (𝓝 0) ∧
    ∃ L : ℝ, 0 ≤ L ∧
      (∀ j, eLpNorm (G j) p.q (volume.restrict K) ≤ ENNReal.ofReal L) ∧
      eLpNorm H p.q (volume.restrict K) ≤ ENNReal.ofReal L := by
  obtain ⟨V,hV,hKV,hVcompact,hVsub⟩ :=
    dr101_exists_compact_open_neighborhood hU hK hKU
  obtain ⟨M,hM⟩ := dr101_local_uniform_bound hVcompact hVsub hv hlim
  let B : ℝ := max M 0
  let C : ℝ := B+1
  have hB : 0 ≤ B := le_max_right M 0
  have hMB : M ≤ B := le_max_left M 0
  have hC : 0 < C := by dsimp [C]; linarith
  have hVsubU : V ⊆ U := subset_closure.trans hVsub
  have hsuperG (j : ℕ) :
      PParabolic.IsWeakSupersolutionWith p V (fun z => v j z+C) (G j) := by
    apply dr101_rawEnergy_restrict_supersolution
      (dr101_rawHomogeneous_add_const_supersolution (hG j) C)
    exact hVsubU
  have hsuperH : PParabolic.IsWeakSupersolutionWith p V (fun z => u z+C) H := by
    apply dr101_rawEnergy_restrict_supersolution
      (dr101_rawHomogeneous_add_const_supersolution hH C)
    exact hVsubU
  have hboundG (j : ℕ) : ∀ᵐ z ∂volume.restrict V,
      0 ≤ v j z+C ∧ v j z+C ≤ 2*C := by
    apply (ae_restrict_iff' hV.measurableSet).2
    filter_upwards [] with z hz
    have hvz := hM j z (subset_closure hz)
    rw [abs_le] at hvz
    constructor <;> dsimp [C, B] <;> linarith
  have hUniform : TendstoUniformlyOn v u atTop (closure V) :=
    hlim (closure V) hVcompact hVsub
  have hboundH : ∀ᵐ z ∂volume.restrict V,
      0 ≤ u z+C ∧ u z+C ≤ 2*C := by
    apply (ae_restrict_iff' hV.measurableSet).2
    filter_upwards [] with z hz
    have hpoint : Tendsto (fun j => v j z) atTop (𝓝 (u z)) :=
      hUniform.tendsto_at (subset_closure hz)
    have hseqLower : ∀ᶠ j in atTop, -B ≤ v j z :=
      Eventually.of_forall fun j => by
        have habs := hM j z (subset_closure hz)
        rw [abs_le] at habs
        linarith [habs.1, hMB]
    have hseqUpper : ∀ᶠ j in atTop, v j z ≤ B :=
      Eventually.of_forall fun j => by
        have habs := hM j z (subset_closure hz)
        rw [abs_le] at habs
        linarith [habs.2, hMB]
    have huLower : -B ≤ u z := ge_of_tendsto hpoint hseqLower
    have huUpper : u z ≤ B := le_of_tendsto hpoint hseqUpper
    constructor <;> dsimp [C] <;> linarith
  obtain ⟨Cdef,hCdef,hdef⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_bounded_difference_truncation_constant_general hn p V hV (2*C) K hK hKV
  obtain ⟨A,hA,hGradientBound⟩ :=
    PParabolic.IsWeakSupersolutionWith.Internal.uniform_gradient_bound_compact (p := p) hV (2*C) hK hKV
  have hPowerBoundG (j : ℕ) :
      (∫⁻ z in K, ENNReal.ofReal (‖G j z‖ ^ p.val) ∂volume) ≤ ENNReal.ofReal A :=
    hGradientBound (hsuperG j) ((hboundG j).mono fun _ hz => hz.1)
      ((hboundG j).mono fun _ hz => hz.2)
  have hPowerBoundH :
      (∫⁻ z in K, ENNReal.ofReal (‖H z‖ ^ p.val) ∂volume) ≤ ENNReal.ofReal A :=
    hGradientBound hsuperH (hboundH.mono fun _ hz => hz.1) (hboundH.mono fun _ hz => hz.2)
  let L : ℝ := A ^ (1/p.val)
  have hL : 0 ≤ L := Real.rpow_nonneg hA _
  have hGnormBound (j : ℕ) :
      eLpNorm (G j) p.q (volume.restrict K) ≤ ENNReal.ofReal L := by
    apply dr101_eLpNorm_bound_of_power_integral p hA
    exact hPowerBoundG j
  have hHnormBound : eLpNorm H p.q (volume.restrict K) ≤ ENNReal.ofReal L := by
    apply dr101_eLpNorm_bound_of_power_integral p hA
    exact hPowerBoundH
  have hsmall := Metric.tendstoUniformlyOn_iff.mp (hlim K hK hKU)
  refine ⟨?_,?_,⟨L,hL,hGnormBound,hHnormBound⟩⟩
  · intro j
    have hGmem := (hG j).1.memLp_compact hU hK hKU |>.2
    have hHmem := hH.1.memLp_compact hU hK hKU |>.2
    have hpair : Integrable
        (fun z => inner ℝ (PParabolic.Equation.pFlux p (G j z)) (G j z-H z)) (volume.restrict K) :=
      PParabolic.Equation.Internal.integrable_pFlux_inner p hGmem (hGmem.sub hHmem)
    have hpairH : Integrable
        (fun z => inner ℝ (PParabolic.Equation.pFlux p (H z)) (G j z-H z)) (volume.restrict K) :=
      PParabolic.Equation.Internal.integrable_pFlux_inner p hHmem (hGmem.sub hHmem)
    have hsub := hpair.sub hpairH
    have heq : (fun z => inner ℝ (PParabolic.Equation.pFlux p (G j z)) (G j z-H z)) -
        (fun z => inner ℝ (PParabolic.Equation.pFlux p (H z)) (G j z-H z)) =
        (fun z => inner ℝ (PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) (G j z-H z)) := by
      funext z
      simp only [Pi.sub_apply, inner_sub_left]
    rw [← heq]
    exact hsub
  · apply (Metric.tendsto_nhds).2
    intro ε hε
    let e : ℝ := min (1/2) (ε/(2*(Cdef+1)))
    have he : 0 < e := lt_min (by norm_num) (div_pos hε (by positivity))
    have heHalf : e ≤ 1/2 := min_le_left _ _
    have heOne : e < 1 := lt_of_le_of_lt heHalf (by norm_num)
    have hden : 0 < 2*(Cdef+1) := by positivity
    have hfrac : Cdef/(2*(Cdef+1)) < 1 := (div_lt_one hden).2 (by linarith)
    have hCeps : Cdef*e < ε := by
      calc
        Cdef*e ≤ Cdef*(ε/(2*(Cdef+1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hCdef
        _ = ε*(Cdef/(2*(Cdef+1))) := by field_simp
        _ < ε*1 := mul_lt_mul_of_pos_left hfrac hε
        _ = ε := mul_one _
    filter_upwards [hsmall e he] with j hj
    have hBD := hdef (fun z => v j z+C) (fun z => u z+C) (G j) H
      (hsuperG j) hsuperH (hboundG j) hboundH
    have hest := hBD e ⟨he,heOne⟩
    have hset : K ∩ {z | |(v j z+C)-(u z+C)| < e} = K := by
      ext z
      constructor
      · exact fun hz => hz.1
      · intro hz
        have hdist := hj z hz
        have hdiff : |v j z-u z| < e := by
          have hdist' : dist (u z) (v j z) < e := hdist
          rw [Real.dist_eq] at hdist'
          simpa only [abs_sub_comm] using hdist'
        refine ⟨hz, ?_⟩
        have heq : (v j z+C)-(u z+C) = v j z-u z := by ring
        change |v j z+C-(u z+C)| < e
        rw [heq]
        exact hdiff
    have hInt : Integrable
        (fun z => inner ℝ (PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) (G j z-H z))
        (volume.restrict K) := by
      simpa only [hset] using hest.1
    have hupper : (∫ z in K,
        inner ℝ (PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) (G j z-H z)) ≤ Cdef*e := by
      simpa only [hset] using hest.2
    have hnonneg (z : PParabolic.Space n × ℝ) :
        0 ≤ inner ℝ (PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) (G j z-H z) :=
      PParabolic.Equation.Internal.pFlux_monotone p _ _
    have hlower : 0 ≤ ∫ z in K,
        inner ℝ (PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) (G j z-H z) :=
      integral_nonneg hnonneg
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hlower] using
      (lt_of_le_of_lt hupper hCeps)

private theorem dr101_strong_gradient_tendsto_ge_two {n : ℕ} (p : PParabolic.Exponent)
    (hp : 2 ≤ p.val) {μ : Measure (PParabolic.Space n × ℝ)}
    {G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n} {H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hdefInt : ∀ j, Integrable (fun z =>
      inner ℝ (PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) (G j z-H z)) μ)
    (hdefLim : Tendsto (fun j => ∫ z,
      inner ℝ (PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) (G j z-H z) ∂μ) atTop (𝓝 0))
    (hGmem : ∀ j, MemLp (G j) p.q μ) (hHmem : MemLp H p.q μ) :
    Tendsto (fun j => eLpNorm (fun z => G j z-H z) p.q μ) atTop (𝓝 0) := by
  let c : ℝ := (2 : ℝ) ^ (2-p.val) / (p.val-1)
  have hc : 0 < c := (PParabolic.Existence.Internal.Resolutivity.pFlux_degenerate_coercivity p hp).1
  let defect : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z =>
    inner ℝ (PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) (G j z-H z)
  let moment : ℕ → ℝ := fun j => ∫ z, ‖G j z-H z‖ ^ p.val ∂μ
  have hdiffMem (j : ℕ) : MemLp (fun z => G j z-H z) p.q μ := (hGmem j).sub hHmem
  have hmomentInt (j : ℕ) : Integrable (fun z => ‖G j z-H z‖ ^ p.val) μ := by
    simpa only [p.q_toReal] using
      (hdiffMem j).integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hmomentNonneg (j : ℕ) : 0 ≤ moment j := by
    apply integral_nonneg
    intro z
    exact Real.rpow_nonneg (norm_nonneg _) _
  have hmomentLe (j : ℕ) : moment j ≤ (∫ z, defect j z ∂μ) / c := by
    dsimp [moment, defect]
    calc
      (∫ z, ‖G j z-H z‖ ^ p.val ∂μ) ≤
          ∫ z, inner ℝ (PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) (G j z-H z) / c ∂μ := by
        apply integral_mono (hmomentInt j) ((hdefInt j).div_const c)
        intro z
        have hcoer := (PParabolic.Existence.Internal.Resolutivity.pFlux_degenerate_coercivity p hp).2 n (G j z) (H z)
        apply (le_div_iff₀ hc).2
        dsimp [c]
        nlinarith [hcoer]
      _ = (∫ z, inner ℝ (PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) (G j z-H z) ∂μ) / c := by
        rw [integral_div]
  have hmomentLim : Tendsto moment atTop (𝓝 0) := by
    have hright : Tendsto (fun j => (∫ z, defect j z ∂μ) / c) atTop (𝓝 0) := by
      simpa only [defect, zero_div] using hdefLim.div_const c
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hright
      (fun j => hmomentNonneg j) (fun j => hmomentLe j)
  have hlp : Tendsto (fun j => lpNorm (fun z => G j z-H z) p.q μ) atTop (𝓝 0) := by
    have hpow : Tendsto (fun x : ℝ => x ^ p.val⁻¹) (𝓝 0)
        (𝓝 ((0 : ℝ) ^ p.val⁻¹)) :=
      (Real.continuousAt_rpow_const 0 p.val⁻¹
        (Or.inr (le_of_lt (inv_pos.mpr p.pos)))).tendsto
    have hzero : (0 : ℝ) ^ p.val⁻¹ = 0 :=
      Real.zero_rpow (ne_of_gt (inv_pos.mpr p.pos))
    rw [hzero] at hpow
    have heq (j : ℕ) : lpNorm (fun z => G j z-H z) p.q μ = moment j ^ p.val⁻¹ := by
      rw [lpNorm_eq_integral_norm_rpow_toReal p.q_ne_zero p.q_lt_top.ne
        (hdiffMem j).aestronglyMeasurable]
      simp only [p.q_toReal, moment]
    exact (hpow.comp hmomentLim).congr' (Eventually.of_forall fun j => (heq j).symm)
  have hnormEq (j : ℕ) : eLpNorm (fun z => G j z-H z) p.q μ =
      ENNReal.ofReal (lpNorm (fun z => G j z-H z) p.q μ) := by
    rw [← ENNReal.ofReal_toReal ((hdiffMem j).eLpNorm_ne_top), toReal_eLpNorm
      (hdiffMem j).aestronglyMeasurable]
  have hfinal : Tendsto (fun j => ENNReal.ofReal
      (lpNorm (fun z => G j z-H z) p.q μ)) atTop (𝓝 0) := by
    change Tendsto (ENNReal.ofReal ∘ fun j => lpNorm (fun z => G j z-H z) p.q μ)
      atTop (𝓝 0)
    simpa only [Function.comp_apply, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hlp
  exact hfinal.congr' (Eventually.of_forall fun j => (hnormEq j).symm)

private theorem dr101_scalar_density_bound (p : PParabolic.Exponent)
    (a s : ℝ) (ha : 0 ≤ a) (hs : a ≤ s) :
    a ^ (2 : ℝ) / s ^ (2 - p.val) ≤ s ^ p.val := by
  have hs0 : 0 ≤ s := ha.trans hs
  by_cases hsz : s = 0
  · have : a = 0 := by linarith
    subst s
    subst a
    simp only [Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0), zero_div]
    exact Real.rpow_nonneg (le_refl 0) _
  have hsp : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hsz)
  have hd : 0 < s ^ (2-p.val) := Real.rpow_pos_of_pos hsp _
  apply (div_le_iff₀ hd).2
  have hsq : a ^ (2 : ℝ) ≤ s ^ (2 : ℝ) := Real.rpow_le_rpow ha hs (by norm_num)
  calc
    _ ≤ s ^ (2 : ℝ) := hsq
    _ = s ^ p.val * s ^ (2-p.val) := by
      rw [← Real.rpow_add hsp]
      congr 1
      ring

private theorem dr101_pair_gradient_source_estimates {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (hp : p.val < 2) {μ : Measure (PParabolic.Space n × ℝ)}
    (A B : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hA : MemLp A p.q μ) (hB : MemLp B p.q μ) :
    ((p.val-1) * (2 : ℝ) ^ ((p.val-2)/2) *
        (∫ z, PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (A z-B z) (‖A z‖+‖B z‖) ∂μ) ≤
          ∫ z, inner ℝ (PParabolic.Equation.pFlux p (A z)-PParabolic.Equation.pFlux p (B z)) (A z-B z) ∂μ ∧
      (∀ z, ‖A z‖+‖B z‖=0 →
        PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (A z-B z) (‖A z‖+‖B z‖)=0)) ∧
      (∫ z, ‖A z-B z‖ ^ p.val ∂μ) ≤
        (∫ z, PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (A z-B z) (‖A z‖+‖B z‖) ∂μ) ^ (p.val/2) *
        (∫ z, (‖A z‖+‖B z‖) ^ p.val ∂μ) ^ ((2-p.val)/2) := by
  let Ar : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := hA.1.mk
  let Br : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := hB.1.mk
  let D : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => Ar z-Br z
  let S : PParabolic.Space n × ℝ → ℝ := fun z => ‖Ar z‖+‖Br z‖
  let W : PParabolic.Space n × ℝ → ℝ := fun z => PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (D z) (S z)
  have hAae : A =ᵐ[μ] Ar := hA.1.ae_eq_mk
  have hBae : B =ᵐ[μ] Br := hB.1.ae_eq_mk
  have hDae : (fun z => A z-B z) =ᵐ[μ] D := by
    filter_upwards [hAae,hBae] with z hzA hzB
    simp [D,Ar,Br,hzA,hzB]
  have hSae : (fun z => ‖A z‖+‖B z‖) =ᵐ[μ] S := by
    filter_upwards [hAae,hBae] with z hzA hzB
    simp [S,Ar,Br,hzA,hzB]
  have hDmem : MemLp D p.q μ := by
    exact (hA.sub hB).ae_eq hDae
  have hDpow : Integrable (fun z => ‖D z‖ ^ p.val) μ := by
    simpa only [p.q_toReal] using
      hDmem.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hSmeas : Measurable S := by
    dsimp [S]
    exact (continuous_norm.measurable.comp hA.1.measurable_mk).add
      (continuous_norm.measurable.comp hB.1.measurable_mk)
  have hSmem : MemLp S p.q μ := by
    have hArMem : MemLp Ar p.q μ := hA.ae_eq hAae
    have hBrMem : MemLp Br p.q μ := hB.ae_eq hBae
    exact (hArMem.norm.add hBrMem.norm)
  have hSpow : Integrable (fun z => ‖S z‖ ^ p.val) μ := by
    simpa only [p.q_toReal] using
      hSmem.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hDom : ∀ z, ‖D z‖ ≤ S z := by
    intro z
    exact norm_sub_le _ _
  have hSnonneg (z : PParabolic.Space n × ℝ) : 0 ≤ S z := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hWmeas : AEStronglyMeasurable W μ := by
    have hpnonneg : 0 ≤ (2 : ℝ)-p.val := by linarith [p.one_lt, hp]
    have hden : Measurable (fun z => (max (S z) 0) ^ (2-p.val)) := by
      exact (Real.continuous_rpow_const hpnonneg).measurable.comp
        ((continuous_id.max continuous_const).measurable.comp hSmeas)
    change AEStronglyMeasurable
      (fun z => ‖D z‖ ^ (2 : ℝ) / (max (S z) 0) ^ (2-p.val)) μ
    exact (((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2)).measurable.comp_aemeasurable
      hDmem.1.norm.aemeasurable).div hden.aemeasurable).aestronglyMeasurable
  have hWnonneg : ∀ z, 0 ≤ W z := by
    intro z
    dsimp [W,PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity]
    exact div_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (le_max_right (S z) 0) _)
  have hWbound : ∀ z, W z ≤ ‖S z‖ ^ p.val := by
    intro z
    have h := dr101_scalar_density_bound p ‖D z‖ (S z)
      (norm_nonneg _) (hDom z)
    dsimp [W,PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity]
    rw [max_eq_left (hSnonneg z)]
    simpa only [abs_of_nonneg (hSnonneg z)] using h
  have hWint : Integrable W μ := hSpow.mono' hWmeas (by
    filter_upwards [] with z
    simpa only [Real.norm_of_nonneg (hWnonneg z)] using hWbound z)
  have hJrepMem : MemLp (fun z => PParabolic.Equation.pFlux p (Ar z)-PParabolic.Equation.pFlux p (Br z)) p.dual.q μ := by
    exact (PParabolic.Equation.Internal.memLp_pFlux p (hA.ae_eq hAae)).sub
      (PParabolic.Equation.Internal.memLp_pFlux p (hB.ae_eq hBae))
  have hDefRepInt : Integrable
      (fun z => inner ℝ (PParabolic.Equation.pFlux p (Ar z)-PParabolic.Equation.pFlux p (Br z)) (Ar z-Br z)) μ := by
    have hDrepMem : MemLp D p.q μ := hDmem
    exact PParabolic.Analysis.Internal.integrable_dual_inner p hJrepMem hDrepMem
  have hDint : Integrable (fun z => ‖D z‖ ^ p.val) μ := hDpow
  have hDnonneg : 0 ≤ ∫ z, ‖D z‖ ^ p.val ∂μ :=
    integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg _) _
  have hWintnonneg : 0 ≤ ∫ z, W z ∂μ := integral_nonneg hWnonneg
  have hSintnonneg : 0 ≤ ∫ z, ‖S z‖ ^ p.val ∂μ :=
    integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg _) _
  refine ⟨?_,?_⟩
  ·
    let c : ℝ := (p.val-1) * (2 : ℝ) ^ ((p.val-2)/2)
    have hc : 0 < c := (PParabolic.Equation.Internal.singular_weighted_monotonicity p hp.le hn 0 0 0).1
    have hpoint (z : PParabolic.Space n × ℝ) : c * W z ≤
        inner ℝ (PParabolic.Equation.pFlux p (Ar z)-PParabolic.Equation.pFlux p (Br z)) (D z) := by
      have hmono := (PParabolic.Equation.Internal.singular_weighted_monotonicity p hp.le hn 0 (Ar z) (Br z)).2
      have hS0 := hSnonneg z
      simpa [D,S,W,c,PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity,max_eq_left hS0] using hmono
    have hmul := integral_mono (hWint.const_mul c) hDefRepInt hpoint
    have hineq : c * (∫ z, W z ∂μ) ≤
        ∫ z, inner ℝ (PParabolic.Equation.pFlux p (Ar z)-PParabolic.Equation.pFlux p (Br z)) (D z) ∂μ := by
      simpa only [integral_const_mul] using hmul
    have hzero (z : PParabolic.Space n × ℝ) (hz : S z = 0) : W z = 0 := by
      have hz' : ‖Ar z‖ + ‖Br z‖ = 0 := by simpa [S] using hz
      change PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (Ar z-Br z) (‖Ar z‖+‖Br z‖) = 0
      rw [hz']
      exact PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity_of_nonpos p hp (Ar z-Br z) 0 (by norm_num)
    have hineqActual : c * (∫ z,
        PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (A z-B z) (‖A z‖+‖B z‖) ∂μ) ≤
        ∫ z, inner ℝ (PParabolic.Equation.pFlux p (A z)-PParabolic.Equation.pFlux p (B z)) (A z-B z) ∂μ := by
      have hWae : W =ᵐ[μ]
          (fun z => PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (A z-B z) (‖A z‖+‖B z‖)) := by
        filter_upwards [hDae,hSae] with z hzD hzS
        simp [W,D,S,hzD,hzS]
      have hinner : (fun z => inner ℝ (PParabolic.Equation.pFlux p (Ar z)-PParabolic.Equation.pFlux p (Br z)) (Ar z-Br z)) =ᵐ[μ]
          (fun z => inner ℝ (PParabolic.Equation.pFlux p (A z)-PParabolic.Equation.pFlux p (B z)) (A z-B z)) := by
        filter_upwards [hAae,hBae] with z hzA hzB
        simp [hzA,hzB]
      rw [integral_congr_ae hinner] at hineq
      calc
        _ = c * (∫ z, W z ∂μ) := by rw [← integral_congr_ae hWae]
        _ ≤ _ := hineq
    have hzeroActual (z : PParabolic.Space n × ℝ)
        (hz : ‖A z‖+‖B z‖=0) :
        PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (A z-B z) (‖A z‖+‖B z‖)=0 := by
      rw [hz]
      exact PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity_of_nonpos p hp (A z-B z) 0 (by norm_num)
    exact ⟨by simpa only [c] using hineqActual, fun z hz => hzeroActual z hz⟩
  ·
    have hHolder := PParabolic.Regularity.Internal.Resolutivity.weighted_holder μ p hp.le D S hDmem.1 hSmeas
      hDpow hSpow (Filter.Eventually.of_forall hDom)
    have hDnormEq : (eLpNorm D p.q μ).toReal =
        (∫ z, ‖D z‖ ^ p.val ∂μ) ^ (1 / p.val) := by
      rw [toReal_eLpNorm hDmem.aestronglyMeasurable,
        lpNorm_eq_integral_norm_rpow_toReal p.q_ne_zero p.q_lt_top.ne hDmem.aestronglyMeasurable,
        p.q_toReal,one_div]
    have hSnormEq : (eLpNorm S p.q μ).toReal =
        (∫ z, ‖S z‖ ^ p.val ∂μ) ^ (1 / p.val) := by
      rw [toReal_eLpNorm hSmem.aestronglyMeasurable,
        lpNorm_eq_integral_norm_rpow_toReal p.q_ne_zero p.q_lt_top.ne hSmem.aestronglyMeasurable,
        p.q_toReal,one_div]
    rw [hDnormEq,hSnormEq] at hHolder
    have hExpD : (1/p.val)*2 = 2/p.val := by field_simp [p.pos.ne']
    have hExpS : (1/p.val)*(2-p.val) = (2-p.val)/p.val := by field_simp [p.pos.ne']
    have hholder' : (∫ z, ‖D z‖ ^ p.val ∂μ) ^ (2/p.val) ≤
        (∫ z, W z ∂μ) * (∫ z, ‖S z‖ ^ p.val ∂μ) ^ ((2-p.val)/p.val) := by
      have h' := hHolder
      rw [← Real.rpow_mul hDnonneg, ← Real.rpow_mul hSintnonneg,
        hExpD, hExpS] at h'
      simpa only [W] using h'
    have hleftR : 0 ≤ ∫ z, ‖D z‖ ^ p.val ∂μ := hDnonneg
    have hrightR : 0 ≤ ∫ z, W z ∂μ := hWintnonneg
    have hbaseR : 0 ≤ ∫ z, ‖S z‖ ^ p.val ∂μ := hSintnonneg
    have hq : 0 < p.val/2 := div_pos p.pos (by norm_num)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hleftR _) hholder' (le_of_lt hq)
    have hexp1 : (2/p.val)*(p.val/2) = 1 := by field_simp [p.pos.ne']
    have hexp2 : ((2-p.val)/p.val)*(p.val/2) = (2-p.val)/2 := by field_simp [p.pos.ne']
    have hpow' : (∫ z, ‖D z‖ ^ p.val ∂μ) ≤
        (∫ z, W z ∂μ) ^ (p.val/2) *
          (∫ z, ‖S z‖ ^ p.val ∂μ) ^ ((2-p.val)/2) := by
      calc
        _ = (∫ z, ‖D z‖ ^ p.val ∂μ) ^ ((2/p.val)*(p.val/2)) := by rw [hexp1,Real.rpow_one]
        _ ≤ _ := by
          calc
            (∫ z, ‖D z‖ ^ p.val ∂μ) ^ ((2/p.val)*(p.val/2)) =
                ((∫ z, ‖D z‖ ^ p.val ∂μ) ^ (2/p.val)) ^ (p.val/2) := by
                  rw [Real.rpow_mul hleftR]
            _ ≤ _ := hpow
        _ = _ := by
          rw [Real.mul_rpow hrightR (Real.rpow_nonneg hbaseR _),← Real.rpow_mul hbaseR,hexp2]
    have hDcongr : (fun z => ‖D z‖ ^ p.val) =ᵐ[μ]
        (fun z => ‖A z-B z‖ ^ p.val) := by
      filter_upwards [hDae] with z hz
      rw [← hz]
    have hScongr : (fun z => ‖S z‖ ^ p.val) =ᵐ[μ]
        (fun z => (‖A z‖+‖B z‖) ^ p.val) := by
      filter_upwards [hSae] with z hz
      calc
        ‖S z‖ ^ p.val = ‖‖A z‖+‖B z‖‖ ^ p.val :=
          congrArg (fun r : ℝ => ‖r‖ ^ p.val) hz.symm
        _ = (‖A z‖+‖B z‖) ^ p.val := by
          rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hWcongr : W =ᵐ[μ]
        (fun z => PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (A z-B z) (‖A z‖+‖B z‖)) := by
      filter_upwards [hDae,hSae] with z hzD hzS
      simp [W,D,S,hzD,hzS]
    have hfinal := hpow'
    rw [integral_congr_ae hDcongr, integral_congr_ae hScongr,
      integral_congr_ae hWcongr] at hfinal
    exact hfinal

private theorem dr101_pair_gradient_ge_two {n : ℕ} (p : PParabolic.Exponent)
    {μ : Measure (PParabolic.Space n × ℝ)} (A B : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hA : MemLp A p.q μ) (hB : MemLp B p.q μ) (hp : 2 ≤ p.val) :
    ((2 : ℝ) ^ (2-p.val) / (p.val-1)) *
        (∫ z, ‖A z-B z‖ ^ p.val ∂μ) ≤
          ∫ z, inner ℝ (PParabolic.Equation.pFlux p (A z)-PParabolic.Equation.pFlux p (B z)) (A z-B z) ∂μ := by
  let D : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => A z-B z
  have hDmem : MemLp D p.q μ := hA.sub hB
  have hDpow : Integrable (fun z => ‖D z‖ ^ p.val) μ := by
    simpa only [p.q_toReal] using
      hDmem.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hJmem : MemLp (fun z => PParabolic.Equation.pFlux p (A z)-PParabolic.Equation.pFlux p (B z)) p.dual.q μ :=
    (PParabolic.Equation.Internal.memLp_pFlux p hA).sub (PParabolic.Equation.Internal.memLp_pFlux p hB)
  have hDefInt : Integrable
      (fun z => inner ℝ (PParabolic.Equation.pFlux p (A z)-PParabolic.Equation.pFlux p (B z)) (D z)) μ :=
    PParabolic.Analysis.Internal.integrable_dual_inner p hJmem hDmem
  let c : ℝ := (2 : ℝ) ^ (2-p.val) / (p.val-1)
  have hpoint (z : PParabolic.Space n × ℝ) : c * ‖D z‖ ^ p.val ≤
      inner ℝ (PParabolic.Equation.pFlux p (A z)-PParabolic.Equation.pFlux p (B z)) (D z) := by
    exact (PParabolic.Existence.Internal.Resolutivity.pFlux_degenerate_coercivity p hp).2 n (A z) (B z)
  have hmul := integral_mono (hDpow.const_mul c) hDefInt hpoint
  simpa only [D,c,integral_const_mul] using hmul

private theorem dr101_strong_gradient_tendsto_lt_two {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (hp : p.val < 2) {μ : Measure (PParabolic.Space n × ℝ)}
    {G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n} {H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hdefInt : ∀ j, Integrable (fun z =>
      inner ℝ (PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) (G j z-H z)) μ)
    (hdefLim : Tendsto (fun j => ∫ z,
      inner ℝ (PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) (G j z-H z) ∂μ) atTop (𝓝 0))
    (hGmem : ∀ j, MemLp (G j) p.q μ) (hHmem : MemLp H p.q μ)
    (hGbound : ∃ L : ℝ, 0 ≤ L ∧ ∀ j,
      eLpNorm (G j) p.q μ ≤ ENNReal.ofReal L)
    (hHbound : ∃ L : ℝ, 0 ≤ L ∧ eLpNorm H p.q μ ≤ ENNReal.ofReal L) :
    Tendsto (fun j => eLpNorm (fun z => G j z-H z) p.q μ) atTop (𝓝 0) := by
  let c : ℝ := (p.val-1) * (2 : ℝ) ^ ((p.val-2)/2)
  have hc : 0 < c := (PParabolic.Equation.Internal.singular_weighted_monotonicity p hp.le hn 0 0 0).1
  obtain ⟨LG,hLG,hGnorm⟩ := hGbound
  obtain ⟨LH,hLH,hHnorm⟩ := hHbound
  let Gr : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j => (hGmem j).1.mk
  let Hr : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := (hHmem.1.mk)
  have hGae (j : ℕ) : G j =ᵐ[μ] Gr j := (hGmem j).1.ae_eq_mk
  have hHae : H =ᵐ[μ] Hr := hHmem.1.ae_eq_mk
  have hGrepMem (j : ℕ) : MemLp (Gr j) p.q μ := (hGmem j).ae_eq (hGae j)
  have hHrepMem : MemLp Hr p.q μ := hHmem.ae_eq hHae
  let S : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => ‖Gr j z‖+‖Hr z‖
  have hSmeas (j : ℕ) : Measurable (S j) :=
    (continuous_norm.measurable.comp ((hGmem j).1.measurable_mk)).add
      (continuous_norm.measurable.comp (hHmem.1.measurable_mk))
  have hSmeasMem (j : ℕ) : MemLp (S j) p.q μ := by
    exact (hGrepMem j).norm.add hHrepMem.norm
  have hSpowInt (j : ℕ) : Integrable (fun z => ‖S j z‖ ^ p.val) μ := by
    simpa only [p.q_toReal] using
      (hSmeasMem j).integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hSbound (j : ℕ) : eLpNorm (S j) p.q μ ≤ ENNReal.ofReal (LG+LH) := by
    calc
      eLpNorm (S j) p.q μ ≤ eLpNorm (fun z => ‖Gr j z‖) p.q μ +
          eLpNorm (fun z => ‖Hr z‖) p.q μ :=
        eLpNorm_add_le (hGrepMem j).norm.1 hHrepMem.norm.1 p.q_one_lt.le
      _ = eLpNorm (Gr j) p.q μ + eLpNorm Hr p.q μ := by rw [eLpNorm_norm, eLpNorm_norm]
      _ = eLpNorm (G j) p.q μ + eLpNorm H p.q μ := by
        rw [eLpNorm_congr_ae (hGae j), eLpNorm_congr_ae hHae]
      _ ≤ ENNReal.ofReal LG + ENNReal.ofReal LH := add_le_add (hGnorm j) hHnorm
      _ = ENNReal.ofReal (LG+LH) := (ENNReal.ofReal_add hLG hLH).symm
  have hSrealBound (j : ℕ) : (eLpNorm (S j) p.q μ).toReal ≤ LG+LH := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hSbound j)
    simpa only [ENNReal.toReal_ofReal (add_nonneg hLG hLH)] using h
  let d : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun j z => G j z-H z
  have hdMem (j : ℕ) : MemLp (d j) p.q μ := (hGmem j).sub hHmem
  have hdInt (j : ℕ) : Integrable (fun z => ‖d j z‖ ^ p.val) μ := by
    simpa only [p.q_toReal] using (hdMem j).integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hdom (j : ℕ) : ∀ᵐ z ∂μ, ‖d j z‖ ≤ S j z := by
    filter_upwards [hGae j, hHae] with z hzG hzH
    have hs : S j z = ‖G j z‖+‖H z‖ := by
      change ‖Gr j z‖+‖Hr z‖ = ‖G j z‖+‖H z‖
      rw [← hzG, ← hzH]
    rw [hs]
    exact norm_sub_le _ _
  have hDensityMeas (j : ℕ) :
      AEStronglyMeasurable (fun z => PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (d j z) (S j z)) μ := by
    have hm : Measurable (fun z => (max (S j z) 0) ^ (2-p.val)) :=
      (Real.continuous_rpow_const (sub_nonneg.mpr hp.le)).measurable.comp
        ((continuous_id.max continuous_const).measurable.comp (hSmeas j))
    exact (((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 2)).measurable.comp_aemeasurable
      (hdMem j).1.norm.aemeasurable).div hm.aemeasurable).aestronglyMeasurable
  have hDensityBound (j : ℕ) : ∀ᵐ z ∂μ,
      PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (d j z) (S j z) ≤ ‖S j z‖ ^ p.val := by
    filter_upwards [hdom j] with z hz
    have hs : 0 ≤ S j z := (norm_nonneg _).trans hz
    change ‖d j z‖ ^ (2 : ℝ) / (max (S j z) 0) ^ (2-p.val) ≤ ‖S j z‖ ^ p.val
    rw [max_eq_left hs, Real.norm_of_nonneg hs]
    exact dr101_scalar_density_bound p _ _ (norm_nonneg _) hz
  have hDensityInt (j : ℕ) : Integrable
      (fun z => PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (d j z) (S j z)) μ :=
    (hSpowInt j).mono' (hDensityMeas j) (by
      filter_upwards [hDensityBound j] with z hz
      have hn : 0 ≤ PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (d j z) (S j z) :=
        div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (le_max_right _ _) _)
      simpa only [Real.norm_of_nonneg hn] using hz)
  have hweighted (j : ℕ) := PParabolic.Regularity.Internal.Resolutivity.weighted_holder μ p hp.le (d j) (S j)
    (hdMem j).1 (hSmeas j) (hdInt j) (hSpowInt j) (hdom j)
  have hDensityLeDefect (j : ℕ) : ∫ z,
      PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (d j z) (S j z) ∂μ ≤
        (∫ z, inner ℝ (PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) (G j z-H z) ∂μ) / c := by
    calc
      _ ≤ ∫ z, inner ℝ (PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) (G j z-H z) / c ∂μ := by
        apply integral_mono_ae (hDensityInt j) ((hdefInt j).div_const c)
        filter_upwards [hGae j, hHae] with z hzG hzH
        have hsum : S j z = ‖G j z‖+‖H z‖ := by
          change ‖Gr j z‖+‖Hr z‖ = ‖G j z‖+‖H z‖
          rw [← hzG, ← hzH]
        have hsumNonneg : 0 ≤ ‖G j z‖+‖H z‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
        have hB2 := (PParabolic.Equation.Internal.singular_weighted_monotonicity p hp.le hn 0 (G j z) (H z)).2
        simp only [PParabolic.Equation.Internal.regularizedFlux_zero_parameter] at hB2
        rw [← Real.rpow_two] at hB2
        simp only [NNReal.coe_zero, zero_add] at hB2
        have hB2' : c * PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (d j z) (S j z) ≤
            inner ℝ (PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) (G j z-H z) := by
          dsimp [c, d]
          rw [PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity, hsum, max_eq_left hsumNonneg]
          exact hB2
        exact (le_div_iff₀ hc).2 (by simpa only [mul_comm] using hB2')
      _ = (∫ z, inner ℝ (PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) (G j z-H z) ∂μ) / c := by
        rw [integral_div]
  let a : ℕ → ℝ := fun j => (eLpNorm (d j) p.q μ).toReal
  let upper : ℕ → ℝ := fun j =>
    ((∫ z, inner ℝ (PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) (G j z-H z) ∂μ) / c) *
      (LG+LH) ^ (2-p.val)
  have haNonneg (j : ℕ) : 0 ≤ a j := ENNReal.toReal_nonneg
  have hdefNonneg (j : ℕ) : 0 ≤
      ∫ z, inner ℝ (PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) (G j z-H z) ∂μ :=
    integral_nonneg fun z => PParabolic.Equation.Internal.pFlux_monotone p (G j z) (H z)
  have hupperNonneg (j : ℕ) : 0 ≤ upper j := by
    dsimp [upper]
    exact mul_nonneg (div_nonneg (hdefNonneg j) hc.le)
      (Real.rpow_nonneg (add_nonneg hLG hLH) _)
  have hAsq (j : ℕ) : a j ^ (2 : ℝ) ≤ upper j := by
    dsimp [a, upper, d]
    calc
      _ ≤ (∫ z, PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (d j z) (S j z) ∂μ) *
          (eLpNorm (S j) p.q μ).toReal ^ (2-p.val) := hweighted j
      _ ≤ ((∫ z, inner ℝ (PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z))
            (G j z-H z) ∂μ) / c) * (LG+LH) ^ (2-p.val) := by
        apply mul_le_mul (hDensityLeDefect j)
          (Real.rpow_le_rpow (by positivity) (hSrealBound j) (sub_nonneg.mpr hp.le))
          (Real.rpow_nonneg (eLpNorm (S j) p.q μ).toReal_nonneg _)
          (div_nonneg (hdefNonneg j) hc.le)
  have hupperLim : Tendsto upper atTop (𝓝 0) := by
    have hbase : Tendsto (fun j =>
        (∫ z, inner ℝ (PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) (G j z-H z) ∂μ) / c)
        atTop (𝓝 0) := by
      simpa only [zero_div] using hdefLim.div_const c
    dsimp [upper]
    simpa only [zero_mul] using hbase.mul_const ((LG+LH) ^ (2-p.val))
  have hasqrt : Tendsto (fun j => Real.sqrt (upper j)) atTop (𝓝 0) := by
    change Tendsto (Real.sqrt ∘ upper) atTop (𝓝 0)
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hupperLim
  have hrealLim : Tendsto a atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hasqrt
      (fun j => haNonneg j) (fun j => by
        exact Real.le_sqrt_of_sq_le (by
          calc
            a j ^ 2 = a j ^ (2 : ℝ) := (Real.rpow_two (a j)).symm
            _ ≤ upper j := hAsq j))
  have hnormEq (j : ℕ) : eLpNorm (d j) p.q μ = ENNReal.ofReal (lpNorm (d j) p.q μ) := by
    rw [← ENNReal.ofReal_toReal ((hdMem j).eLpNorm_ne_top), toReal_eLpNorm
      (hdMem j).aestronglyMeasurable]
  have hlp : Tendsto (fun j => lpNorm (d j) p.q μ) atTop (𝓝 0) := by
    apply hrealLim.congr'
    exact Eventually.of_forall fun j => by
      dsimp [a]
      exact toReal_eLpNorm (hdMem j).1
  have hfinal : Tendsto (fun j => ENNReal.ofReal (lpNorm (d j) p.q μ)) atTop (𝓝 0) := by
    change Tendsto (ENNReal.ofReal ∘ fun j => lpNorm (d j) p.q μ) atTop (𝓝 0)
    simpa only [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hlp
  exact hfinal.congr' (Eventually.of_forall fun j => (hnormEq j).symm)

private theorem dr101_flux_strong_tendsto {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {K : Set (PParabolic.Space n × ℝ)} {G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    {H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hG : ∀ j, MemLp (G j) p.q (volume.restrict K))
    (hH : MemLp H p.q (volume.restrict K))
    (hstrong : Tendsto (fun j => eLpNorm (fun z => G j z-H z) p.q
      (volume.restrict K)) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (fun z => PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z))
      p.dual.q (volume.restrict K)) atTop (𝓝 0) := by
  let μ := volume.restrict K
  let Z : ℕ → Lp (PParabolic.HilbertVec n) p.q μ := fun j => (hG j).toLp (G j)
  let z : Lp (PParabolic.HilbertVec n) p.q μ := hH.toLp H
  have hz : Tendsto Z atTop (𝓝 z) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun j => G j) hG H hH).2
    simpa only [← Pi.sub_apply] using hstrong
  obtain ⟨C,hC,hC27⟩ := PParabolic.Obstacle.Internal.strong_flux_C27 p
  have hshift := (hC27 hn (fun _ : ℕ => (0 : Lp (PParabolic.HilbertVec n) p.q μ)) Z
    0 z tendsto_const_nhds hz).2
  have hzero : PParabolic.Equation.Internal.pFluxLp p (0 : Lp (PParabolic.HilbertVec n) p.q μ) = 0 := by
    apply Lp.ext
    filter_upwards [PParabolic.Equation.Internal.coeFn_pFluxLp p (0 : Lp (PParabolic.HilbertVec n) p.q μ),
      Lp.coeFn_zero (PParabolic.HilbertVec n) p.q μ] with x hflux hz
    calc
      _ = PParabolic.Equation.pFlux p ((0 : Lp (PParabolic.HilbertVec n) p.q μ) x) := hflux
      _ = PParabolic.Equation.pFlux p (0 : PParabolic.HilbertVec n) := by
        rw [hz]
        simp only [Pi.zero_apply]
      _ = 0 := PParabolic.Equation.Internal.pFlux_zero p
      _ = (0 : Lp (PParabolic.HilbertVec n) p.q μ) x := hz.symm
  have hfluxClass : Tendsto (fun j => PParabolic.Equation.Internal.pFluxLp p (Z j)) atTop
      (𝓝 (PParabolic.Equation.Internal.pFluxLp p z)) := by
    simpa only [PParabolic.Obstacle.Internal.shiftedFluxLp, zero_add, hzero, sub_zero] using hshift
  have hfluxMem (j : ℕ) : MemLp (fun y => PParabolic.Equation.pFlux p (G j y)) p.dual.q μ :=
    PParabolic.Equation.Internal.memLp_pFlux p (hG j)
  have hfluxLimitMem : MemLp (fun y => PParabolic.Equation.pFlux p (H y)) p.dual.q μ :=
    PParabolic.Equation.Internal.memLp_pFlux p hH
  have hfluxSeqClass (j : ℕ) :
      (hfluxMem j).toLp (fun y => PParabolic.Equation.pFlux p (G j y)) = PParabolic.Equation.Internal.pFluxLp p (Z j) := by
    apply Lp.ext
    filter_upwards [(hfluxMem j).coeFn_toLp, PParabolic.Equation.Internal.coeFn_pFluxLp p (Z j),
      (hG j).coeFn_toLp] with y h1 h2 h3
    exact h1.trans ((congrArg (PParabolic.Equation.pFlux p) h3).symm.trans h2.symm)
  have hfluxLimitClass :
      hfluxLimitMem.toLp (fun y => PParabolic.Equation.pFlux p (H y)) = PParabolic.Equation.Internal.pFluxLp p z := by
    apply Lp.ext
    filter_upwards [hfluxLimitMem.coeFn_toLp, PParabolic.Equation.Internal.coeFn_pFluxLp p z,
      hH.coeFn_toLp] with y h1 h2 h3
    exact h1.trans ((congrArg (PParabolic.Equation.pFlux p) h3).symm.trans h2.symm)
  have hrawClass : Tendsto
      (fun j => (hfluxMem j).toLp (fun y => PParabolic.Equation.pFlux p (G j y))) atTop
      (𝓝 (hfluxLimitMem.toLp (fun y => PParabolic.Equation.pFlux p (H y)))) := by
    simpa only [hfluxSeqClass, hfluxLimitClass] using hfluxClass
  have hraw := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun j y => PParabolic.Equation.pFlux p (G j y)) hfluxMem (fun y => PParabolic.Equation.pFlux p (H y))
    hfluxLimitMem).1 hrawClass
  apply hraw.congr'
  filter_upwards [] with j
  apply eLpNorm_congr_ae
  filter_upwards [] with y
  rfl

/- The carrier theorem makes the globally glued gradient fields and their
local weak-solution structure explicit for the actual locally uniform limit. -/
private theorem dr101_carrier_core {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (hP : ∀ j, PParabolic.IsPParabolic p U (v j))
    (hlim : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      TendstoUniformlyOn v u atTop E) :
    PParabolic.IsPParabolic p U u ∧
    ∃ (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ j, PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U (v j) (G j)) ∧
      PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U u H ∧
      (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (v j) (G j)) ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u H ∧
      ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
        Tendsto (fun j => eLpNorm
          (fun z => PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) 1 (volume.restrict E))
          atTop (𝓝 0) := by
  have hb : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      ∃ M : ℝ, ∀ j, ∀ z ∈ E, |v j z| ≤ M := by
    intro E hE hEU
    exact dr101_local_uniform_bound hE hEU (fun j => (hP j).1) hlim
  obtain ⟨huP,G,H,hG,hH,hFlux⟩ :=
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.homogeneous_locally_uniform_limit_general hn p U hU v u hP hb hlim
  exact ⟨huP,G,H,hG,hH,
    (fun j => (hG j).1.coherent), hH.1.coherent, hFlux⟩

/-- Assuming `hu` and `hv` give weak solutions, there are raw gradient fields
whose zero-extended time convolutions converge strongly in value, gradient,
and flux. -/
private theorem DR101_convolution_coefficients {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u v : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsPParabolic p U u) (hv : PParabolic.IsPParabolic p U v)
    {C C' : Set (PParabolic.Space n × ℝ)} (hC : IsCompact C) (hC' : IsCompact C')
    (hCC' : C ⊆ C') (hC'U : C' ⊆ U) {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hc : Continuous κ) (hs : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hn : ∀ t, 0 ≤ κ t) (hi : ∫ t, κ t = 1) :
    ∃ G H, PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U u G ∧ PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U v H ∧
      let w := fun z => u z-v z
      let F := fun z => PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)
      let kh := fun h t : ℝ => h⁻¹*κ (t/h)
      let wh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) =>
        ∫ t : ℝ, kh h t*(U.indicator w) (z.1,z.2-t)
      let Gh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) =>
        ∫ t : ℝ, kh h t • (U.indicator (G-H)) (z.1,z.2-t)
      let Fh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) =>
        ∫ t : ℝ, kh h t • (U.indicator F) (z.1,z.2-t)
      (∀ h ∈ Ioo 0 h0,
        MemLp (wh h) p.q (volume.restrict C) ∧
        MemLp (Gh h) p.q (volume.restrict C) ∧
        MemLp (Fh h) p.dual.q (volume.restrict C)) ∧
      Tendsto (fun h => eLpNorm (fun z => wh h z-w z) p.q
        (volume.restrict C)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun h => eLpNorm (fun z => Gh h z-(G z-H z)) p.q
        (volume.restrict C)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun h => eLpNorm (fun z => Fh h z-F z) p.dual.q
        (volume.restrict C)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨G,hG⟩ := PParabolic.IsWeakSolution.Internal.exists_raw_homogeneous p U hU u hu.2
  obtain ⟨H,hH⟩ := PParabolic.IsWeakSolution.Internal.exists_raw_homogeneous p U hU v hv.2
  refine ⟨G,H,hG,hH,?_⟩
  simpa only [Pi.sub_apply] using
    hG.1.difference_convolution_coefficients hU hH.1 hC hC' hCC' hC'U
      hh0 hbuffer hc hs hks hn hi

/-- Assuming the raw homogeneous equations `hG` and `hH`, the difference of the
value and flux fields satisfies the space-time distributional difference
equation. -/
private theorem DR101_original_difference_equation {n : ℕ} {p : PParabolic.Exponent}
    {V : Set (PParabolic.Space n × ℝ)} {u v : PParabolic.Space n × ℝ → ℝ}
    {G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hG : PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p V u G) (hH : PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p V v H) :
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule V,
      Integrable (fun z => -(u z-v z) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
        inner ℝ (PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) (volume.restrict V) ∧
      (∫ z, -(u z-v z) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
        inner ℝ (PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) ∂volume.restrict V) = 0 := by
  intro φ
  have hGu := hG.2 φ
  have hHv := hH.2 φ
  have hpoint : (fun z => -(u z-v z) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
      inner ℝ (PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) =
      (fun z => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z - PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ.val z) := by
    funext z
    simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, inner_sub_left]
    ring_nf
  refine ⟨?_, ?_⟩
  · rw [hpoint]
    exact hGu.1.sub hHv.1
  · calc
      _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z -
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ.val z ∂volume.restrict V := by
            apply integral_congr_ae
            exact Eventually.of_forall (fun z => congrFun hpoint z)
      _ = (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict V) -
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ.val z ∂volume.restrict V) :=
            integral_sub hGu.1 hHv.1
      _ = 0 := by rw [hGu.2, hHv.2]; ring

/-- Assuming `hu` and `hv` give weak solutions and the stated compact and cutoff
conditions, the localized convolutions satisfy the homogeneous difference
equation on the inner collar. -/
private theorem DR101_convolution_equation {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u v : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsPParabolic p U u) (hv : PParabolic.IsPParabolic p U v)
    {V : Set (PParabolic.Space n × ℝ)} (hV : IsOpen V)
    (hVcompact : IsCompact (closure V)) (hVsub : closure V ⊆ U)
    {C C' : Set (PParabolic.Space n × ℝ)} (hC : IsCompact C) (hC' : IsCompact C')
    (hCC' : C ⊆ C') (hC'V : C' ⊆ V) {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) κ) (hs : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hn : ∀ t, 0 ≤ κ t) (hi : ∫ t, κ t = 1) :
    ∃ G H, PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p V u G ∧ PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p V v H ∧
      (∀ h ∈ Ioo 0 h0,
        let wh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) =>
          ∫ t : ℝ, (h⁻¹*κ (t/h))*(V.indicator (fun z => u z-v z)) (z.1,z.2-t)
        let dh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) =>
          ∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*(V.indicator (fun z => u z-v z)) (z.1,z.2-t)
        MemLp (dh h) ∞ (volume.restrict C) ∧
        ∀ᵐ z ∂volume.restrict C,
          HasDerivAt (fun t => wh h (z.1,t)) (dh h z) z.2) ∧
      (∀ h ∈ Ioo 0 h0,
      let w := fun z => u z-v z
      let kh := fun h t : ℝ => h⁻¹*κ (t/h)
      let Fh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) =>
        ∫ s : ℝ, kh h s • (V.indicator (fun z => PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)))
          (z.1,z.2-s)
      let dh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) =>
        ∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*(V.indicator w) (z.1,z.2-t)
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule (interior C),
        Integrable (fun z => dh h z*φ.val z+
          inner ℝ (Fh h z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) (volume.restrict C) ∧
        (∫ z in C, dh h z*φ.val z+
          inner ℝ (Fh h z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) = 0) := by
  obtain ⟨G,hG⟩ := PParabolic.IsWeakSolution.Internal.exists_raw_homogeneous p U hU u hu.2
  obtain ⟨H,hH⟩ := PParabolic.IsWeakSolution.Internal.exists_raw_homogeneous p U hU v hv.2
  have hVU : V ⊆ U := subset_closure.trans hVsub
  let hGV := dr101_rawHomogeneous_restrict hG hVU
  let hHV := dr101_rawHomogeneous_restrict hH hVU
  have hboundOn (f : PParabolic.Space n × ℝ → ℝ) (hf : ContinuousOn f (closure V)) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ z, z ∈ closure V → |f z| ≤ M := by
    have himage : BddAbove ((fun z : PParabolic.Space n × ℝ => |f z|) '' closure V) :=
      hVcompact.bddAbove_image hf.abs
    obtain ⟨B,hB⟩ := himage
    refine ⟨max 0 B, le_max_left _ _, ?_⟩
    intro z hz
    exact le_trans (hB ⟨z,hz,rfl⟩) (le_max_right _ _)
  obtain ⟨Mu,hMuneg,hMu⟩ := hboundOn u (hu.1.mono hVsub)
  obtain ⟨Mv,hMvneg,hMv⟩ := hboundOn v (hv.1.mono hVsub)
  let M := max Mu Mv
  let Cshift := M+1
  have hMnonneg : 0 ≤ M := le_trans hMuneg (le_max_left Mu Mv)
  have hCpos : 0 < Cshift := by dsimp [Cshift]; linarith
  have hMleC : M ≤ Cshift := by dsimp [Cshift]; linarith
  have huBound : ∀ᵐ z ∂volume.restrict V,
      0 ≤ u z+Cshift ∧ u z+Cshift ≤ 2*Cshift := by
    apply (ae_restrict_iff' hV.measurableSet).2
    filter_upwards [] with z hz
    have habs := hMu z (subset_closure hz)
    rw [abs_le] at habs
    constructor <;> dsimp [Cshift] <;> linarith [hMleC, le_max_left Mu Mv]
  have hvBound : ∀ᵐ z ∂volume.restrict V,
      0 ≤ v z+Cshift ∧ v z+Cshift ≤ 2*Cshift := by
    apply (ae_restrict_iff' hV.measurableSet).2
    filter_upwards [] with z hz
    have habs := hMv z (subset_closure hz)
    rw [abs_le] at habs
    constructor <;> dsimp [Cshift] <;> linarith [hMleC, le_max_right Mu Mv]
  let hUSup := dr101_rawHomogeneous_add_const_supersolution hGV Cshift
  let hVSup := dr101_rawHomogeneous_add_const_supersolution hHV Cshift
  obtain ⟨μ,ν,hμl,hμr,hνl,hνr,hμrep,hνrep,htransport⟩ :=
    PParabolic.IsWeakSupersolutionWith.Internal.difference_convolution_transport hV
      hUSup hVSup (M := 2*Cshift) (by positivity) huBound hvBound hC hC' hCC' hC'V
      hh0 hbuffer hc hs hks hn hi
  have huZeroRep (φ : PParabolic.Analysis.smoothTestSubmodule V) :
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => u z+Cshift) G φ.val z ∂volume.restrict V) =
        ∫ z : V, φ.val z.val ∂(0 : Measure V) := by
    calc
      _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict V :=
        dr101_integral_weakIntegrand_add_const_open u G φ Cshift
      _ = 0 := (hGV.2 φ).2
      _ = _ := by simp
  have hvZeroRep (φ : PParabolic.Analysis.smoothTestSubmodule V) :
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => v z+Cshift) H φ.val z ∂volume.restrict V) =
        ∫ z : V, φ.val z.val ∂(0 : Measure V) := by
    calc
      _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ.val z ∂volume.restrict V :=
        dr101_integral_weakIntegrand_add_const_open v H φ Cshift
      _ = 0 := (hHV.2 φ).2
      _ = _ := by simp
  have hμzero : μ = 0 :=
    PParabolic.IsWeakSupersolutionWith.Internal.original_measure_eq hV hUSup μ 0 hμl hμr
      inferInstance inferInstance hμrep huZeroRep
  have hνzero : ν = 0 :=
    PParabolic.IsWeakSupersolutionWith.Internal.original_measure_eq hV hVSup ν 0 hνl hνr
      inferInstance inferInstance hνrep hvZeroRep
  refine ⟨G,H,hGV,hHV,?_,?_⟩
  · intro h hh
    obtain ⟨_hEnergy,_hwh,hdh,_hbound,hderiv,_htests⟩ := htransport h hh
    have hindicator :
        V.indicator (fun z => (u z+Cshift)-(v z+Cshift)) =
          V.indicator (fun z => u z-v z) := by
      funext z
      by_cases hz : z ∈ V <;> simp [hz]
    have hwhEq (z : PParabolic.Space n × ℝ) :
        (∫ t : ℝ, (h⁻¹*κ (t/h))*
          (V.indicator (fun z => (u z+Cshift)-(v z+Cshift))) (z.1,z.2-t)) =
        ∫ t : ℝ, (h⁻¹*κ (t/h))*
          (V.indicator (fun z => u z-v z)) (z.1,z.2-t) := by
      apply integral_congr_ae
      filter_upwards [] with t
      rw [hindicator]
    have hdhEq (z : PParabolic.Space n × ℝ) :
        (∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*
          (V.indicator (fun z => (u z+Cshift)-(v z+Cshift))) (z.1,z.2-t)) =
        ∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*
          (V.indicator (fun z => u z-v z)) (z.1,z.2-t) := by
      apply integral_congr_ae
      filter_upwards [] with t
      rw [hindicator]
    have hMem : MemLp
        (fun z => ∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*
          (V.indicator (fun z => u z-v z)) (z.1,z.2-t)) ∞ (volume.restrict C) := by
      have heq : (fun z => ∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*
          (V.indicator (fun z => (u z+Cshift)-(v z+Cshift))) (z.1,z.2-t)) =ᵐ[volume.restrict C]
          (fun z => ∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*
            (V.indicator (fun z => u z-v z)) (z.1,z.2-t)) :=
        Eventually.of_forall hdhEq
      refine ⟨hdh.1.congr heq,?_⟩
      have hnormEq : eLpNorm
          (fun z => ∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*
            (V.indicator (fun z => (u z+Cshift)-(v z+Cshift))) (z.1,z.2-t))
          ∞ (volume.restrict C) =
        eLpNorm
          (fun z => ∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*
            (V.indicator (fun z => u z-v z)) (z.1,z.2-t))
          ∞ (volume.restrict C) := eLpNorm_congr_ae heq
      rw [← hnormEq]
      exact hdh.2
    have hDeriv : ∀ᵐ z ∂volume.restrict C,
        HasDerivAt
          (fun t => ∫ s : ℝ, (h⁻¹*κ (s/h))*
            (V.indicator (fun z => u z-v z)) (z.1,t-s))
          (∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h)*
            (V.indicator (fun z => u z-v z)) (z.1,z.2-s)) z.2 := by
      filter_upwards [hderiv] with z hz
      have hfun : (fun t => ∫ s : ℝ, (h⁻¹*κ (s/h))*
          (V.indicator (fun z => (u z+Cshift)-(v z+Cshift))) (z.1,t-s)) =ᶠ[𝓝 z.2]
          (fun t => ∫ s : ℝ, (h⁻¹*κ (s/h))*
            (V.indicator (fun z => u z-v z)) (z.1,t-s)) :=
        Eventually.of_forall fun t => hwhEq (z.1,t)
      have hz' := hz.congr_of_eventuallyEq hfun.symm
      simpa only [hdhEq z] using hz'
    exact ⟨hMem,hDeriv⟩
  · intro h hh
    dsimp only
    obtain ⟨_hEnergy,_hwh,_hdh,_hbound,_hderiv,htests⟩ := htransport h hh
    intro φ
    obtain ⟨hInt,_hIntMu,_hIntNu,hEq⟩ := htests φ
    have hμConv :
      Measure.map (fun z : V × ℝ => (z.1.val.1,z.1.val.2+z.2))
        (μ.prod ((volume : Measure ℝ).withDensity
          (fun t => ENNReal.ofReal (h⁻¹*κ (t/h))))) = 0 := by
      rw [hμzero]
      simp
    have hνConv :
      Measure.map (fun z : V × ℝ => (z.1.val.1,z.1.val.2+z.2))
        (ν.prod ((volume : Measure ℝ).withDensity
          (fun t => ENNReal.ofReal (h⁻¹*κ (t/h))))) = 0 := by
      rw [hνzero]
      simp
    have hindicator :
      V.indicator (fun z => (u z+Cshift)-(v z+Cshift)) =
        V.indicator (fun z => u z-v z) := by
      funext z
      by_cases hz : z ∈ V <;> simp [hz]
    have hdhEq (z : PParabolic.Space n × ℝ) :
      (∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*
          (V.indicator (fun y => (u y+Cshift)-(v y+Cshift))) (z.1,z.2-t)) =
        ∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*
          (V.indicator (fun y => u y-v y)) (z.1,z.2-t) := by
      apply integral_congr_ae
      filter_upwards [] with t
      rw [hindicator]
    have hInt' : Integrable (fun z =>
      (∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*
        (V.indicator (fun y => u y-v y)) (z.1,z.2-t))*φ.val z+
      inner ℝ
        (∫ s : ℝ, (h⁻¹*κ (s/h)) •
          (V.indicator (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y))) (z.1,z.2-s))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) (volume.restrict C) := by
      apply hInt.congr
      filter_upwards [] with z
      rw [hdhEq]
    refine ⟨hInt',?_⟩
    dsimp only at hEq ⊢
    rw [hindicator] at hEq
    rw [hμConv,hνConv] at hEq
    simpa using hEq

private theorem dr101_convolution_slice_weak_gradient {n : ℕ} {p : PParabolic.Exponent}
    {V : Set (PParabolic.Space n × ℝ)} (_hV : IsOpen V)
    {u v : PParabolic.Space n × ℝ → ℝ} {G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hG : PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p V u G) (hH : PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p V v H)
    {C C' : Set (PParabolic.Space n × ℝ)} {h0 : ℝ} (hh0 : 0 < h0)
    (hC'V : C' ⊆ V)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) κ) (hs : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hκnonneg : ∀ t, 0 ≤ κ t)
    (hκint : ∫ t, κ t = 1)
    {h : ℝ} (hh : h ∈ Ioo 0 h0)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDc : IsCompact (closure D))
    {a b : ℝ} (hab : a < b)
    (hQ : closure D ×ˢ Icc a b ⊆ C) :
    let w := fun z => u z-v z
    let kh := fun h t : ℝ => h⁻¹*κ (t/h)
    let wh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) =>
      ∫ t : ℝ, kh h t*(V.indicator w) (z.1,z.2-t)
    let Gh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) =>
      ∫ t : ℝ, kh h t • (V.indicator (G-H)) (z.1,z.2-t)
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => wh h (x,t)) (fun x i => Gh h (x,t) i) := by
  dsimp only
  let w : PParabolic.Space n × ℝ → ℝ := fun z => u z-v z
  let a' : ℝ := a-h0
  let b' : ℝ := b+h0
  have hab' : a' < b' := by dsimp [a',b']; linarith [hab,hh0]
  have hExpanded : closure D ×ˢ Icc a' b' ⊆ V := by
    have hbuf := PParabolic.Regularity.Internal.LocalEnergy.Weak.time_buffer_expanded_cylinder hab hh0.le hQ hbuffer
    exact hbuf.trans hC'V
  have hEnergy : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p V w (G-H) := hG.1.sub hH.1
  have hDenergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a' b' w (G-H) :=
    hEnergy.2.2 D hD hDc a' b' hab' hExpanded
  let k : ℝ → ℝ := fun s => h⁻¹*κ (s/h)
  have hk : Continuous k :=
    (PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_probability_data hc.continuous hs hκnonneg hκint hh.1).1
  have hkc : HasCompactSupport k :=
    (PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_probability_data hc.continuous hs hκnonneg hκint hh.1).2.1
  have hks' : Function.support k ⊆ Icc (-h) h :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.scaledCompactKernel_support_subset hh.1 hks
  have hbase (t : ℝ) :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.source_time_convolution_vector_weakGradient
      (hDc.isBounded.subset subset_closure) hDenergy hk hkc t
  have hloc : ∀ x ∈ D, ∀ t ∈ Ioo a b,
      (∫ s : ℝ, k s * (V.indicator w) (x,t-s)) =
        ∫ s : ℝ, k s • ((univ ×ˢ Ioo a' b').indicator w) (x,t-s) := by
    intro x hx t ht
    simpa only [smul_eq_mul] using
      PParabolic.Regularity.Internal.LocalEnergy.Weak.time_convolution_source_cylinder_locality hExpanded hh hks' w hx ht
  have hlocG : ∀ x ∈ D, ∀ t ∈ Ioo a b,
      (∫ s : ℝ, k s • (V.indicator (G-H)) (x,t-s)) =
        ∫ s : ℝ, k s • ((univ ×ˢ Ioo a' b').indicator (G-H)) (x,t-s) := by
    intro x hx t ht
    exact PParabolic.Regularity.Internal.LocalEnergy.Weak.time_convolution_source_cylinder_locality hExpanded hh hks' (G-H) hx ht
  have hlocW : ∀ x ∈ D, ∀ t ∈ Ioo a b,
      (∫ s : ℝ, k s * PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a' b' w (x,t-s)) =
        ∫ s : ℝ, k s * (V.indicator w) (x,t-s) := by
    intro x hx t ht
    simpa only [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension, smul_eq_mul] using
      (hloc x hx t ht).symm
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hW := hbase t
  apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hW))
  · filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    exact hlocW x hx t ht
  · intro i
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    exact congrArg (fun q : PParabolic.HilbertVec n => q i) (hlocG x hx t ht).symm

/-- Assuming `hu` and `hv` give weak solutions on `U`, the compact containment
and cutoff conditions yield raw gradient fields whose localized convolutions
satisfy the weak difference equation and converge in value, gradient, and
flux. -/
private theorem DR101_convolution_node_bundle {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u v : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsPParabolic p U u) (hv : PParabolic.IsPParabolic p U v)
    {V : Set (PParabolic.Space n × ℝ)} (hV : IsOpen V)
    (hVcompact : IsCompact (closure V)) (hVsub : closure V ⊆ U)
    {C C' : Set (PParabolic.Space n × ℝ)} (hC : IsCompact C) (hC' : IsCompact C')
    (hCC' : C ⊆ C') (hC'V : C' ⊆ V) {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) κ) (hs : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hn : ∀ t, 0 ≤ κ t) (hi : ∫ t, κ t = 1) :
    ∃ G H, PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p V u G ∧ PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p V v H ∧
      MemLp (fun z => u z-v z) p.q (volume.restrict C') ∧
      MemLp (fun z => G z-H z) p.q (volume.restrict C') ∧
      MemLp (fun z => PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)) p.dual.q (volume.restrict C') ∧
      MemLp (fun z => u z-v z) 2 (volume.restrict C') ∧
      (∀ h ∈ Ioo 0 h0,
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule (interior C),
          Integrable (fun z =>
            (∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*(V.indicator (fun y => u y-v y)) (z.1,z.2-t))*φ.val z+
            inner ℝ
              (∫ s : ℝ, (h⁻¹*κ (s/h)) •
                (V.indicator (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y))) (z.1,z.2-s))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) (volume.restrict C) ∧
          (∫ z in C,
            (∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*(V.indicator (fun y => u y-v y)) (z.1,z.2-t))*φ.val z+
            inner ℝ
              (∫ s : ℝ, (h⁻¹*κ (s/h)) •
                (V.indicator (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y))) (z.1,z.2-s))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) = 0) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule V,
        Integrable (fun z => -(u z-v z) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          inner ℝ (PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) (volume.restrict V) ∧
        (∫ z, -(u z-v z) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          inner ℝ (PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) ∂volume.restrict V) = 0) ∧
      let w := fun z => u z-v z
      let F := fun z => PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)
      let kh := fun h t : ℝ => h⁻¹*κ (t/h)
      let wh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) =>
        ∫ t : ℝ, kh h t*(V.indicator w) (z.1,z.2-t)
      let Gh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) =>
        ∫ t : ℝ, kh h t • (V.indicator (G-H)) (z.1,z.2-t)
      let Fh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) =>
        ∫ t : ℝ, kh h t • (V.indicator F) (z.1,z.2-t)
      (∀ h ∈ Ioo 0 h0,
        MemLp (wh h) p.q (volume.restrict C) ∧
        MemLp (Gh h) p.q (volume.restrict C) ∧
        MemLp (Fh h) p.dual.q (volume.restrict C)) ∧
      Tendsto (fun h => eLpNorm (fun z => wh h z-w z) p.q
        (volume.restrict C)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun h => eLpNorm (fun z => wh h z-w z) 2
        (volume.restrict C)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun h => eLpNorm (fun z => Gh h z-(G z-H z)) p.q
        (volume.restrict C)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun h => eLpNorm (fun z => Fh h z-F z) p.dual.q
        (volume.restrict C)) (𝓝[>] 0) (𝓝 0) ∧
      (∀ h ∈ Ioo 0 h0,
        let dh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) =>
          ∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*(V.indicator w) (z.1,z.2-t)
        MemLp (dh h) ∞ (volume.restrict C) ∧
        MemLp (dh h) 2 (volume.restrict C) ∧
        MemLp (dh h) p.q (volume.restrict C) ∧
        MemLp (dh h) p.dual.q (volume.restrict C) ∧
        (∃ L : Lp ℝ p.q (volume.restrict C) →L[ℝ] ℝ,
          ∀ f, (hf : MemLp f p.q (volume.restrict C)) →
            L (hf.toLp f) = ∫ z, dh h z*f z ∂volume.restrict C) ∧
        ∀ᵐ z ∂volume.restrict C,
          HasDerivAt (fun t => wh h (z.1,t)) (dh h z) z.2) ∧
      ∀ h ∈ Ioo 0 h0, ∀ (D : Set (PParabolic.Space n)), IsOpen D →
        IsCompact (closure D) → ∀ a b : ℝ, a < b →
        closure D ×ˢ Icc a b ⊆ C →
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b (wh h) (Gh h) ∧
          ∀ᵐ t ∂volume.restrict (Ioo a b),
            ∃ q : PParabolic.FunctionSpaces.W1pFunction D p.q,
              q.toFun = (fun x => ∫ s : ℝ, (h⁻¹*κ (s/h)) *
                (V.indicator (fun y => u y-v y)) (x,t-s)) ∧
              q.grad = (fun x i => (∫ s : ℝ, (h⁻¹*κ (s/h)) •
                (V.indicator (G-H) (x,t-s))) i) := by
  obtain ⟨G,H,hG,hH,hDerivative,hEquation⟩ := DR101_convolution_equation hU hu hv hV
    hVcompact hVsub hC hC' hCC' hC'V hh0 hbuffer hc hs hks hn hi
  have hCoefficients := hG.1.difference_convolution_coefficients
    hV hH.1 hC hC' hCC' hC'V hh0 hbuffer hc.continuous hs hks hn hi
  obtain ⟨huMem,huGradMem⟩ := hG.1.memLp_compact hV hC' hC'V
  obtain ⟨hvMem,hvGradMem⟩ := hH.1.memLp_compact hV hC' hC'V
  have hwMem : MemLp (fun z => u z-v z) p.q (volume.restrict C') := by
    change MemLp (u-v) p.q (volume.restrict C')
    exact huMem.sub hvMem
  have hgradMem : MemLp (fun z => G z-H z) p.q (volume.restrict C') :=
    huGradMem.sub hvGradMem
  have hfluxMem : MemLp (fun z => PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z))
      p.dual.q (volume.restrict C') := by
    have hfun : (fun z => PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)) =
        (fun z => PParabolic.Equation.pFlux p (G z))-(fun z => PParabolic.Equation.pFlux p (H z)) := by
      funext z
      rfl
    rw [hfun]
    simpa only [PParabolic.Exponent.dual_q] using
      (PParabolic.Equation.Internal.memLp_pFlux p huGradMem).sub (PParabolic.Equation.Internal.memLp_pFlux p hvGradMem)
  have hwcont : ContinuousOn (fun z => u z-v z) (closure V) :=
    (hu.1.mono hVsub).sub (hv.1.mono hVsub)
  have hWrange : BddAbove ((fun z : PParabolic.Space n × ℝ => |u z-v z|) '' closure V) :=
    hVcompact.bddAbove_image hwcont.abs
  obtain ⟨B,hB⟩ := hWrange
  let M : ℝ := max 0 B
  have hWbound : ∀ z ∈ C', ‖u z-v z‖ ≤ M := by
    intro z hz
    rw [Real.norm_eq_abs]
    exact (hB ⟨z,subset_closure (hC'V hz),rfl⟩).trans (le_max_right 0 B)
  have hWmeasV : AEStronglyMeasurable (fun z => u z-v z) (volume.restrict V) :=
    ((hu.1.sub hv.1).mono (subset_closure.trans hVsub)).aestronglyMeasurable hV.measurableSet
  have hWmeasC : AEStronglyMeasurable (fun z => u z-v z) (volume.restrict C') :=
    hWmeasV.mono_measure (Measure.restrict_mono hC'V le_rfl)
  let : IsFiniteMeasure (volume.restrict C') :=
    isFiniteMeasure_restrict.mpr hC'.measure_lt_top.ne
  have hWboundAE : ∀ᵐ z ∂volume.restrict C', ‖u z-v z‖ ≤ M := by
    filter_upwards [ae_restrict_mem hC'.measurableSet] with z hz
    exact hWbound z hz
  have hWtop : MemLp (fun z => u z-v z) ∞ (volume.restrict C') :=
    MemLp.of_bound hWmeasC (max 0 B) hWboundAE
  let two : PParabolic.Exponent := ⟨2,by norm_num⟩
  have hWtwo : MemLp (fun z => u z-v z) 2 (volume.restrict C') := by
    simpa only [two,PParabolic.Exponent.q,ENNReal.ofReal_ofNat] using hWtop.mono_exponent le_top
  obtain ⟨_,hL2⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.compact_time_convolution_memLp_tendsto two hC hC'
    hCC' hC'V hh0 hbuffer hc.continuous hs hks hn hi
    (by simpa only [two,PParabolic.Exponent.q,ENNReal.ofReal_ofNat] using hWtwo)
  have hL2' : Tendsto (fun h => eLpNorm (fun z =>
      (∫ t : ℝ, (h⁻¹*κ (t/h))*(V.indicator (fun y => u y-v y)) (z.1,z.2-t))-
        (u z-v z)) 2 (volume.restrict C)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [two,PParabolic.Exponent.q,ENNReal.ofReal_ofNat,smul_eq_mul] using hL2
  let : IsFiniteMeasure (volume.restrict C) :=
    isFiniteMeasure_restrict.mpr hC.measure_lt_top.ne
  have hOriginalDifference := DR101_original_difference_equation hG hH
  refine ⟨G,H,hG,hH,hwMem,hgradMem,hfluxMem,hWtwo,hEquation,
    hOriginalDifference,?_⟩
  rcases hCoefficients with ⟨hMembership,hValue,hGradient,hFlux⟩
  refine ⟨hMembership,hValue,hL2',hGradient,hFlux,?_ ,?_⟩
  · intro h hh
    obtain ⟨hTop,hderiv⟩ := hDerivative h hh
    have hDual : MemLp
        (fun z => ∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*
          (V.indicator (fun y => u y-v y)) (z.1,z.2-t)) p.dual.q
        (volume.restrict C) := hTop.mono_exponent le_top
    have hPairing :
        ∃ L : Lp ℝ p.q (volume.restrict C) →L[ℝ] ℝ,
          ∀ f, (hf : MemLp f p.q (volume.restrict C)) →
            L (hf.toLp f) = ∫ z,
              (∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*
                (V.indicator (fun y => u y-v y)) (z.1,z.2-t))*f z
              ∂volume.restrict C := by
      let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
      let P := (ContinuousLinearMap.mul ℝ ℝ).lpPairing
        (volume.restrict C) p.dual.q p.q
      let L : Lp ℝ p.q (volume.restrict C) →L[ℝ] ℝ :=
        P (hDual.toLp (fun z => ∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*
          (V.indicator (fun y => u y-v y)) (z.1,z.2-t)))
      refine ⟨L,?_⟩
      intro f hf
      change P (hDual.toLp (fun z => ∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*
        (V.indicator (fun y => u y-v y)) (z.1,z.2-t))) (hf.toLp f) = _
      rw [ContinuousLinearMap.lpPairing_eq_integral]
      apply integral_congr_ae
      filter_upwards [hDual.coeFn_toLp, hf.coeFn_toLp] with z hdh hfz
      change (hDual.toLp (fun z => ∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*
          (V.indicator (fun y => u y-v y)) (z.1,z.2-t))) z * (hf.toLp f) z = _
      rw [hdh,hfz]
    exact ⟨hTop,hTop.mono_exponent le_top,hTop.mono_exponent le_top,
      hDual,hPairing,hderiv⟩
  ·
    intro h hh D hD hDc a b hab hQ
    have hweak := dr101_convolution_slice_weak_gradient hV hG hH hh0 hC'V
      hbuffer hc hs hks hn hi hh hD hDc hab hQ
    have hν : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤ volume.restrict C := by
      rw [show PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b = volume.restrict (D ×ˢ Ioo a b) from
        Measure.prod_restrict D (Ioo a b)]
      apply Measure.restrict_mono
      · rintro ⟨x,t⟩ ⟨hx,ht⟩
        exact hQ ⟨subset_closure hx,ht.1.le,ht.2.le⟩
      · exact le_rfl
    have hEnergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b
        (fun z => ∫ s : ℝ, (h⁻¹*κ (s/h)) *
          (V.indicator (fun y => u y-v y)) (z.1,z.2-s))
        (fun z => ∫ s : ℝ, (h⁻¹*κ (s/h)) •
          (V.indicator (G-H) (z.1,z.2-s)) ) :=
      ⟨(hMembership h hh).1.mono_measure hν,
       (hMembership h hh).2.1.mono_measure hν,hweak⟩
    have hBoundedD : Bornology.IsBounded D := hDc.isBounded.subset subset_closure
    let : IsFiniteMeasure (volume.restrict D) :=
      isFiniteMeasure_restrict.mpr hBoundedD.measure_lt_top.ne
    let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
      inferInstanceAs (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
    have hValueSections := PParabolic.Analysis.Internal.ae_memLp_sections p hEnergy.value_memLp
    have hGradientSections := PParabolic.Analysis.Internal.ae_memLp_sections p hEnergy.gradient_memLp
    refine ⟨hEnergy,?_⟩
    filter_upwards [hValueSections,hGradientSections,hEnergy.weakGradient]
      with t hVt hGt hWt
    refine ⟨{
      toFun := fun x => ∫ s : ℝ, (h⁻¹*κ (s/h)) *
        (V.indicator (fun y => u y-v y)) (x,t-s)
      grad := fun x i => (∫ s : ℝ, (h⁻¹*κ (s/h)) •
        (V.indicator (G-H) (x,t-s))) i
      memLp := hVt
      gradMemLp := fun i => hGt.eval_piLp i
      hasWeakGradient := hWt },?_,?_⟩
    · rfl
    · funext x
      funext i
      rfl

/-- Assuming `hP`, `hlim`, and raw gradient fields `hG`, the gradients have a
uniform energy bound on the compact set `K`. -/
private theorem dr101_uniform_gradient_power_envelope {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (hP : ∀ j, PParabolic.IsPParabolic p U (v j))
    (hlim : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      TendstoUniformlyOn v u atTop E)
    {G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hG : ∀ j, PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U (v j) (G j))
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ j, (∫ z in K, ‖G j z‖ ^ p.val) ≤ A := by
  obtain ⟨V,hV,hKV,hVcompact,hVsub⟩ :=
    dr101_exists_compact_open_neighborhood hU hK hKU
  obtain ⟨M,hM⟩ := dr101_local_uniform_bound hVcompact hVsub
    (fun j => (hP j).1) hlim
  let C : ℝ := max M 0+1
  have hCpos : 0 < C := by dsimp [C]; linarith [le_max_right M 0]
  have hMleC : M ≤ C := by dsimp [C]; linarith [le_max_left M 0]
  have hVU : V ⊆ U := subset_closure.trans hVsub
  have hsuper (j : ℕ) :
      PParabolic.IsWeakSupersolutionWith p V (fun z => v j z+C) (G j) := by
    exact dr101_rawHomogeneous_add_const_supersolution
      (dr101_rawHomogeneous_restrict (hG j) hVU) C
  have hbound (j : ℕ) : ∀ᵐ z ∂volume.restrict V,
      0 ≤ v j z+C ∧ v j z+C ≤ 2*C := by
    apply (ae_restrict_iff' hV.measurableSet).2
    filter_upwards [] with z hz
    have habs := hM j z (subset_closure hz)
    rw [abs_le] at habs
    constructor <;> dsimp [C] <;> linarith [hMleC,le_max_right M 0]
  obtain ⟨A,hA,hEnergy⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_bounded_gradient_power_compact p V hV (2*C) K hK hKV
  refine ⟨A,hA,?_⟩
  intro j
  obtain ⟨_hIntegrable,hbound⟩ := hEnergy (fun z => v j z+C) (G j)
    (hsuper j) (hbound j)
  exact hbound

private theorem DR101_gradient {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (hP : ∀ j, PParabolic.IsPParabolic p U (v j))
    (hlim : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      TendstoUniformlyOn v u atTop E) :
    PParabolic.IsPParabolic p U u ∧
    ∃ (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ j, PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U (v j) (G j)) ∧
      PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U u H ∧
      (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (v j) (G j)) ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u H ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
        Tendsto (fun j => eLpNorm (fun z => G j z-H z) p.q (volume.restrict K))
          atTop (𝓝 0)) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
        Tendsto (fun ij : ℕ × ℕ =>
          eLpNorm (fun z => G ij.1 z-G ij.2 z) p.q (volume.restrict K))
          (atTop ×ˢ atTop) (𝓝 0)) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
        ∃ A : ℝ, 0 ≤ A ∧ ∀ j, (∫ z in K, ‖G j z‖ ^ p.val) ≤ A) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
        ∃ B : ℝ, 0 ≤ B ∧ ∀ i j,
          (∫ z in K, (‖G i z‖+‖G j z‖) ^ p.val) ≤ B) ∧
      ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U → ∀ i j,
        (∀ _hp : 2 ≤ p.val,
          ((2 : ℝ) ^ (2-p.val) / (p.val-1)) *
            (∫ z in K, ‖G i z-G j z‖ ^ p.val) ≤
              ∫ z in K, inner ℝ (PParabolic.Equation.pFlux p (G i z)-PParabolic.Equation.pFlux p (G j z)) (G i z-G j z)) ∧
        (∀ _hp : p.val < 2,
          ((p.val-1) * (2 : ℝ) ^ ((p.val-2)/2)) *
            (∫ z in K, PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (G i z-G j z)
              (‖G i z‖+‖G j z‖)) ≤
              ∫ z in K, inner ℝ (PParabolic.Equation.pFlux p (G i z)-PParabolic.Equation.pFlux p (G j z)) (G i z-G j z) ∧
          (∀ z, ‖G i z‖+‖G j z‖=0 →
            PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (G i z-G j z) (‖G i z‖+‖G j z‖)=0)) ∧
        (∀ _hp : p.val < 2,
          (∫ z in K, ‖G i z-G j z‖ ^ p.val) ≤
            (∫ z in K, PParabolic.Regularity.Internal.Resolutivity.weightedHolderDensity p (G i z-G j z)
              (‖G i z‖+‖G j z‖)) ^ (p.val/2) *
            (∫ z in K, (‖G i z‖+‖G j z‖) ^ p.val) ^ ((2-p.val)/2)) := by
  obtain ⟨huP,G,H,hG,hH,_hGcoh,_hHcoh,_hflux⟩ :=
    dr101_carrier_core hn p U hU v u hP hlim
  refine ⟨huP,G,H,hG,hH,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j
    exact (hG j).1.coherent
  · exact hH.1.coherent
  · intro K hK hKU
    obtain ⟨hdefInt,hdefLim,⟨L,hL,hGbound,hHbound⟩⟩ :=
      dr101_defect_tendsto hn p hU (fun j => (hP j).1) hlim hG hH hK hKU
    have hGmem (j : ℕ) : MemLp (G j) p.q (volume.restrict K) :=
      ((hG j).1.memLp_compact hU hK hKU).2
    have hHmem : MemLp H p.q (volume.restrict K) :=
      (hH.1.memLp_compact hU hK hKU).2
    by_cases hp2 : 2 ≤ p.val
    · exact dr101_strong_gradient_tendsto_ge_two p hp2 hdefInt hdefLim hGmem hHmem
    · have hpLow : p.val < 2 := lt_of_not_ge hp2
      exact dr101_strong_gradient_tendsto_lt_two hn p hpLow hdefInt hdefLim
        hGmem hHmem ⟨L,hL,hGbound⟩ ⟨L,hL,hHbound⟩
  · intro K hK hKU
    obtain ⟨hdefInt,hdefLim,⟨L,hL,hGbound,hHbound⟩⟩ :=
      dr101_defect_tendsto hn p hU (fun j => (hP j).1) hlim hG hH hK hKU
    have hGmem (j : ℕ) : MemLp (G j) p.q (volume.restrict K) :=
      ((hG j).1.memLp_compact hU hK hKU).2
    have hHmem : MemLp H p.q (volume.restrict K) :=
      (hH.1.memLp_compact hU hK hKU).2
    have hgrad : Tendsto (fun j => eLpNorm (fun z => G j z-H z) p.q
        (volume.restrict K)) atTop (𝓝 0) := by
      by_cases hp2 : 2 ≤ p.val
      · exact dr101_strong_gradient_tendsto_ge_two p hp2 hdefInt hdefLim hGmem hHmem
      · have hpLow : p.val < 2 := lt_of_not_ge hp2
        exact dr101_strong_gradient_tendsto_lt_two hn p hpLow hdefInt hdefLim
          hGmem hHmem ⟨L,hL,hGbound⟩ ⟨L,hL,hHbound⟩
    have hleft : Tendsto (fun ij : ℕ × ℕ =>
        eLpNorm (fun z => G ij.1 z-H z) p.q (volume.restrict K))
        (atTop ×ˢ atTop) (𝓝 0) :=
      hgrad.comp Filter.tendsto_fst
    have hright : Tendsto (fun ij : ℕ × ℕ =>
        eLpNorm (fun z => G ij.2 z-H z) p.q (volume.restrict K))
        (atTop ×ˢ atTop) (𝓝 0) :=
      hgrad.comp Filter.tendsto_snd
    have hsum : Tendsto (fun ij : ℕ × ℕ =>
        eLpNorm (fun z => G ij.1 z-H z) p.q (volume.restrict K) +
          eLpNorm (fun z => G ij.2 z-H z) p.q (volume.restrict K))
        (atTop ×ˢ atTop) (𝓝 0) := by
      simpa only [zero_add] using hleft.add hright
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le)
    intro ij
    have hpair : eLpNorm (fun z => G ij.1 z-G ij.2 z) p.q
        (volume.restrict K) ≤
        eLpNorm (fun z => G ij.1 z-H z) p.q (volume.restrict K) +
          eLpNorm (fun z => G ij.2 z-H z) p.q (volume.restrict K) := by
      have h := eLpNorm_sub_le ((hGmem ij.1).sub hHmem).1
        ((hGmem ij.2).sub hHmem).1 p.q_one_lt.le
      have heq : (fun z => (G ij.1 z-H z)-(G ij.2 z-H z)) =
          (fun z => G ij.1 z-G ij.2 z) := by
        funext z
        abel
      rw [← heq]
      exact h
    exact hpair
  · intro K hK hKU
    exact dr101_uniform_gradient_power_envelope p U hU v u hP hlim hG K hK hKU
  · intro K hK hKU
    obtain ⟨A,hA,hpower⟩ :=
      dr101_uniform_gradient_power_envelope p U hU v u hP hlim hG K hK hKU
    let μ := volume.restrict K
    let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    have hGmem (j : ℕ) : MemLp (G j) p.q μ :=
      ((hG j).1.memLp_compact hU hK hKU).2
    have hGpow (j : ℕ) : Integrable (fun z => ‖G j z‖ ^ p.val) μ := by
      simpa only [p.q_toReal] using
        (hGmem j).integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
    have hpoint (i j : ℕ) (z : PParabolic.Space n × ℝ) :
        (‖G i z‖+‖G j z‖) ^ p.val ≤
          (2 : ℝ) ^ p.val * ‖G i z‖ ^ p.val +
            (2 : ℝ) ^ p.val * ‖G j z‖ ^ p.val := by
      have hi := norm_nonneg (G i z)
      have hj := norm_nonneg (G j z)
      have hsum : ‖G i z‖+‖G j z‖ ≤ 2*max (‖G i z‖) (‖G j z‖) := by
        nlinarith [le_max_left (‖G i z‖) (‖G j z‖),
          le_max_right (‖G i z‖) (‖G j z‖)]
      have hpow := Real.rpow_le_rpow (add_nonneg hi hj) hsum p.pos.le
      have hmaxpow : (max (‖G i z‖) (‖G j z‖)) ^ p.val ≤
          ‖G i z‖ ^ p.val+‖G j z‖ ^ p.val := by
        by_cases h : ‖G i z‖ ≤ ‖G j z‖
        · rw [max_eq_right h]
          exact le_add_of_nonneg_left (Real.rpow_nonneg hi _)
        · have h' : ‖G j z‖ ≤ ‖G i z‖ := le_of_not_ge h
          rw [max_eq_left h']
          exact le_add_of_nonneg_right (Real.rpow_nonneg hj _)
      calc
        _ ≤ (2*max (‖G i z‖) (‖G j z‖)) ^ p.val := hpow
        _ = (2 : ℝ)^p.val * (max (‖G i z‖) (‖G j z‖)) ^ p.val := by
          rw [Real.mul_rpow (by norm_num) (le_trans hi (le_max_left _ _))]
        _ ≤ _ := mul_le_mul_of_nonneg_left hmaxpow
          (Real.rpow_nonneg (by norm_num) _)
        _ = _ := by rw [mul_add]
    let S : ℕ → ℕ → PParabolic.Space n × ℝ → ℝ := fun i j z => ‖G i z‖+‖G j z‖
    have hSmem (i j : ℕ) : MemLp (S i j) p.q μ := (hGmem i).norm.add (hGmem j).norm
    have hSpow (i j : ℕ) : Integrable (fun z => (S i j z)^p.val) μ := by
      have h := (hSmem i j).integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
      have h' : Integrable (fun z => ‖S i j z‖ ^ p.val) μ := by
        simpa only [p.q_toReal] using h
      have hSnonneg (z : PParabolic.Space n × ℝ) : 0 ≤ S i j z := add_nonneg (norm_nonneg _) (norm_nonneg _)
      exact h'.congr (ae_of_all _ fun z =>
        congrArg (fun a : ℝ => a ^ p.val) (Real.norm_of_nonneg (hSnonneg z)))
    have hsumBound (i j : ℕ) : (∫ z, (S i j z)^p.val ∂μ) ≤
        (2 : ℝ)^p.val * (A+A) := by
      have hright : Integrable (fun z =>
          (2 : ℝ)^p.val * ‖G i z‖^p.val +
            (2 : ℝ)^p.val * ‖G j z‖^p.val) μ := by
        exact ((hGpow i).const_mul ((2 : ℝ)^p.val)).add
          ((hGpow j).const_mul ((2 : ℝ)^p.val))
      have hmono := integral_mono (hSpow i j) hright (hpoint i j)
      calc
        _ ≤ (2 : ℝ)^p.val * (∫ z, ‖G i z‖^p.val ∂μ) +
            (2 : ℝ)^p.val * (∫ z, ‖G j z‖^p.val ∂μ) := by
          calc
            _ ≤ ∫ z, (2 : ℝ)^p.val * ‖G i z‖^p.val +
                (2 : ℝ)^p.val * ‖G j z‖^p.val ∂μ := hmono
            _ = _ := by
              rw [integral_add ((hGpow i).const_mul ((2 : ℝ)^p.val))
                ((hGpow j).const_mul ((2 : ℝ)^p.val)), integral_const_mul,
                integral_const_mul]
        _ ≤ (2 : ℝ)^p.val * (A+A) := by
          rw [mul_add]
          exact add_le_add
            (mul_le_mul_of_nonneg_left (hpower i) (Real.rpow_nonneg (by norm_num) _))
            (mul_le_mul_of_nonneg_left (hpower j) (Real.rpow_nonneg (by norm_num) _))
    exact ⟨(2 : ℝ)^p.val * (A+A), by positivity, hsumBound⟩
  · intro K hK hKU i j
    let μ := volume.restrict K
    let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    have hGmem (j : ℕ) : MemLp (G j) p.q μ :=
      ((hG j).1.memLp_compact hU hK hKU).2
    refine ⟨?_,?_,?_⟩
    · intro hp
      exact dr101_pair_gradient_ge_two p (G i) (G j) (hGmem i) (hGmem j) hp
    · intro hp
      exact (dr101_pair_gradient_source_estimates hn p hp (G i) (G j)
        (hGmem i) (hGmem j)).1
    · intro hp
      exact (dr101_pair_gradient_source_estimates hn p hp (G i) (G j)
        (hGmem i) (hGmem j)).2

/-- Assuming `hP` gives weak solutions `v j` and `hlim` gives their locally
uniform convergence to `u`, the limit is a weak solution and its gradients
and fluxes converge strongly on every compact subset. -/
private theorem DR101_weak_limit {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (hP : ∀ j, PParabolic.IsPParabolic p U (v j))
    (hlim : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      TendstoUniformlyOn v u atTop E) :
    PParabolic.IsPParabolic p U u ∧
    ∃ (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ j, PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U (v j) (G j)) ∧
      PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U u H ∧
      (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (v j) (G j)) ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u H ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
        Tendsto (fun j => eLpNorm (fun z => G j z-H z) p.q (volume.restrict K))
          atTop (𝓝 0)) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
        Tendsto (fun j => eLpNorm (fun z => PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z))
          p.dual.q (volume.restrict K)) atTop (𝓝 0)) ∧
      (∀ (_hp : p.val ≤ 2) (j : ℕ) (z : PParabolic.Space n × ℝ),
        ‖PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)‖ ≤
          2 ^ (2-p.val) * ‖G j z-H z‖ ^ (p.val-1)) ∧
      (∀ (_hp : p.val ≤ 2) (i j : ℕ) (z : PParabolic.Space n × ℝ),
        ‖PParabolic.Equation.pFlux p (G i z)-PParabolic.Equation.pFlux p (G j z)‖ ≤
          2 ^ (2-p.val) * ‖G i z-G j z‖ ^ (p.val-1)) ∧
      (∀ (_hp : 2 ≤ p.val) (j : ℕ) (z : PParabolic.Space n × ℝ),
        ‖PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)‖ ≤
          (p.val - 1) * (‖G j z‖ + ‖H z‖) ^ (p.val - 2) *
            ‖G j z-H z‖) ∧
      ∀ (_hp : 2 ≤ p.val) (i j : ℕ) (z : PParabolic.Space n × ℝ),
        ‖PParabolic.Equation.pFlux p (G i z)-PParabolic.Equation.pFlux p (G j z)‖ ≤
          (p.val - 1) * (‖G i z‖ + ‖G j z‖) ^ (p.val - 2) *
            ‖G i z-G j z‖ := by
  obtain ⟨huP,G,H,hGraw,hHraw,hG,hH,hgrad⟩ :=
    DR101_gradient hn p U hU v u hP hlim
  refine ⟨huP,G,H,hGraw,hHraw,hG,hH,hgrad.1,?_,?_,?_,?_,?_⟩
  · intro K hK hKU
    have hGmem (j : ℕ) : MemLp (G j) p.q (volume.restrict K) :=
      ((hGraw j).1.memLp_compact hU hK hKU).2
    have hHmem : MemLp H p.q (volume.restrict K) :=
      (hHraw.1.memLp_compact hU hK hKU).2
    exact dr101_flux_strong_tendsto hn p hGmem hHmem (hgrad.1 K hK hKU)
  · intro hp j z
    exact PParabolic.Equation.Internal.pFlux_holder p hp (G j z) (H z)
  · intro hp i j z
    exact PParabolic.Equation.Internal.pFlux_holder p hp (G i z) (G j z)
  · intro hp j z
    exact PParabolic.Existence.Internal.Replacement.pFlux_difference_growth p hp (G j z) (H z)
  · intro hp i j z
    exact PParabolic.Existence.Internal.Replacement.pFlux_difference_growth p hp (G i z) (G j z)

/-- A product cylinder compactly contained in the fixed open source set. -/
private structure DR101ProductCylinder {n : ℕ} (U : Set (PParabolic.Space n × ℝ)) where
  D : Set (PParabolic.Space n)
  b : ℝ
  T : ℝ
  hD : IsOpen D
  hbT : b < T
  compact : IsCompact (closure (PParabolic.spaceTimeCylinder D b T))
  subset : closure (PParabolic.spaceTimeCylinder D b T) ⊆ U

private theorem dr101_point_precompact_cylinder {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U) {z : PParabolic.Space n × ℝ} (hz : z ∈ U) :
    ∃ r : DR101ProductCylinder U, z ∈ PParabolic.spaceTimeCylinder r.D r.b r.T := by
  obtain ⟨A,B,hA,hzA,hB,hzB,hAB⟩ := mem_nhds_prod_iff'.mp (hU.mem_nhds hz)
  obtain ⟨D,hD,hxD,hDA,hDc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton : IsCompact ({z.1} : Set (PParabolic.Space n))) hA
    (singleton_subset_iff.mpr hzA)
  obtain ⟨a,c,⟨hac,htc⟩,hbc⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hB.mem_nhds hzB)
  let b := (a + z.2) / 2
  let T := (z.2 + c) / 2
  have hbz : b < z.2 := by dsimp [b]; linarith only [hac]
  have hzT : z.2 < T := by dsimp [T]; linarith only [htc]
  have hclosure : closure (PParabolic.spaceTimeCylinder D b T) = closure D ×ˢ Icc b T := by
    rw [PParabolic.spaceTimeCylinder,closure_prod_eq,closure_Ioo (hbz.trans hzT).ne]
  refine ⟨⟨D,b,T,hD,hbz.trans hzT,?_,?_⟩,?_⟩
  · rw [hclosure]
    exact hDc.prod isCompact_Icc
  · rw [hclosure]
    intro y hy
    apply hAB
    refine ⟨hDA hy.1,hbc ?_⟩
    dsimp [b,T] at hy
    exact ⟨by linarith only [hac,hy.2.1],by linarith only [htc,hy.2.2]⟩
  · exact ⟨hxD (mem_singleton _),hbz,hzT⟩

/-- An explicit countable cover of the source domain by compactly contained
product cylinders. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.DR101_countable_product_cylinder_cover {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U) :
    ∃ D : ℕ → Set (PParabolic.Space n), ∃ b T : ℕ → ℝ,
      (∀ j, IsOpen (D j) ∧ b j < T j ∧
        IsCompact (closure (PParabolic.spaceTimeCylinder (D j) (b j) (T j))) ∧
        closure (PParabolic.spaceTimeCylinder (D j) (b j) (T j)) ⊆ U) ∧
      ∀ z, z ∈ U → ∃ j, z ∈ PParabolic.spaceTimeCylinder (D j) (b j) (T j) := by
  classical
  let C (r : Wiener.Resolutivity.DR101ProductCylinder U) := PParabolic.spaceTimeCylinder (Wiener.Resolutivity.DR101ProductCylinder.D (self := r)) (Wiener.Resolutivity.DR101ProductCylinder.b (self := r)) (Wiener.Resolutivity.DR101ProductCylinder.T (self := r))
  have hCo (r : Wiener.Resolutivity.DR101ProductCylinder U) : IsOpen (C r) := (Wiener.Resolutivity.DR101ProductCylinder.hD (self := r)).prod isOpen_Ioo
  have hwhole : U ⊆ ⋃ r : Wiener.Resolutivity.DR101ProductCylinder U, C r := by
    intro z hz
    obtain ⟨r,hr⟩ := Wiener.Resolutivity.dr101_point_precompact_cylinder hU hz
    exact mem_iUnion.mpr ⟨r,hr⟩
  obtain ⟨s,hs,hsub⟩ :=
    (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover C hCo hwhole
  let : Countable ↥s := hs.to_subtype
  let I := Option ↥s
  let : Countable I := inferInstance
  let : Encodable I := Encodable.ofCountable I
  let r (j : ℕ) : I := (Encodable.decode j).getD none
  let c (j : ℕ) : Wiener.Resolutivity.DR101ProductCylinder U :=
    match r j with
    | none =>
        { D := ∅, b := 0, T := 1, hD := isOpen_empty, hbT := by norm_num
          compact := by
            have hcyl : PParabolic.spaceTimeCylinder (∅ : Set (PParabolic.Space n)) 0 1 = ∅ := by simp [PParabolic.spaceTimeCylinder]
            rw [hcyl, closure_empty]
            exact isCompact_empty
          subset := by
            have hcyl : PParabolic.spaceTimeCylinder (∅ : Set (PParabolic.Space n)) 0 1 = ∅ := by simp [PParabolic.spaceTimeCylinder]
            rw [hcyl, closure_empty]
            exact empty_subset _ }
    | some i => i.val
  refine ⟨fun j => (Wiener.Resolutivity.DR101ProductCylinder.D (self := (c j))), fun j => (Wiener.Resolutivity.DR101ProductCylinder.b (self := (c j))), fun j => (Wiener.Resolutivity.DR101ProductCylinder.T (self := (c j))), ?_, ?_⟩
  · intro j
    exact ⟨(Wiener.Resolutivity.DR101ProductCylinder.hD (self := (c j))),(Wiener.Resolutivity.DR101ProductCylinder.hbT (self := (c j))),(Wiener.Resolutivity.DR101ProductCylinder.compact (self := (c j))),(Wiener.Resolutivity.DR101ProductCylinder.subset (self := (c j)))⟩
  · intro z hz
    obtain ⟨r0,hr0⟩ := mem_iUnion.mp (hsub hz)
    obtain ⟨hrs,hzC⟩ := mem_iUnion.mp hr0
    let i : I := some ⟨r0,hrs⟩
    refine ⟨Encodable.encode i, ?_⟩
    have hdecode : r (Encodable.encode i) = i := by
      change (Encodable.decode (Encodable.encode i)).getD none = i
      rw [Encodable.encodek]
      rfl
    change z ∈ PParabolic.spaceTimeCylinder (Wiener.Resolutivity.DR101ProductCylinder.D (self := (c (Encodable.encode i))))
      (Wiener.Resolutivity.DR101ProductCylinder.b (self := (c (Encodable.encode i)))) (Wiener.Resolutivity.DR101ProductCylinder.T (self := (c (Encodable.encode i))))
    simp only [c,hdecode]
    change z ∈ PParabolic.spaceTimeCylinder (Wiener.Resolutivity.DR101ProductCylinder.D (self := r0)) (Wiener.Resolutivity.DR101ProductCylinder.b (self := r0)) (Wiener.Resolutivity.DR101ProductCylinder.T (self := r0))
    exact hzC

/-- The explicit product-cylinder cover and first-index gluing data for the
identified local gradient limits. -/
private def DR101_carrier_gluing_statement {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ))
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) : Prop :=
  ∃ D : ℕ → Set (PParabolic.Space n), ∃ b T : ℕ → ℝ,
    (∀ j, IsOpen (D j) ∧ b j < T j ∧
      IsCompact (closure (PParabolic.spaceTimeCylinder (D j) (b j) (T j))) ∧
      closure (PParabolic.spaceTimeCylinder (D j) (b j) (T j)) ⊆ U) ∧
    (∀ z, z ∈ U → ∃ j, z ∈ PParabolic.spaceTimeCylinder (D j) (b j) (T j)) ∧
    let g : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun _ => H
    (∀ i j, g i =ᵐ[volume.restrict
      (PParabolic.spaceTimeCylinder (D i) (b i) (T i) ∩ PParabolic.spaceTimeCylinder (D j) (b j) (T j))] g j) ∧
    (∀ j, Tendsto (fun i => eLpNorm (fun z => G i z-g j z) p.q
      (volume.restrict (closure (PParabolic.spaceTimeCylinder (D j) (b j) (T j))))) atTop (𝓝 0)) ∧
    ∀ hcover : ∀ z, z ∈ U → ∃ j, z ∈ PParabolic.spaceTimeCylinder (D j) (b j) (T j),
      let Hfirst : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
        if hz : ∃ j, z ∈ PParabolic.spaceTimeCylinder (D j) (b j) (T j) then g (Nat.find hz) z else 0
      AEStronglyMeasurable Hfirst (volume.restrict U) ∧
      Hfirst =ᵐ[volume.restrict U] H ∧
      (∀ z (hz : z ∈ U),
        let j := Nat.find (hcover z hz)
        z ∈ PParabolic.spaceTimeCylinder (D j) (b j) (T j) ∧
          (∀ i, i < j → z ∉ PParabolic.spaceTimeCylinder (D i) (b i) (T i)) ∧ Hfirst z = g j z)

/-- The first-index assignment is measurable and agrees with the same
identified gradient limit on the source domain. -/
private theorem DR101_carrier_gluing {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hHmeas : AEStronglyMeasurable H (volume.restrict U))
    (hgrad : ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
      Tendsto (fun j => eLpNorm (fun z => G j z-H z) p.q
        (volume.restrict K)) atTop (𝓝 0)) :
    DR101_carrier_gluing_statement p U G H := by
  classical
  obtain ⟨D,b,T,hprops,hcover⟩ := PParabolic.Obstacle.Internal.Resolutivity.DR101_countable_product_cylinder_cover hU
  refine ⟨D,b,T,hprops,hcover,?_,?_,?_⟩
  · intro i j
    exact Eventually.of_forall (fun z => rfl)
  · intro j
    have hK : IsCompact (closure (PParabolic.spaceTimeCylinder (D j) (b j) (T j))) := (hprops j).2.2.1
    have hKU : closure (PParabolic.spaceTimeCylinder (D j) (b j) (T j)) ⊆ U := (hprops j).2.2.2
    simpa only using hgrad (closure (PParabolic.spaceTimeCylinder (D j) (b j) (T j))) hK hKU
  · intro hcover'
    let g : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun _ => H
    let Hfirst : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
      if hz : ∃ j, z ∈ PParabolic.spaceTimeCylinder (D j) (b j) (T j) then g (Nat.find hz) z else 0
    have hfirst (z : PParabolic.Space n × ℝ) (hz : z ∈ U) : Hfirst z = H z := by
      have hKz := hcover' z hz
      simp [Hfirst,g,hKz]
    have hfirstAE : Hfirst =ᵐ[volume.restrict U] H := by
      filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
      exact hfirst z hz
    have hfirstMeas : AEStronglyMeasurable Hfirst (volume.restrict U) :=
      hHmeas.congr hfirstAE.symm
    refine ⟨hfirstMeas,hfirstAE,?_⟩
    intro z hz
    have hKz := hcover' z hz
    dsimp only
    refine ⟨Nat.find_spec hKz, ?_, ?_⟩
    · intro i hi hzK
      have hle := Nat.find_min' hKz hzK
      omega
    · change Hfirst z = g (Nat.find hKz) z
      exact hfirst z hz

/-- Assuming `hP` gives weak solutions `v j` and `hlim` gives their locally
uniform convergence to `u`, the limit is a weak solution and its coherent
gradients and fluxes are the strong local limits on every compact carrier. -/
private theorem DR101_carrier {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (hP : ∀ j, PParabolic.IsPParabolic p U (v j))
    (hlim : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      TendstoUniformlyOn v u atTop E) :
    PParabolic.IsPParabolic p U u ∧
    ∃ (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ j, PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U (v j) (G j)) ∧
      PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U u H ∧
      (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (v j) (G j)) ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u H ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
        Tendsto (fun j => eLpNorm (fun z => G j z-H z) p.q (volume.restrict K))
          atTop (𝓝 0)) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
        Tendsto (fun j => eLpNorm
          (fun z => PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) 1 (volume.restrict K))
          atTop (𝓝 0)) ∧
      DR101_carrier_gluing_statement p U G H := by
  obtain ⟨huP,G,H,hGraw,hHraw,hG,hH,hgrad,hflux,
      _hholderH,_hholderPair,_hsegment,_hpairSegment⟩ :=
    DR101_weak_limit hn p U hU v u hP hlim
  refine ⟨huP,G,H,hGraw,hHraw,hG,hH,hgrad,?_,?_⟩
  · intro K hK hKU
    let μ := volume.restrict K
    let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    have hGmem (j : ℕ) : MemLp (fun z => PParabolic.Equation.pFlux p (G j z)) p.dual.q μ := by
      have hgradient : MemLp (G j) p.q μ :=
        ((hGraw j).1.memLp_compact hU hK hKU).2
      exact PParabolic.Equation.Internal.memLp_pFlux p hgradient
    have hHmem : MemLp (fun z => PParabolic.Equation.pFlux p (H z)) p.dual.q μ := by
      have hgradient : MemLp H p.q μ := (hHraw.1.memLp_compact hU hK hKU).2
      exact PParabolic.Equation.Internal.memLp_pFlux p hgradient
    exact PParabolic.Analysis.Internal.LocalEnergy.Weak.tendsto_eLpNorm_one_of_finite_exponent
      μ p.dual (fun j z => PParabolic.Equation.pFlux p (G j z)) (fun z => PParabolic.Equation.pFlux p (H z))
      hGmem hHmem (hflux K hK hKU)
  · exact DR101_carrier_gluing p hU G H hHraw.1.2.1 hgrad

/-- Assuming `hP` gives weak solutions `v j` and `hlim` gives their locally
uniform convergence to `u`, the limit is a weak solution with coherent
gradients that converge strongly on compact subsets. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.DR101_local_stability {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (hP : ∀ j, PParabolic.IsPParabolic p U (v j))
    (hlim : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      TendstoUniformlyOn v u atTop E) :
    PParabolic.IsPParabolic p U u ∧
    ∃ (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (v j) (G j)) ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u H ∧
      ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
        Tendsto (fun j => eLpNorm (fun z => G j z-H z) p.q (volume.restrict K))
          atTop (𝓝 0) := by
  obtain ⟨huP,G,H,_hGraw,_hHraw,hG,hH,hgrad,_hflux,
      _hholderH,_hholderPair,_hsegment,_hpairSegment⟩ :=
    Wiener.Resolutivity.DR101_weak_limit hn p U hU v u hP hlim
  exact ⟨huP,G,H,hG,hH,hgrad⟩

/-- The time and space cutoff densities appearing in the bounded supersolution
energy estimate are bounded by fixed multiples of the finite cylinder measure.
The resulting error coefficient is controlled by the original solution bound. -/
private theorem DR101_cutoff_error_density {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDc : IsCompact (closure D))
    (a b c : ℝ) (_hab : a < b) (_hcb : c < b)
    (ζ : PParabolic.Space n × ℝ → ℝ) (hζ : ContDiff ℝ 1 ζ) (hcζ : HasCompactSupport ζ)
    (_hsζ : tsupport ζ ⊆ PParabolic.spaceTimeCylinder D a c) (_hζ01 : ∀ y, 0 ≤ ζ y ∧ ζ y ≤ 1)
    (N : ℕ) (hN : p.val ≤ (N : ℝ)) (hNpos : 0 < N)
    :
    ∃ Ct Cx Y Ccut : ℝ, 0 ≤ Ct ∧ 0 ≤ Cx ∧ 0 < Y ∧ 0 ≤ Ccut ∧
      (∫ y, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun z => ζ z ^ N) y| ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤
        Ct * (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b Set.univ).toReal ∧
      (∫ y, ζ y ^ ((N : ℝ) - p.val) * ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y‖ ^ p.val
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤ Cx * (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b Set.univ).toReal ∧
      ∀ M : ℝ, 0 ≤ M →
        ((4*M+3)^2/2) *
            (∫ y, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun z => ζ z ^ N) y| ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) +
          Y * (4*M+3)^p.val *
            (∫ y, ζ y ^ ((N : ℝ) - p.val) * ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y‖ ^ p.val
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤
          Ccut * (M^2 + M^p.val + 1) * (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b Set.univ).toReal := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let φ : PParabolic.Space n × ℝ → ℝ := fun y => ζ y ^ N
  let T : PParabolic.Space n × ℝ → ℝ := fun y => |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y|
  let S : PParabolic.Space n × ℝ → ℝ := fun y =>
    ζ y ^ ((N : ℝ) - p.val) * ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y‖ ^ p.val
  have hμeq : μ = volume.restrict (PParabolic.spaceTimeCylinder D a b) :=
    Measure.prod_restrict D (Ioo a b)
  have hμle : μ ≤ volume := by rw [hμeq]; exact Measure.restrict_le_self
  have hK : IsCompact (closure D ×ˢ Icc a b) := hDc.prod isCompact_Icc
  have hsubset : PParabolic.spaceTimeCylinder D a b ⊆ closure D ×ˢ Icc a b := by
    rintro ⟨x,t⟩ ⟨hx,hat,hbt⟩
    exact ⟨subset_closure hx,hat.le,hbt.le⟩
  have hfinite : volume (PParabolic.spaceTimeCylinder D a b) < ∞ :=
    (measure_mono hsubset).trans_lt hK.measure_lt_top
  let : IsFiniteMeasure μ := by
    rw [hμeq]
    exact isFiniteMeasure_restrict.mpr hfinite.ne
  have hφ : ContDiff ℝ 1 φ := hζ.pow N
  have hcφ : HasCompactSupport φ := hcζ.comp_left (zero_pow hNpos.ne')
  have hTbase : Continuous (fun y => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y) :=
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hTcont : Continuous T := continuous_abs.comp hTbase
  have hTint : Integrable T μ :=
    (hTbase.integrable_of_hasCompactSupport (hcφ.fderiv_apply ℝ (0,1))).abs.mono_measure hμle
  have hScont : Continuous S :=
    ((Real.continuous_rpow_const (sub_nonneg.mpr hN)).comp hζ.continuous).mul
      ((Real.continuous_rpow_const p.pos.le).comp
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1 hζ).norm)
  have hcS : HasCompactSupport S :=
    ((PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient hcζ).norm.rpow_const p.pos.ne').mul_left
  have hSint : Integrable S μ := (hScont.integrable_of_hasCompactSupport hcS).mono_measure hμle
  have hTupper : BddAbove (T '' (closure D ×ˢ Icc a b)) :=
    hK.bddAbove_image hTcont.continuousOn
  have hSupper : BddAbove (S '' (closure D ×ˢ Icc a b)) :=
    hK.bddAbove_image hScont.continuousOn
  obtain ⟨Ct0,hCt0⟩ := hTupper
  obtain ⟨Cx0,hCx0⟩ := hSupper
  let Ct := max 0 Ct0
  let Cx := max 0 Cx0
  have hCt : 0 ≤ Ct := le_max_left _ _
  have hCx : 0 ≤ Cx := le_max_left _ _
  have hTpoint : ∀ z ∈ PParabolic.spaceTimeCylinder D a b, T z ≤ Ct := by
    intro z hz
    exact (hCt0 ⟨z,hsubset hz,rfl⟩).trans (le_max_right _ _)
  have hSpoint : ∀ z ∈ PParabolic.spaceTimeCylinder D a b, S z ≤ Cx := by
    intro z hz
    exact (hCx0 ⟨z,hsubset hz,rfl⟩).trans (le_max_right _ _)
  have hTae : ∀ᵐ z ∂μ, T z ≤ Ct := by
    rw [hμeq]
    filter_upwards [ae_restrict_mem ((hD.prod isOpen_Ioo).measurableSet)] with z hz
    exact hTpoint z hz
  have hSae : ∀ᵐ z ∂μ, S z ≤ Cx := by
    rw [hμeq]
    filter_upwards [ae_restrict_mem ((hD.prod isOpen_Ioo).measurableSet)] with z hz
    exact hSpoint z hz
  have hTintBound := integral_mono_ae hTint (integrable_const Ct) hTae
  have hSintBound := integral_mono_ae hSint (integrable_const Cx) hSae
  have hTbound : (∫ y, T y ∂μ) ≤ Ct * (μ Set.univ).toReal := by
    calc
      (∫ y, T y ∂μ) ≤ ∫ _y, Ct ∂μ := hTintBound
      _ = Ct * (μ Set.univ).toReal := by
        rw [integral_const]
        simp only [Measure.real, smul_eq_mul]
        ring
  have hSbound : (∫ y, S y ∂μ) ≤ Cx * (μ Set.univ).toReal := by
    calc
      (∫ y, S y ∂μ) ≤ ∫ _y, Cx ∂μ := hSintBound
      _ = Cx * (μ Set.univ).toReal := by
        rw [integral_const]
        simp only [Measure.real, smul_eq_mul]
        ring
  obtain ⟨Y,hY,_hYoung⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_lower_cutoff_young_constant p (N : ℝ) hN
  let Ccut := (49/2)*Ct + 7^p.val*Y*Cx
  have hCcut : 0 ≤ Ccut := by dsimp [Ccut]; positivity
  refine ⟨Ct,Cx,Y,Ccut,hCt,hCx,hY,hCcut,?_,?_,?_⟩
  · simpa only [T,μ] using hTbound
  · simpa only [S,μ] using hSbound
  · intro M hM
    let K0 := max M 1
    have hK0nonneg : 0 ≤ K0 := by dsimp [K0]; positivity
    have hbase : 4*M+3 ≤ 7*K0 := by
      dsimp [K0]
      nlinarith [le_max_left M 1,le_max_right M 1]
    have hK0sq : K0^2 ≤ M^2+1 := by
      by_cases hM1 : M ≤ 1
      · change (max M 1)^2 ≤ M^2+1
        rw [max_eq_right hM1]
        nlinarith [sq_nonneg M]
      · have h1M : 1 ≤ M := le_of_not_ge hM1
        change (max M 1)^2 ≤ M^2+1
        rw [max_eq_left h1M]
        nlinarith
    have hK0pow : K0^p.val ≤ M^p.val+1 := by
      by_cases hM1 : M ≤ 1
      · change (max M 1)^p.val ≤ M^p.val+1
        rw [max_eq_right hM1]
        have hMp : 0 ≤ M^p.val := Real.rpow_nonneg hM p.val
        rw [Real.one_rpow]
        linarith
      · have h1M : 1 ≤ M := le_of_not_ge hM1
        change (max M 1)^p.val ≤ M^p.val+1
        rw [max_eq_left h1M]
        exact le_add_of_nonneg_right (by positivity)
    have hbaseSq : (4*M+3)^2 ≤ 49*K0^2 := by
      have hmul := mul_le_mul hbase hbase (by positivity : 0 ≤ 4*M+3)
        (by positivity : 0 ≤ 7*K0)
      nlinarith only [hmul]
    have hbasePow : (4*M+3)^p.val ≤ 7^p.val*K0^p.val := by
      calc
        (4*M+3)^p.val ≤ (7*K0)^p.val :=
          Real.rpow_le_rpow (by positivity) hbase p.pos.le
        _ = 7^p.val*K0^p.val := Real.mul_rpow (by norm_num) hK0nonneg
    have htarget :
        ((4*M+3)^2/2)*Ct+Y*(4*M+3)^p.val*Cx ≤ Ccut*(M^2+M^p.val+1) := by
      have hfirst : ((4*M+3)^2/2)*Ct ≤ (49/2)*Ct*(M^2+M^p.val+1) := by
        calc
          ((4*M+3)^2/2)*Ct ≤ (49/2)*K0^2*Ct := by
            have hdiv : (4*M+3)^2/2 ≤ (49/2)*K0^2 := by nlinarith [hbaseSq]
            exact mul_le_mul_of_nonneg_right hdiv hCt
          _ ≤ (49/2)*Ct*(M^2+M^p.val+1) := by
            rw [show (49/2)*K0^2*Ct = (49/2)*Ct*K0^2 by ring]
            exact mul_le_mul_of_nonneg_left (by
              calc K0^2 ≤ M^2+1 := hK0sq
                _ ≤ M^2+M^p.val+1 := by nlinarith [Real.rpow_nonneg hM p.val])
              (by positivity)
      have hsecond : Y*(4*M+3)^p.val*Cx ≤ 7^p.val*Y*Cx*(M^2+M^p.val+1) := by
        calc
          Y*(4*M+3)^p.val*Cx = Y*((4*M+3)^p.val*Cx) := by ring
          _ ≤ Y*(7^p.val*K0^p.val*Cx) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hbasePow hCx) hY.le
          _ = Y*(7^p.val*K0^p.val)*Cx := by ring
          _ = 7^p.val*Y*Cx*K0^p.val := by ring
          _ ≤ 7^p.val*Y*Cx*(M^2+M^p.val+1) := by
            exact mul_le_mul_of_nonneg_left (by
              calc K0^p.val ≤ M^p.val+1 := hK0pow
                _ ≤ M^2+M^p.val+1 := by nlinarith [sq_nonneg M]) (by positivity)
      dsimp [Ccut]
      nlinarith [hfirst,hsecond]
    calc
        ((4*M+3)^2/2)*(∫ y, T y ∂μ)+Y*(4*M+3)^p.val*(∫ y, S y ∂μ)
            ≤ ((4*M+3)^2/2)*(Ct*(μ Set.univ).toReal)+
                Y*(4*M+3)^p.val*(Cx*(μ Set.univ).toReal) := by
              apply add_le_add
              · exact mul_le_mul_of_nonneg_left hTbound (by positivity)
              · exact mul_le_mul_of_nonneg_left hSbound (by positivity)
        _ = (((4*M+3)^2/2)*Ct+Y*(4*M+3)^p.val*Cx)*(μ Set.univ).toReal := by ring
        _ ≤ Ccut*(M^2+M^p.val+1)*(μ Set.univ).toReal :=
          mul_le_mul_of_nonneg_right htarget (by positivity)

/-- Assuming `hP` gives weak solutions `v j` and `hlim` gives their locally
uniform convergence to `u`, the spatial-gradient and flux energies are
uniformly bounded on each compact subset. -/
private theorem DR101_energy_bounds {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (hP : ∀ j, PParabolic.IsPParabolic p U (v j))
    (hlim : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      TendstoUniformlyOn v u atTop E) :
    PParabolic.IsPParabolic p U u ∧
    ∃ (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (v j) (G j)) ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u H ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
        ∃ M A : ℝ, (∀ j z, z ∈ K → |v j z| ≤ M) ∧ 0 ≤ A ∧
          (∀ j,
            (∀ z, ‖PParabolic.Equation.pFlux p (G j z)‖ ^ p.dual.val = ‖G j z‖ ^ p.val) ∧
            (∫ z in K, ‖G j z‖ ^ p.val) ≤ A ∧
            (∫ z in K, ‖PParabolic.Equation.pFlux p (G j z)‖ ^ p.dual.val) ≤ A) ∧
          ∃ V, IsOpen V ∧ IsCompact (closure V) ∧ K ⊆ V ∧ closure V ⊆ U ∧
          ∃ B : ℝ, 0 ≤ B ∧
            (∀ j z, z ∈ closure V → |v j z| ≤ B) ∧
            ∀ j,
              PParabolic.IsWeakSupersolutionWith p V (fun z => v j z + (2*B+1)) (G j) ∧
              PParabolic.IsWeakSupersolutionWith p V (fun z => (2*B+1)-v j z) (fun z => -G j z) ∧
              (∀ z, max ((2*B+1) - (v j z + (2*B+1))) 0 = max (-v j z) 0) ∧
              (∀ z, max ((2*B+1) - ((2*B+1) - v j z)) 0 = max (v j z) 0) ∧
              PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p V (fun z => max (-v j z) 0)
                (fun z => if v j z < 0 then -G j z else 0) ∧
              PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p V (fun z => max (v j z) 0)
                (fun z => if 0 < v j z then G j z else 0) ∧
              ∀ D : Set (PParabolic.Space n), IsOpen D → IsCompact (closure D) →
                ∀ a b : ℝ, a < b → closure D ×ˢ Icc a b ⊆ V →
                ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b,
                  ‖G j z‖ ^ p.val =
                    ‖(if v j z < 0 then -G j z else 0)‖ ^ p.val +
                    ‖(if 0 < v j z then G j z else 0)‖ ^ p.val) ∧
      (∀ D : Set (PParabolic.Space n), IsOpen D → IsCompact (closure D) →
        ∀ a b c : ℝ, a < b → c < b →
        ∀ ζ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
          tsupport ζ ⊆ PParabolic.spaceTimeCylinder D a c → (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) →
        ∀ N : ℕ, p.val ≤ (N : ℝ) → 0 < N →
          ∃ Ct Cx Y Ccut : ℝ, 0 ≤ Ct ∧ 0 ≤ Cx ∧ 0 < Y ∧ 0 ≤ Ccut ∧
            (∫ y, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun z => ζ z ^ N) y| ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤
              Ct * (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b Set.univ).toReal ∧
            (∫ y, ζ y ^ ((N : ℝ) - p.val) * ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y‖ ^ p.val
              ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤ Cx * (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b Set.univ).toReal ∧
            ∀ M : ℝ, 0 ≤ M →
              ((4*M+3)^2/2) *
                  (∫ y, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun z => ζ z ^ N) y| ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) +
                Y * (4*M+3)^p.val *
                  (∫ y, ζ y ^ ((N : ℝ) - p.val) * ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y‖ ^ p.val
                    ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤
                Ccut * (M^2 + M^p.val + 1) * (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b Set.univ).toReal) := by
  obtain ⟨huP,G,H,hG,hH,_hGcoh,_hHcoh,_hgrad,_hflux⟩ :=
    DR101_carrier hn p U hU v u hP hlim
  refine ⟨huP,G,H,fun j => (hG j).1.coherent,hH.1.coherent,?_,?_⟩
  intro K hK hKU
  obtain ⟨V,hV,hKV,hVcompact,hVsub⟩ :=
    dr101_exists_compact_open_neighborhood hU hK hKU
  obtain ⟨M,hM⟩ := dr101_local_uniform_bound hVcompact hVsub
    (fun j => (hP j).1) hlim
  let C : ℝ := max M 0 + 1
  have hCpos : 0 < C := by dsimp [C]; linarith [le_max_right M 0]
  have hMleC : M ≤ C := by dsimp [C]; linarith [le_max_left M 0]
  have hVU : V ⊆ U := subset_closure.trans hVsub
  have hsuper (j : ℕ) :
      PParabolic.IsWeakSupersolutionWith p V (fun z => v j z+C) (G j) := by
    apply dr101_rawEnergy_restrict_supersolution
      (dr101_rawHomogeneous_add_const_supersolution (hG j) C)
    exact hVU
  have hbound (j : ℕ) : ∀ᵐ z ∂volume.restrict V,
      0 ≤ v j z+C ∧ v j z+C ≤ 2*C := by
    apply (ae_restrict_iff' hV.measurableSet).2
    filter_upwards [] with z hz
    have habs := hM j z (subset_closure hz)
    rw [abs_le] at habs
    constructor <;> dsimp [C] <;> linarith [hMleC, le_max_right M 0]
  obtain ⟨A,hA,hEnergyBound⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_bounded_gradient_power_compact p V hV (2*C) K hK hKV
  have hKbound : ∀ j z, z ∈ K → |v j z| ≤ M := by
    intro j z hz
    exact hM j z (subset_closure (hKV hz))
  refine ⟨M,A,hKbound,hA,?_⟩
  constructor
  · intro j
    obtain ⟨hGpow,hGbound⟩ := hEnergyBound (fun z => v j z+C) (G j)
      (hsuper j) (hbound j)
    have hfluxEq (z : PParabolic.Space n × ℝ) :
        ‖PParabolic.Equation.pFlux p (G j z)‖ ^ p.dual.val = ‖G j z‖ ^ p.val := by
      rw [PParabolic.Equation.Internal.norm_pFlux,← Real.rpow_mul (norm_nonneg _)]
      congr 1
      exact p.real_holder_conjugate.sub_one_mul_conj
    have hfluxEqAE : (fun z => ‖PParabolic.Equation.pFlux p (G j z)‖ ^ p.dual.val) =ᵐ[volume.restrict K]
        fun z => ‖G j z‖ ^ p.val := Eventually.of_forall hfluxEq
    have hfluxInt : Integrable (fun z => ‖PParabolic.Equation.pFlux p (G j z)‖ ^ p.dual.val)
        (volume.restrict K) := hGpow.congr hfluxEqAE.symm
    have hfluxBound : (∫ z in K, ‖PParabolic.Equation.pFlux p (G j z)‖ ^ p.dual.val) ≤ A := by
      rw [integral_congr_ae hfluxEqAE]
      exact hGbound
    exact ⟨hfluxEq,hGbound,hfluxBound⟩
  · refine ⟨V,hV,hVcompact,hKV,hVsub,max M 0,le_max_right M 0,?_ ,?_⟩
    · intro j z hz
      exact (hM j z hz).trans (le_max_left M 0)
    · intro j
      let B : ℝ := max M 0
      let S : ℝ := 2*B+1
      let hGV := dr101_rawHomogeneous_restrict (hG j) hVU
      have hplus : PParabolic.IsWeakSupersolutionWith p V (fun z => v j z+S) (G j) := by
        exact dr101_rawHomogeneous_add_const_supersolution hGV S
      have hneg := dr101_rawHomogeneous_neg_supersolution hGV
      have hminus0 : PParabolic.IsWeakSupersolutionWith p V (fun z => -v j z+S) (fun z => -G j z) :=
        dr101_rawSupersolution_add_const hneg S
      have hminus : PParabolic.IsWeakSupersolutionWith p V (fun z => S-v j z) (fun z => -G j z) := by
        simpa [sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hminus0
      have htruncMinusId : ∀ z,
          max ((2*B+1) - (v j z + (2*B+1))) 0 = max (-v j z) 0 := by
        intro z
        have h : (2*B+1) - (v j z + (2*B+1)) = -v j z := by ring
        rw [h]
      have htruncPlusId : ∀ z,
          max ((2*B+1) - ((2*B+1) - v j z)) 0 = max (v j z) 0 := by
        intro z
        have h : (2*B+1) - ((2*B+1) - v j z) = v j z := by ring
        rw [h]
      have hlowerMinus0 := hplus.1.lower_positivePart S
      have hlowerMinus : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p V (fun z => max (-v j z) 0)
          (fun z => if v j z < 0 then -G j z else 0) := by
        convert hlowerMinus0 using 1
        · funext z; congr 1; ring
        · funext z
          have hcond : v j z+S < S ↔ v j z < 0 := by constructor <;> intro h <;> linarith
          by_cases hz : v j z < 0 <;> simp [hcond,hz]
      have hlowerPlus0 := hminus.1.lower_positivePart S
      have hlowerPlus : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p V (fun z => max (v j z) 0)
          (fun z => if 0 < v j z then G j z else 0) := by
        convert hlowerPlus0 using 1
        · funext z; congr 1; ring
        · funext z
          have hcond : S-v j z < S ↔ 0 < v j z := by constructor <;> intro h <;> linarith
          by_cases hz : 0 < v j z <;> simp [hcond,hz]
      refine ⟨hplus,hminus,htruncMinusId,htruncPlusId,hlowerMinus,hlowerPlus,?_⟩
      intro D hD hDc a b hab hDV
      have hE := hGV.1.2.2 D hD hDc a b hab hDV
      have hzero := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.gradient_zero_on_level (hE := hE) hD (hDc.isBounded.subset subset_closure) 0)
      filter_upwards [hzero] with z hz
      by_cases hnz : v j z < 0
      · simp [hnz,not_lt.mpr (le_of_lt hnz),norm_neg,Real.zero_rpow p.pos.ne']
      · by_cases hpz : 0 < v j z
        · simp [hnz,hpz,Real.zero_rpow p.pos.ne']
        · have hval0 : v j z = 0 := by linarith
          rw [hz hval0]
          simp [hval0,Real.zero_rpow p.pos.ne']
  · intro D hD hDc a b c hab hcb ζ hζ hcζ hsζ hζ01 N hN hNpos
    exact DR101_cutoff_error_density p hD hDc a b c hab hcb ζ hζ hcζ hsζ hζ01
      N hN hNpos

end Wiener.Resolutivity

namespace Wiener.Resolutivity

private theorem dr101_signedPrimitive_eq_half_sq_of_abs_le {e r : ℝ}
    (he : 0 < e) (hr : |r| ≤ e) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedPrimitive e r = r ^ 2 / 2 := by
  have hrl := (abs_le.mp hr).1
  have hru := (abs_le.mp hr).2
  change (∫ s in (0 : ℝ)..r, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e s) = _
  calc
    _ = ∫ s in (0 : ℝ)..r, s := by
      apply intervalIntegral.integral_congr
      intro s hs
      have hlow : -e ≤ min 0 r := le_min (by linarith) hrl
      have hhigh : max 0 r ≤ e := max_le (by linarith) hru
      have hsl : -e ≤ s := hlow.trans hs.1
      have hsu : s ≤ e := hs.2.trans hhigh
      simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation, min_eq_left hsu, max_eq_right hsl]
    _ = r ^ 2 / 2 := by rw [_root_.integral_id]; ring

private theorem dr101_hasCompactSupport_pow {n : ℕ}
    {f : PParabolic.Space n × ℝ → ℝ} (hf : HasCompactSupport f)
    {k : ℕ} (hk : 0 < k) : HasCompactSupport (fun z => f z ^ k) := by
  rw [hasCompactSupport_iff_eventuallyEq] at hf ⊢
  exact hf.mono fun z hz => by simp [hz, hk.ne']

private theorem dr101_tsupport_pow_subset {n : ℕ}
    {f : PParabolic.Space n × ℝ → ℝ} {k : ℕ} (hk : 0 < k) :
    tsupport (fun z => f z ^ k) ⊆ tsupport f := by
  apply closure_mono
  intro z hz
  change f z ^ k ≠ 0 at hz
  change f z ≠ 0
  intro hzero
  rw [hzero] at hz
  exact hz (by simp [hk.ne'])

private theorem dr101_testTimeDerivative_pow {n : ℕ}
    {χ : PParabolic.Space n × ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (k : ℕ) (z : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => χ y ^ k) z =
      (k : ℝ) * χ z ^ (k - 1) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ z := by
  have hdiff : DifferentiableAt ℝ χ z := (hχ.differentiable (by simp)).differentiableAt
  have hp := fderiv_pow k hdiff
  have he := congrArg (fun L : (PParabolic.Space n × ℝ) →L[ℝ] ℝ => L (0, 1)) hp
  have hfun : (fun y : PParabolic.Space n × ℝ => χ y ^ k) = χ ^ k := by funext y; rfl
  unfold PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
  rw [hfun]
  simpa only [smul_apply, smul_eq_mul, nsmul_eq_mul,
    mul_assoc] using he

private theorem dr101_testSpatialGradient_pow {n : ℕ}
    {χ : PParabolic.Space n × ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (k : ℕ) (z : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun y => χ y ^ k) z =
      ((k : ℝ) * χ z ^ (k - 1)) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z := by
  have hdiff : DifferentiableAt ℝ χ z := (hχ.differentiable (by simp)).differentiableAt
  have hp := fderiv_pow k hdiff
  apply PiLp.ext
  intro i
  change fderiv ℝ (fun y => χ y ^ k) z (PParabolic.FunctionSpaces.Internal.basisVec i, 0) =
    ((k : ℝ) * χ z ^ (k - 1)) * fderiv ℝ χ z (PParabolic.FunctionSpaces.Internal.basisVec i, 0)
  have he := congrArg (fun L : (PParabolic.Space n × ℝ) →L[ℝ] ℝ => L (PParabolic.FunctionSpaces.Internal.basisVec i, 0)) hp
  have hfun : (fun y : PParabolic.Space n × ℝ => χ y ^ k) = χ ^ k := by funext y; rfl
  rw [hfun]
  simpa only [smul_apply, PiLp.smul_apply, smul_eq_mul,
    nsmul_eq_mul, mul_assoc] using he

end Wiener.Resolutivity

namespace Wiener.Resolutivity

/-- Statement of the fixed-cutoff admissible test approximation. -/
private def DR101_test_approximation_statement {n : ℕ} (p : PParabolic.Exponent)
    {V : Set (PParabolic.Space n × ℝ)} {C : Set (PParabolic.Space n × ℝ)} (h0 : ℝ)
    (κ : ℝ → ℝ) (u v : PParabolic.Space n × ℝ → ℝ)
    (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (χ : PParabolic.Space n × ℝ → ℝ) (k : ℕ) : Prop :=
    ∃ e, 0 < e ∧
      ∀ h ∈ Ioo 0 h0,
      ∃ φ : ℕ → PParabolic.Analysis.smoothTestSubmodule (interior C),
        (∀ j, tsupport (φ j).val ⊆ C) ∧
        Tendsto (fun j => eLpNorm
          (fun z => (φ j).val z-χ z ^ k *
            (∫ t : ℝ, (h⁻¹*κ (t/h))*(V.indicator (fun y => u y-v y)) (z.1,z.2-t)))
          p.q (volume.restrict C)) atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm
          (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val z -
            ((χ z ^ k) •
              (∫ t : ℝ, (h⁻¹*κ (t/h)) •
                (V.indicator (fun y => G y-H y) (z.1,z.2-t))) +
              (∫ t : ℝ, (h⁻¹*κ (t/h))*(V.indicator (fun y => u y-v y) (z.1,z.2-t))) •
                PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun y => χ y ^ k) z))
          p.q (volume.restrict C)) atTop (𝓝 0) ∧
        (∀ j, Integrable (fun z =>
          (∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*
            (V.indicator (fun y => u y-v y)) (z.1,z.2-t))*(φ j).val z +
          inner ℝ
            (∫ t : ℝ, (h⁻¹*κ (t/h)) •
              (V.indicator (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y)) (z.1,z.2-t)) )
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val z)) (volume.restrict C) ∧
          (∫ z in C,
            (∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*
              (V.indicator (fun y => u y-v y) (z.1,z.2-t)))*(φ j).val z +
            inner ℝ
              (∫ t : ℝ, (h⁻¹*κ (t/h)) •
                (V.indicator (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y)) (z.1,z.2-t)))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val z)) = 0) ∧
        (∫ z in C,
          (∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*
            (V.indicator (fun y => u y-v y) (z.1,z.2-t))) *
              (χ z ^ k * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e
                (∫ s : ℝ, (h⁻¹*κ (s/h))*(V.indicator (fun y => u y-v y) (z.1,z.2-s)))) +
          inner ℝ
            (∫ s : ℝ, (h⁻¹*κ (s/h)) •
              (V.indicator (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y)) (z.1,z.2-s)))
            (((χ z ^ k) • (if |∫ t : ℝ, (h⁻¹*κ (t/h))*(V.indicator (fun y => u y-v y) (z.1,z.2-t))| < e then
              (∫ t : ℝ, (h⁻¹*κ (t/h)) •
                (V.indicator (fun y => G y-H y) (z.1,z.2-t))) else 0) +
              PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e
                (∫ t : ℝ, (h⁻¹*κ (t/h))*(V.indicator (fun y => u y-v y) (z.1,z.2-t))) •
                PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun y => χ y ^ k) z)) = 0) ∧
        ∀ᵐ z ∂volume.restrict C,
          |∫ t : ℝ, (h⁻¹*κ (t/h))*(V.indicator (fun y => u y-v y) (z.1,z.2-t))| < e

private theorem DR101_test_approximation {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (_hU : IsOpen U)
    {u v : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsPParabolic p U u) (hv : PParabolic.IsPParabolic p U v)
    {V : Set (PParabolic.Space n × ℝ)} (hV : IsOpen V)
    (hVcompact : IsCompact (closure V)) (hVsub : closure V ⊆ U)
    {C C' : Set (PParabolic.Space n × ℝ)} (hC : IsCompact C) (hC' : IsCompact C')
    (hCC' : C ⊆ C') (hC'V : C' ⊆ V) {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) κ) (hs : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hn : ∀ t, 0 ≤ κ t) (hi : ∫ t, κ t = 1)
    {χ : PParabolic.Space n × ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ interior C)
    (hχrange : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    {G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hG : PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p V u G) (hH : PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p V v H)
    (hEquation : ∀ h ∈ Ioo 0 h0,
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule (interior C),
        Integrable (fun z =>
          (∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*
            (V.indicator (fun y => u y-v y)) (z.1,z.2-t))*φ.val z+
          inner ℝ
            (∫ s : ℝ, (h⁻¹*κ (s/h)) •
              (V.indicator (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y)) (z.1,z.2-s)))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) (volume.restrict C) ∧
        (∫ z in C,
          (∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*
            (V.indicator (fun y => u y-v y) (z.1,z.2-t)))*φ.val z+
          inner ℝ
            (∫ s : ℝ, (h⁻¹*κ (s/h)) •
              (V.indicator (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y)) (z.1,z.2-s)))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) = 0)
    (k : ℕ) (hk : 2 ≤ k) (_hkp : p.val ≤ k) :
    ∃ e, 0 < e ∧
      ∀ h ∈ Ioo 0 h0,
      ∃ φ : ℕ → PParabolic.Analysis.smoothTestSubmodule (interior C),
        (∀ j, tsupport (φ j).val ⊆ C) ∧
        Tendsto (fun j => eLpNorm
          (fun z => (φ j).val z-χ z ^ k *
            (∫ t : ℝ, (h⁻¹*κ (t/h))*(V.indicator (fun y => u y-v y)) (z.1,z.2-t)))
          p.q (volume.restrict C)) atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm
          (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val z -
            ((χ z ^ k) •
              (∫ t : ℝ, (h⁻¹*κ (t/h)) •
                (V.indicator (fun y => G y-H y) (z.1,z.2-t))) +
              (∫ t : ℝ, (h⁻¹*κ (t/h))*(V.indicator (fun y => u y-v y) (z.1,z.2-t))) •
                PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun y => χ y ^ k) z))
          p.q (volume.restrict C)) atTop (𝓝 0) ∧
        (∀ j, Integrable (fun z =>
          (∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*
            (V.indicator (fun y => u y-v y)) (z.1,z.2-t))*(φ j).val z +
          inner ℝ
            (∫ t : ℝ, (h⁻¹*κ (t/h)) •
              (V.indicator (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y)) (z.1,z.2-t)) )
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val z)) (volume.restrict C) ∧
          (∫ z in C,
            (∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*
              (V.indicator (fun y => u y-v y) (z.1,z.2-t)))*(φ j).val z +
            inner ℝ
              (∫ t : ℝ, (h⁻¹*κ (t/h)) •
                (V.indicator (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y)) (z.1,z.2-t)))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val z)) = 0) ∧
        (∫ z in C,
          (∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*
            (V.indicator (fun y => u y-v y) (z.1,z.2-t))) *
              (χ z ^ k * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e
                (∫ s : ℝ, (h⁻¹*κ (s/h))*(V.indicator (fun y => u y-v y) (z.1,z.2-s)))) +
          inner ℝ
            (∫ s : ℝ, (h⁻¹*κ (s/h)) •
              (V.indicator (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y)) (z.1,z.2-s)))
            (((χ z ^ k) • (if |∫ t : ℝ, (h⁻¹*κ (t/h))*(V.indicator (fun y => u y-v y) (z.1,z.2-t))| < e then
              (∫ t : ℝ, (h⁻¹*κ (t/h)) •
                (V.indicator (fun y => G y-H y) (z.1,z.2-t))) else 0) +
              PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e
                (∫ t : ℝ, (h⁻¹*κ (t/h))*(V.indicator (fun y => u y-v y) (z.1,z.2-t))) •
                PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun y => χ y ^ k) z)) = 0) ∧
        ∀ᵐ z ∂volume.restrict C,
          |∫ t : ℝ, (h⁻¹*κ (t/h))*(V.indicator (fun y => u y-v y) (z.1,z.2-t))| < e := by
  have hUcont : ContinuousOn u (closure V) := hu.1.mono hVsub
  have hVcont : ContinuousOn v (closure V) := hv.1.mono hVsub
  have hUbd : BddAbove ((fun z : PParabolic.Space n × ℝ => |u z|) '' closure V) :=
    hVcompact.bddAbove_image hUcont.abs
  have hVbd : BddAbove ((fun z : PParabolic.Space n × ℝ => |v z|) '' closure V) :=
    hVcompact.bddAbove_image hVcont.abs
  obtain ⟨BU,hBU⟩ := hUbd
  obtain ⟨BV,hBV⟩ := hVbd
  let B := max 0 (max BU BV)
  have hBnonneg : 0 ≤ B := by dsimp [B]; positivity
  have hBboundU : ∀ z ∈ closure V, |u z| ≤ B := by
    intro z hz
    have h := hBU ⟨z,hz,rfl⟩
    dsimp [B]
    exact h.trans ((le_max_left BU BV).trans (le_max_right 0 (max BU BV)))
  have hBboundV : ∀ z ∈ closure V, |v z| ≤ B := by
    intro z hz
    have h := hBV ⟨z,hz,rfl⟩
    dsimp [B]
    exact h.trans ((le_max_right BU BV).trans (le_max_right 0 (max BU BV)))
  let S := B+1
  let M := 2*S
  let e := 2*B+1
  have hSpos : 0 < S := by dsimp [S]; linarith
  have hMnonneg : 0 ≤ M := by dsimp [M]; positivity
  have hepos : 0 < e := by dsimp [e]; linarith
  have hUb : ∀ᵐ z ∂volume.restrict V, 0 ≤ u z+S ∧ u z+S ≤ M := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with z hz
    have habs := hBboundU z (subset_closure hz)
    rw [abs_le] at habs
    constructor <;> dsimp [S,M] <;> linarith [hBnonneg]
  have hVb : ∀ᵐ z ∂volume.restrict V, 0 ≤ v z+S ∧ v z+S ≤ M := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with z hz
    have habs := hBboundV z (subset_closure hz)
    rw [abs_le] at habs
    constructor <;> dsimp [S,M] <;> linarith [hBnonneg]
  have hWraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p V (fun z => u z-v z) (G-H) := hG.1.sub hH.1
  have hWbound : ∀ᵐ z ∂volume.restrict V, ‖u z-v z‖ ≤ 2*B := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with z hz
    rw [Real.norm_eq_abs,abs_le]
    have huAbs := abs_le.mp (hBboundU z (subset_closure hz))
    have hvAbs := abs_le.mp (hBboundV z (subset_closure hz))
    constructor <;> linarith [huAbs.1,huAbs.2,hvAbs.1,hvAbs.2,hBnonneg]
  have hχk : ContDiff ℝ (⊤ : ℕ∞) (fun z => χ z ^ k) := hχ.pow k
  have hχkcompact : HasCompactSupport (fun z => χ z ^ k) :=
    dr101_hasCompactSupport_pow hcχ (by omega)
  have hχksupport : tsupport (fun z => χ z ^ k) ⊆ interior C :=
    (dr101_tsupport_pow_subset (f := χ) (by omega)).trans hsχ
  have hχkbound : ∀ z, ‖χ z ^ k‖ ≤ 1 := by
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hχrange z).1 _)]
    exact pow_le_one₀ (hχrange z).1 (hχrange z).2
  let ζ : BoundedContinuousFunction (PParabolic.Space n × ℝ) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup _ hχk.continuous 1 hχkbound
  have hζcoe : (ζ : PParabolic.Space n × ℝ → ℝ) = fun z => χ z ^ k := by
    simp [ζ, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
  have hζsmooth : ContDiff ℝ (⊤ : ℕ∞) (ζ : PParabolic.Space n × ℝ → ℝ) := by
    simpa only [hζcoe] using hχk
  have hζcompact : HasCompactSupport (ζ : PParabolic.Space n × ℝ → ℝ) := by
    simpa only [hζcoe] using hχkcompact
  have hζsupport : tsupport (ζ : PParabolic.Space n × ℝ → ℝ) ⊆ interior C := by
    simpa only [hζcoe] using hχksupport
  let huShift := dr101_rawEnergy_add_const hG.1 S
  let hvShift := dr101_rawEnergy_add_const hH.1 S
  refine ⟨e,hepos,?_⟩
  intro h hh
  have hActionApprox := huShift.signed_convolution_action_approximation
    hV hvShift hMnonneg hUb hVb hC hC' hCC' hC'V hh0 hbuffer hc hs hks hn hi
    ζ hζsmooth hζcompact hζsupport (h := h) hh (e := e) hepos
  dsimp only at hActionApprox
  obtain ⟨hActInt,φ,hφbound,hφsupport,hφvalue,hφgrad,hφweighted,hφintegrable,hφlimit⟩ :=
    hActionApprox
  simp only [add_sub_add_right_eq_sub] at hφvalue hφgrad hφweighted hφintegrable hφlimit
  have hwhResult := hWraw.time_convolution_bounded_derivative
    hV hC hC' hC'V hbuffer hc hs hks hn hi
    (A := 2*B) (by positivity) hWbound hh
  have hwhSmall : ∀ᵐ z ∂volume.restrict C,
      |(∫ t : ℝ, (h⁻¹*κ (t/h))*(V.indicator (fun y => u y-v y)) (z.1,z.2-t))| < e := by
    filter_upwards [hwhResult.2.2.1] with z hz
    have habs : |(∫ t : ℝ, (h⁻¹*κ (t/h))*(V.indicator (fun y => u y-v y)) (z.1,z.2-t))| ≤ 2*B := by
      simpa only [Real.norm_eq_abs] using hz
    dsimp [e]
    linarith
  have htrunc : (fun z => PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e
      (∫ t : ℝ, (h⁻¹*κ (t/h))*(V.indicator (fun y => u y-v y)) (z.1,z.2-t))) =ᵐ[volume.restrict C]
      fun z => ∫ t : ℝ, (h⁻¹*κ (t/h))*(V.indicator (fun y => u y-v y)) (z.1,z.2-t) := by
    filter_upwards [hwhSmall] with z hz
    have hlow : -e ≤ (∫ t : ℝ, (h⁻¹*κ (t/h))*(V.indicator (fun y => u y-v y)) (z.1,z.2-t)) := by
      dsimp [e]
      linarith [abs_lt.mp hz]
    have hupp : (∫ t : ℝ, (h⁻¹*κ (t/h))*(V.indicator (fun y => u y-v y)) (z.1,z.2-t)) ≤ e := by
      dsimp [e]
      linarith [abs_lt.mp hz]
    simp [PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation, max_eq_right hlow, min_eq_left hupp]
  have htruncIf : (fun z => if |(∫ t : ℝ,
      (h⁻¹*κ (t/h))*(V.indicator (fun y => u y-v y) (z.1,z.2-t)) )| < e then
        (∫ t : ℝ, (h⁻¹*κ (t/h)) • (V.indicator (G-H) (z.1,z.2-t))) else 0) =ᵐ[volume.restrict C]
      fun z => ∫ t : ℝ, (h⁻¹*κ (t/h)) • (V.indicator (G-H) (z.1,z.2-t)) := by
    filter_upwards [hwhSmall] with z hz
    simp [hz]
  have hvalue' : Tendsto (fun j => eLpNorm
      (fun z => (φ j).val z - χ z ^ k *
        (∫ t : ℝ, (h⁻¹*κ (t/h))*(V.indicator (fun y => u y-v y)) (z.1,z.2-t))
       ) p.q (volume.restrict C)) atTop (𝓝 0) := by
    apply hφvalue.congr'
    filter_upwards [] with j
    apply eLpNorm_congr_ae
    filter_upwards [htrunc] with z hz
    rw [hζcoe, hz]
  have hgrad' : Tendsto (fun j => eLpNorm
      (fun z => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val z -
        ((χ z ^ k) •
          (∫ t : ℝ, (h⁻¹*κ (t/h)) •
            (V.indicator (fun y => G y-H y) (z.1,z.2-t))) +
          (∫ t : ℝ, (h⁻¹*κ (t/h))*(V.indicator (fun y => u y-v y)) (z.1,z.2-t)) •
            PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun y => χ y ^ k) z))
      p.q (volume.restrict C)) atTop (𝓝 0) := by
    apply hφgrad.congr'
    filter_upwards [] with j
    apply eLpNorm_congr_ae
    filter_upwards [htrunc,htruncIf] with z hz hIf
    rw [hζcoe,hIf,hz]
    have hGH : G - H = (fun y => G y - H y) := rfl
    rw [hGH]
  have hseq0 : ∀ j, (∫ z in C,
      (∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*
        (V.indicator (fun y => u y-v y) (z.1,z.2-t)))*(φ j).val z +
      inner ℝ
        (∫ s : ℝ, (h⁻¹*κ (s/h)) •
          (V.indicator (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y)) (z.1,z.2-s)))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val z)) = 0 := by
    intro j
    exact (hEquation h hh (φ j)).2
  have hActionZero : (∫ z in C,
      (∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*
        (V.indicator (fun y => u y-v y) (z.1,z.2-t))) *
        (χ z ^ k * PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e
          (∫ s : ℝ, (h⁻¹*κ (s/h))*(V.indicator (fun y => u y-v y) (z.1,z.2-s))) ) +
      inner ℝ
        (∫ s : ℝ, (h⁻¹*κ (s/h)) •
          (V.indicator (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y)) (z.1,z.2-s)))
        (((χ z ^ k) • (if |∫ t : ℝ,
          (h⁻¹*κ (t/h))*(V.indicator (fun y => u y-v y) (z.1,z.2-t))| < e then
            (∫ t : ℝ, (h⁻¹*κ (t/h)) •
              (V.indicator (fun y => G y-H y) (z.1,z.2-t))) else 0) +
          PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.signedTruncation e
            (∫ t : ℝ, (h⁻¹*κ (t/h))*(V.indicator (fun y => u y-v y) (z.1,z.2-t))) •
            PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun y => χ y ^ k) z))) = 0 := by
    have hzero : Tendsto (fun j => (∫ z in C,
        (∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*
          (V.indicator (fun y => u y-v y) (z.1,z.2-t)))*(φ j).val z +
        inner ℝ
          (∫ s : ℝ, (h⁻¹*κ (s/h)) •
            (V.indicator (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y)) (z.1,z.2-s)))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ j).val z))) atTop (𝓝 0) := by
      simpa only [hseq0] using tendsto_const_nhds
    have htarg := tendsto_nhds_unique hφlimit hzero
    convert htarg using 1; congr 1
  refine ⟨φ,hφsupport,hvalue',hgrad',?_,hActionZero,hwhSmall⟩
  intro j
  exact ⟨hφintegrable j,hseq0 j⟩

/-- The even-power cutoff identity for a pair of local weak solutions.
The identity includes the mollification, spatial density, and all-small-width
limit. -/
private def DR101_test_identity_statement {n : ℕ} (p : PParabolic.Exponent)
    {u v : PParabolic.Space n × ℝ → ℝ} {G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    {C : Set (PParabolic.Space n × ℝ)} {χ : PParabolic.Space n × ℝ → ℝ} (m : ℕ) : Prop :=
    (∫ z in C, χ z ^ (2*m) *
      inner ℝ (PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)) (G z-H z)) =
      (1/2 : ℝ) *
        (∫ z in C, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => χ y ^ (2*m)) z * (u z-v z)^2) -
      (2*m : ℝ) *
        (∫ z in C, χ z ^ (2*m-1) * (u z-v z) *
          inner ℝ (PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z))

private theorem DR101_test_identity {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {V : Set (PParabolic.Space n × ℝ)} (hV : IsOpen V)
    {u v : PParabolic.Space n × ℝ → ℝ} {G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hG : PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p V u G) (hH : PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p V v H)
    {C C' : Set (PParabolic.Space n × ℝ)} (hC : IsCompact C) (hC' : IsCompact C')
    (hCC' : C ⊆ C') (hC'V : C' ⊆ V) {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) κ) (hs : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hnκ : ∀ t, 0 ≤ κ t) (hiκ : ∫ t, κ t = 1)
    {χ : PParabolic.Space n × ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ interior C)
    (_hχrange : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    (m : ℕ) (hm : 1 ≤ m) (_hpm : p.val ≤ 2*m)
    (hWtwo : MemLp (fun z => u z-v z) 2 (volume.restrict C'))
    (hJ : MemLp (fun z => PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)) p.dual.q
      (volume.restrict C')) :
    (∫ z in C, χ z ^ (2*m) *
      inner ℝ (PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)) (G z-H z)) =
      (1/2 : ℝ) *
        (∫ z in C, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => χ y ^ (2*m)) z * (u z-v z)^2) -
      (2*m : ℝ) *
        (∫ z in C, χ z ^ (2*m-1) * (u z-v z) *
          inner ℝ (PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z)) := by
  let w : PParabolic.Space n × ℝ → ℝ := fun z => u z-v z
  let J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)
  have hwEnergy : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p V w (G-H) := by
    exact hG.1.sub hH.1
  have hEquation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule V,
      (∫ z in V, -w z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
        inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) = 0 := by
    intro ψ
    have hGu := hG.2 ψ
    have hHv := hH.2 ψ
    have hpoint : (fun z => -w z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
        inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) =
        (fun z => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val z - PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H ψ.val z) := by
      funext z
      simp [w,J,PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,inner_sub_left]
      ring_nf
    calc
      _ = ∫ z in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val z - PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H ψ.val z := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun z => congrFun hpoint z)
      _ = (∫ z in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val z) -
          (∫ z in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H ψ.val z) := integral_sub hGu.1 hHv.1
      _ = 0 := by rw [hGu.2,hHv.2]; ring
  let η : PParabolic.Analysis.smoothTestSubmodule (interior C) :=
    ⟨fun z => χ z ^ m, hχ.pow m,
      dr101_hasCompactSupport_pow hcχ (by omega),
      (dr101_tsupport_pow_subset (f := χ) (by omega)).trans hsχ⟩
  have hsource := PParabolic.Regularity.Internal.Resolutivity.mollifier_limit_product_identity p hn hV hC hC' hCC' hC'V
    hh0 hbuffer hc hs hks hnκ hiκ hwEnergy hWtwo hJ hEquation η
  dsimp only [η,w,J] at hsource
  rcases hsource with ⟨_hlimits,hηidentity⟩
  let k : ℕ := 2*m
  have htime (z : PParabolic.Space n × ℝ) :
      (χ z ^ m) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => χ y ^ m) z =
        (1/2 : ℝ) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => χ y ^ k) z := by
    have hmD := dr101_testTimeDerivative_pow hχ m z
    have hkD := dr101_testTimeDerivative_pow hχ k z
    have hexp : m + (m-1) = 2*m-1 := by omega
    dsimp [k]
    rw [hmD,hkD]
    calc
      χ z ^ m * (↑m * χ z ^ (m-1) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ z) =
          ↑m * (χ z ^ m * χ z ^ (m-1)) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ z := by ring
      _ = ↑m * χ z ^ (2*m-1) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ z := by
        rw [← pow_add,hexp]
      _ = (1/2 : ℝ) * (↑(2*m) * χ z ^ (2*m-1) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ z) := by push_cast; ring
  have hspace (z : PParabolic.Space n × ℝ) :
      2 * (χ z ^ m) * inner ℝ (J z)
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun y => χ y ^ m) z) =
        (k : ℝ) * χ z ^ (k-1) *
          inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z) := by
    have hmD := dr101_testSpatialGradient_pow hχ m z
    have hexp : m + (m-1) = 2*m-1 := by omega
    dsimp [k]
    rw [hmD, inner_smul_right]
    calc
      2 * χ z ^ m * (↑m * χ z ^ (m-1) * inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z)) =
          (2*↑m) * (χ z ^ m * χ z ^ (m-1)) * inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z) := by ring
      _ = (2*↑m) * χ z ^ (2*m-1) * inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z) := by
        rw [← pow_add,hexp]
      _ = ↑(2*m) * χ z ^ (2*m-1) * inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z) := by push_cast; ring
  have hleft : (∫ z in C, (χ z ^ m)^2 * inner ℝ (J z) (G z-H z)) =
      ∫ z in C, χ z ^ k * inner ℝ (J z) (G z-H z) := by
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      change (χ z ^ m) ^ 2 * _ = χ z ^ (2*m) * _
      congr 1
      calc
        (χ z ^ m) ^ 2 = χ z ^ (m*2) := by rw [← pow_mul]
        _ = χ z ^ (2*m) := by rw [Nat.mul_comm m 2]
  have htimeIntegral :
      (∫ z in C, χ z ^ m * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => χ y ^ m) z * w z ^ 2) =
      (1/2 : ℝ) * (∫ z in C, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => χ y ^ k) z * w z ^ 2) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with z
    rw [htime]
    ring
  have hspaceIntegral :
      2 * (∫ z in C, χ z ^ m * w z *
        inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun y => χ y ^ m) z)) =
      (k : ℝ) * (∫ z in C, χ z ^ (k-1) * w z *
        inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z)) := by
    rw [← integral_const_mul, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with z
    have hz := hspace z
    calc
      2 * (χ z ^ m * w z * inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun y => χ y ^ m) z)) =
          w z * (2 * χ z ^ m * inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun y => χ y ^ m) z)) := by ring
      _ = w z * ((k : ℝ) * χ z ^ (k-1) * inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z)) := by rw [hz]
      _ = (k : ℝ) * (χ z ^ (k-1) * w z * inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z)) := by ring
  have hresult0 := hηidentity
  have hresult :
      (∫ z in C, (χ z ^ m)^2 * inner ℝ (J z) (G z-H z)) =
        (∫ z in C, χ z ^ m * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => χ y ^ m) z * w z ^ 2) -
          2 * (∫ z in C, χ z ^ m * w z *
            inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun y => χ y ^ m) z)) := by
    simpa only [J,w,Pi.sub_apply] using hresult0
  rw [hleft,htimeIntegral,hspaceIntegral] at hresult
  simpa only [k,w,J,Pi.sub_apply,Nat.cast_mul,Nat.cast_ofNat] using hresult

/-- The full product-test equation for the fixed time mollification and cutoff. -/
private def DR101_test_untruncated_identity_statement {n : ℕ} (p : PParabolic.Exponent)
    {V C : Set (PParabolic.Space n × ℝ)} (h0 : ℝ) (κ : ℝ → ℝ)
    (u v : PParabolic.Space n × ℝ → ℝ) (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (χ : PParabolic.Space n × ℝ → ℝ) (m : ℕ) : Prop :=
  let w := fun z => u z-v z
  let wh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) =>
    ∫ t : ℝ, (h⁻¹*κ (t/h))*(V.indicator w) (z.1,z.2-t)
  let Gh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) =>
    ∫ t : ℝ, (h⁻¹*κ (t/h)) • (V.indicator (G-H)) (z.1,z.2-t)
  let Fh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) =>
    ∫ t : ℝ, (h⁻¹*κ (t/h)) •
      (V.indicator (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y)) (z.1,z.2-t))
  let dh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) =>
    ∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*(V.indicator w) (z.1,z.2-t)
  ∀ h ∈ Ioo 0 h0,
    (∫ z in C, dh h z*(χ z^(2*m)*wh h z) +
      inner ℝ (Fh h z)
        (χ z^(2*m) • Gh h z + wh h z •
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun y => χ y^(2*m)) z)) = 0

/-- The time integration-by-parts identity for the same fixed mollification. -/
private def DR101_test_time_product_statement {n : ℕ} (_p : PParabolic.Exponent)
    {V C : Set (PParabolic.Space n × ℝ)} (h0 : ℝ) (κ : ℝ → ℝ)
    (u v : PParabolic.Space n × ℝ → ℝ) (χ : PParabolic.Space n × ℝ → ℝ) (m : ℕ) : Prop :=
  let w := fun z => u z-v z
  let wh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) =>
    ∫ t : ℝ, (h⁻¹*κ (t/h))*(V.indicator w) (z.1,z.2-t)
  let dh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) =>
    ∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*(V.indicator w) (z.1,z.2-t)
  ∀ h ∈ Ioo 0 h0,
    (∫ z in C, dh h z*(χ z^(2*m)*wh h z)) =
      -(1/2 : ℝ) * (∫ z in C,
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => χ y^(2*m)) z*(wh h z)^2)

private instance dr101_dual_conjugate (p : PParabolic.Exponent) :
    ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm

/-- The spatial weak-gradient coordinate on the source zero-trace Sobolev space. -/
private def DR101_test_gradientMap {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : PParabolic.FunctionSpaces.ZeroTraceClass p hD →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (volume.restrict D) :=
  (WithLp.sndL p.q ℝ (Lp ℝ p.q (volume.restrict D))
    (Lp (PParabolic.HilbertVec n) p.q (volume.restrict D))).comp
    (PParabolic.FunctionSpaces.zeroTraceGraph p hD).subtypeL

/-- The spatial value coordinate on the source zero-trace Sobolev space. -/
private def DR101_test_valueMap {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) : PParabolic.FunctionSpaces.ZeroTraceClass p hD →L[ℝ]
      Lp ℝ p.q (volume.restrict D) :=
  (WithLp.fstL p.q ℝ (Lp ℝ p.q (volume.restrict D))
    (Lp (PParabolic.HilbertVec n) p.q (volume.restrict D))).comp
    (PParabolic.FunctionSpaces.zeroTraceGraph p hD).subtypeL

/-- The physical Lp flux pairing has operator norm at most one. -/
private theorem dr101_norm_fluxPairing_le_one (p : PParabolic.Exponent)
    {n : ℕ} {μ : Measure (PParabolic.Space n)} :
    ‖PParabolic.Analysis.Internal.fluxLpPairing (n := n) (μ := μ) p‖ ≤ 1 := by
  let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let B : PParabolic.HilbertVec n →L[ℝ] PParabolic.HilbertVec n →L[ℝ] ℝ := innerSL ℝ
  let H := B.holderL μ p.dual.q p.q 1
  have hH : ‖H‖ ≤ 1 := (ContinuousLinearMap.norm_holderL_le B).trans
    (norm_innerSL_le ℝ)
  let I : Lp ℝ 1 μ →L[ℝ] ℝ := L1.integralCLM
  have hI : ‖I‖ ≤ 1 := L1.norm_Integral_le_one
  change ‖B.lpPairing μ p.dual.q p.q‖ ≤ 1
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro g
  change ‖I (H f g)‖ ≤ (1 * ‖f‖) * ‖g‖
  calc
    _ ≤ 1 * ‖H f g‖ := I.le_of_opNorm_le hI _
    _ ≤ 1 * ((1 * ‖f‖) * ‖g‖) := mul_le_mul_of_nonneg_left
      ((H f).le_opNorm g |>.trans (mul_le_mul_of_nonneg_right
        (H.le_of_opNorm_le hH f) (norm_nonneg g))) zero_le_one
    _ = _ := by ring

/-- At a.e. time the actual mollified flux pairs continuously with every
spatial zero-trace Sobolev test, with the source Hölder bound. -/
private def DR101_test_spatial_flux_statement {n : ℕ} (p : PParabolic.Exponent)
    {C : Set (PParabolic.Space n × ℝ)} (h0 : ℝ) (κ : ℝ → ℝ)
    (V : Set (PParabolic.Space n × ℝ))
    (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) : Prop :=
  ∀ h ∈ Ioo 0 h0, ∀ D : Set (PParabolic.Space n), (hD : IsOpen D) →
    IsCompact (closure D) → ∀ a b : ℝ, a < b →
    closure D ×ˢ Icc a b ⊆ interior C →
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∃ L : PParabolic.FunctionSpaces.ZeroTraceClass p hD →L[ℝ] ℝ,
        (∀ ψ, L ψ = ∫ x in D, inner ℝ
          ((fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, (h⁻¹*κ (s/h)) •
            (V.indicator (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y)))
              (z.1,z.2-s)) (x,t)) (DR101_test_gradientMap p hD ψ x)) ∧
        (∀ ψ, ‖L ψ‖ ≤ (eLpNorm
          (fun x => (fun z : PParabolic.Space n × ℝ => ∫ s : ℝ,
            (h⁻¹*κ (s/h)) • (V.indicator
              (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y))) (z.1,z.2-s)) (x,t))
          p.dual.q (volume.restrict D)).toReal *
            ‖DR101_test_gradientMap p hD ψ‖)

/-- The actual mollified flux has its source conjugate-exponent space-time class. -/
private def DR101_test_flux_space_time_statement {n : ℕ} (p : PParabolic.Exponent)
    {C : Set (PParabolic.Space n × ℝ)} (h0 : ℝ) (κ : ℝ → ℝ)
    (V : Set (PParabolic.Space n × ℝ)) (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) : Prop :=
  ∀ h ∈ Ioo 0 h0,
    MemLp (fun z : PParabolic.Space n × ℝ => ∫ s : ℝ,
      (h⁻¹*κ (s/h)) • (V.indicator
        (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y))) (z.1,z.2-s))
      p.dual.q (volume.restrict C)

/-- The countable smooth tests each satisfy the mollified slice equation almost
 everywhere, and one common full-measure set carries its extension to every
 zero-trace Sobolev test. The displayed functionals are continuous Holder
 pairings of the actual time derivative and flux. -/
private def DR101_test_common_time_equation_statement {n : ℕ} (p : PParabolic.Exponent)
    {C : Set (PParabolic.Space n × ℝ)} (h0 : ℝ) (κ : ℝ → ℝ)
    (V : Set (PParabolic.Space n × ℝ)) (u v : PParabolic.Space n × ℝ → ℝ)
    (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) : Prop :=
  ∀ h ∈ Ioo 0 h0,
    ∀ D : Set (PParabolic.Space n), (hD : IsOpen D) → IsCompact (closure D) →
    ∀ a b : ℝ, a < b → closure D ×ˢ Icc a b ⊆ interior C →
      ∃ ψ : ℕ → PParabolic.Space n → ℝ, ∃ hψ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j),
        ∃ hc : ∀ j, HasCompactSupport (ψ j), ∃ hs : ∀ j, tsupport (ψ j) ⊆ D,
          DenseRange (fun j => (⟨PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D (ψ j) (hψ j) (hc j),
            PParabolic.FunctionSpaces.Internal.supportedSmoothPair_mem_zeroTraceGraph p hD (ψ j) (hψ j) (hc j) (hs j)⟩ :
              PParabolic.FunctionSpaces.ZeroTraceClass p hD)) ∧
          (∀ j, ∀ᵐ t ∂volume.restrict (Ioo a b),
            (∫ x in D,
              (∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h) *
                (V.indicator (fun y => u y-v y) (x,t-s))) * ψ j x +
                inner ℝ
                  (∫ s : ℝ, (h⁻¹*κ (s/h)) •
                    (V.indicator (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y)) (x,t-s)))
                  (PParabolic.FunctionSpaces.smoothSpatialGradient (ψ j) x)) = 0) ∧
          ∃ T0 : Set ℝ,
            volume.restrict (Ioo a b) (Ioo a b ∩ T0ᶜ) = 0 ∧
            ∀ t ∈ T0,
              ∃ hdt : MemLp (fun x : PParabolic.Space n => ∫ s : ℝ,
                  (h⁻¹)^2*deriv κ (s/h)*
                    (V.indicator (fun y => u y-v y) (x,t-s))) p.dual.q
                  (volume.restrict D),
                ∃ L : PParabolic.FunctionSpaces.ZeroTraceClass p hD →L[ℝ] ℝ,
                  (∀ ψ, L ψ = ∫ x in D,
                    inner ℝ
                      (∫ s : ℝ, (h⁻¹*κ (s/h)) • (V.indicator
                        (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y)) (x,t-s)))
                      ((DR101_test_gradientMap p hD ψ) x)) ∧
                  (∀ ψ, ‖L ψ‖ ≤ (eLpNorm
                    (fun x => (∫ s : ℝ, (h⁻¹*κ (s/h)) • (V.indicator
                      (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y)) (x,t-s))))
                    p.dual.q (volume.restrict D)).toReal *
                      ‖DR101_test_gradientMap p hD ψ‖) ∧
                  (∀ ψ, (ContinuousLinearMap.mul ℝ ℝ).lpPairing
                      (volume.restrict D) p.dual.q p.q
                      (hdt.toLp (fun x => ∫ s : ℝ,
                        (h⁻¹)^2*deriv κ (s/h)*
                          (V.indicator (fun y => u y-v y) (x,t-s))))
                      (DR101_test_valueMap p hD ψ) + L ψ = 0) ∧
                  (∀ ψ, (∫ x in D,
                    (∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h) *
                      (V.indicator (fun y => u y-v y) (x,t-s))) *
                        (DR101_test_valueMap p hD ψ) x +
                      inner ℝ
                        (∫ s : ℝ, (h⁻¹*κ (s/h)) • (V.indicator
                          (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y)) (x,t-s)))
                        ((DR101_test_gradientMap p hD ψ) x)) = 0)


/-- The fixed cutoff product is a local space-time Sobolev function with its
actual product-rule gradient and compact spatial support. The displayed
identities pin the product to the source exponent `2*m`. -/
private def DR101_test_product_energy_statement {n : ℕ} (p : PParabolic.Exponent)
    {C : Set (PParabolic.Space n × ℝ)} (h0 : ℝ) (κ : ℝ → ℝ)
    (V : Set (PParabolic.Space n × ℝ)) (u v : PParabolic.Space n × ℝ → ℝ)
    (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (χ : PParabolic.Space n × ℝ → ℝ) (m : ℕ) : Prop :=
  ∀ h ∈ Ioo 0 h0,
    let wh : PParabolic.Space n × ℝ → ℝ := fun z =>
      ∫ t : ℝ, (h⁻¹*κ (t/h))*(V.indicator (fun y => u y-v y)) (z.1,z.2-t)
    let gh : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
      ∫ t : ℝ, (h⁻¹*κ (t/h)) •
        (V.indicator (fun y => G y-H y) (z.1,z.2-t))
    let ζ : PParabolic.Space n × ℝ → ℝ := fun z => χ z ^ m * χ z ^ m
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (interior C) (fun z => ζ z * wh z)
      (fun z => ζ z • gh z + wh z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z) ∧
    (∀ z, ζ z = χ z ^ (2*m)) ∧
    (∀ z, PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z = PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun y => χ y ^ (2*m)) z) ∧
    HasCompactSupport (fun z => ζ z * wh z) ∧
    Function.support (fun z => ζ z * wh z) ⊆ tsupport χ ∧
    Function.support (fun z => ζ z • gh z + wh z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z)
      ⊆ tsupport χ

@[irreducible] def _root_.PParabolic.Obstacle.Internal.Resolutivity.DR101_source_spatial_mollification_statement {n : ℕ} (p : PParabolic.Exponent)
    {D K : Set (PParabolic.Space n)} (_hD : IsOpen D)
    (_hKD : K ⊆ D) (q : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (_hzero : ∀ᵐ x ∂volume.restrict D, x ∉ K → q.toFun x = 0) : Prop :=
  PParabolic.FunctionSpaces.HasWeakGradientOn univ (K.indicator q.toFun)
      (fun x i => D.indicator (fun y => q.grad y i) x) ∧
  K.indicator q.toFun =ᵐ[volume.restrict D] q.toFun ∧
  ∃ δ : ℝ, 0 < δ ∧ Metric.cthickening δ K ⊆ D ∧
    ∃ r : ℕ → PParabolic.Analysis.Internal.SpatialLpMollification.Radius,
      Tendsto (fun j => (r j).val) atTop (𝓝 0) ∧
      let F : PParabolic.Space n → ℝ := K.indicator q.toFun
      let a : ℕ → PParabolic.Space n → ℝ := fun j =>
        PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r j) F
      (∀ j, tsupport (a j) ⊆ Metric.cthickening (r j).val K) ∧
      ∃ ξ : ℕ → PParabolic.Space n → ℝ, ∃ ψ : ℕ → PParabolic.Space n → ℝ,
        (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ξ j) ∧ HasCompactSupport (ξ j) ∧
          tsupport (ξ j) ⊆ D) ∧
        (∀ j x, x ∈ tsupport (a j) → ξ j x = 1) ∧
        (∀ j, ψ j = ξ j * a j) ∧
        (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
          tsupport (ψ j) ⊆ D) ∧
        Tendsto (fun j => eLpNorm (fun x => ψ j x-q.toFun x) p.q
          (volume.restrict D)) atTop (𝓝 0) ∧
        ∀ i : Fin n, Tendsto (fun j => eLpNorm
          (fun x => fderiv ℝ (ψ j) x (PParabolic.FunctionSpaces.Internal.basisVec i)-q.grad x i) p.q
          (volume.restrict D)) atTop (𝓝 0)

/-- The actual cutoff product has a Bochner `Lp` time profile in the genuine
zero-trace Sobolev class on every compactly contained spatial region enclosing
its fixed spatial support. Both profile fields are the displayed product and
its product-rule gradient. -/
private def DR101_test_product_Lp0_statement {n : ℕ} (p : PParabolic.Exponent)
    {C : Set (PParabolic.Space n × ℝ)} (h0 : ℝ) (κ : ℝ → ℝ)
    (V : Set (PParabolic.Space n × ℝ)) (u v : PParabolic.Space n × ℝ → ℝ)
    (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (χ : PParabolic.Space n × ℝ → ℝ) (m : ℕ) : Prop :=
  ∀ h ∈ Ioo 0 h0,
    let wh : PParabolic.Space n × ℝ → ℝ := fun z =>
      ∫ t : ℝ, (h⁻¹*κ (t/h))*(V.indicator (fun y => u y-v y)) (z.1,z.2-t)
    let gh : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
      ∫ t : ℝ, (h⁻¹*κ (t/h)) •
        (V.indicator (fun y => G y-H y) (z.1,z.2-t))
    let ζ : PParabolic.Space n × ℝ → ℝ := fun z => χ z ^ m * χ z ^ m
    HasCompactSupport (fun z => ζ z * wh z) ∧
    Function.support (fun z => ζ z * wh z) ⊆ tsupport χ ∧
    Function.support (fun z => ζ z • gh z + wh z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z)
      ⊆ tsupport χ ∧
    ∀ D : Set (PParabolic.Space n), (hD : IsOpen D) →
      (_hDcompact : IsCompact (closure D)) →
      ∀ a b : ℝ, a < b → closure D ×ˢ Icc a b ⊆ interior C →
      (hKD : Prod.fst '' tsupport χ ⊆ D) →
      ∃ z : ℝ → PParabolic.Sobolev p hD,
        MemLp z p.q (volume.restrict (Ioo a b)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo a b),
          ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
            (fun x => ζ (x,t) * wh (x,t)) ∧
          ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D]
            (fun x => ζ (x,t) • gh (x,t) + wh (x,t) •
              PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ (x,t)) ∧
          (z t).val ∈ PParabolic.FunctionSpaces.zeroTraceGraph p hD ∧
          ∃ q : PParabolic.FunctionSpaces.W1pFunction D p.q,
            q.toFun =ᵐ[volume.restrict D] (fun x => ζ (x,t) * wh (x,t)) ∧
            (∀ i : Fin n, (fun x => q.grad x i) =ᵐ[volume.restrict D]
              (fun x => (ζ (x,t) • gh (x,t) + wh (x,t) •
                PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ (x,t)) i)) ∧
            ∃ hzero : ∀ᵐ x ∂volume.restrict D,
              x ∉ Prod.fst '' tsupport χ → q.toFun x = 0,
              @PParabolic.Obstacle.Internal.Resolutivity.DR101_source_spatial_mollification_statement n p D
                (Prod.fst '' tsupport χ) hD hKD q hzero

/-- A zero-extension, spatial convolution, and cutoff sequence for a compactly
supported `W^{1,p}` function. -/
private theorem DR101_source_spatial_mollification {n : ℕ} (p : PParabolic.Exponent)
    {D K : Set (PParabolic.Space n)} (hD : IsOpen D) (hK : IsCompact K)
    (hKD : K ⊆ D) (q : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hzero : ∀ᵐ x ∂volume.restrict D, x ∉ K → q.toFun x = 0) :
    @PParabolic.Obstacle.Internal.Resolutivity.DR101_source_spatial_mollification_statement n p D K hD hKD q hzero := by
  classical
  unfold PParabolic.Obstacle.Internal.Resolutivity.DR101_source_spatial_mollification_statement
  let F : PParabolic.Space n → ℝ := K.indicator q.toFun
  let G : PParabolic.Space n → PParabolic.Space n := fun x i => D.indicator (fun y => q.grad y i) x
  have hF : MemLp F p.q volume :=
    (memLp_indicator_iff_restrict hK.measurableSet).2
      (q.memLp.mono_measure (Measure.restrict_mono hKD le_rfl))
  have hG (i : Fin n) : MemLp (fun x => G x i) p.q volume :=
    (memLp_indicator_iff_restrict hD.measurableSet).2 (q.gradMemLp i)
  have hFzero : F =ᵐ[volume] D.indicator q.toFun := by
    have h := (ae_restrict_iff' hD.measurableSet).1 hzero
    filter_upwards [h] with x hx
    dsimp only [F]
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK, indicator_of_mem (hKD hxK)]
    · rw [indicator_of_notMem hxK]
      by_cases hxD : x ∈ D
      · rw [indicator_of_mem hxD, hx hxD hxK]
      · rw [indicator_of_notMem hxD]
  have hweak : PParabolic.FunctionSpaces.HasWeakGradientOn univ F G :=
    (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := (PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_zeroExtension p hD hK hKD q hzero))
      (hFzero.symm.filter_mono (ae_mono Measure.restrict_le_self))
      (fun _ => EventuallyEq.rfl))
  have hFs : Function.support F ⊆ K := by
    intro x hx
    by_contra hxK
    exact hx (indicator_of_notMem hxK _)
  have hFc : HasCompactSupport F := by
    apply HasCompactSupport.intro hK
    intro x hx
    exact Function.notMem_support.mp (fun hy => hx (hFs hy))
  have hFu : F =ᵐ[volume.restrict D] q.toFun := by
    filter_upwards [hFzero.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem hD.measurableSet] with x hx hxD
    exact hx.trans (indicator_of_mem hxD _)
  have hGu (i : Fin n) : (fun x => G x i) =ᵐ[volume.restrict D]
      (fun x => q.grad x i) := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hxD
    exact indicator_of_mem hxD _
  obtain ⟨δ,hδ,hbuffer⟩ := hK.exists_cthickening_subset_open hD hKD
  let r : ℕ → PParabolic.Analysis.Internal.SpatialLpMollification.Radius := fun j =>
    ⟨min δ (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j).val,
      lt_min hδ (PParabolic.Analysis.Internal.SpatialLpMollification.sequenceRadius j).property⟩
  have hr : Tendsto (fun j => (r j).val) atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds : Tendsto (fun _ : ℕ => δ) atTop (𝓝 δ)).min
      PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_sequenceRadius
    simpa only [min_eq_right hδ.le] using ht
  let a : ℕ → PParabolic.Space n → ℝ := fun j => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r j) F
  have ha (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (a j) :=
    PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_smooth p hF _
  have hac (j : ℕ) : HasCompactSupport (a j) :=
    (PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n (r j)).convolution
      (lsmul ℝ ℝ) hFc
  have hthick (j : ℕ) : tsupport (a j) ⊆ Metric.cthickening (r j).val K :=
    PParabolic.FunctionSpaces.Internal.CompactSobolev.tsupport_smooth_subset_cthickening hFs (r j)
  have has (j : ℕ) : tsupport (a j) ⊆ D :=
    (hthick j).trans
      ((Metric.cthickening_mono (min_le_left _ _) K).trans hbuffer)
  have hcutoff (j : ℕ) :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff (hac j).isCompact hD (has j)
  choose ξ hξ hcξ hsξ _hξrange hξone using hcutoff
  let ψ : ℕ → PParabolic.Space n → ℝ := fun j => ξ j * a j
  have hξone' (j : ℕ) (x : PParabolic.Space n) (hx : x ∈ tsupport (a j)) : ξ j x = 1 :=
    subset_of_mem_nhdsSet (hξone j) hx
  have hψeq (j : ℕ) : ψ j = a j := by
    funext x
    by_cases hx : x ∈ tsupport (a j)
    · simp [ψ, hξone' j x hx]
    · rw [show ψ j x = ξ j x * a j x by rfl,
        image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have hψsmooth (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ψ j) := by
    rw [hψeq j]
    exact ha j
  have hψcompact (j : ℕ) : HasCompactSupport (ψ j) := by
    rw [hψeq j]
    exact hac j
  have hψsupport (j : ℕ) : tsupport (ψ j) ⊆ D := by
    rw [hψeq j]
    exact has j
  have hconv {f : PParabolic.Space n → ℝ} (hf : MemLp f p.q volume) :
      Tendsto (fun j => eLpNorm
        (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r j) f x-f x) p.q volume)
        atTop (𝓝 0) :=
    PParabolic.Analysis.Internal.SpatialLpMollification.tendsto_eLpNorm_convolution_sub p hf
      (fun j => (PParabolic.Analysis.Internal.SpatialLpMollification.contDiff_kernel n (r j)).continuous)
      (fun j => PParabolic.Analysis.Internal.SpatialLpMollification.hasCompactSupport_kernel n (r j))
      (fun j => PParabolic.Analysis.Internal.SpatialLpMollification.kernel_nonneg n (r j))
      (fun j => PParabolic.Analysis.Internal.SpatialLpMollification.integral_kernel n (r j)) hr
      (fun j _ hx => PParabolic.Analysis.Internal.SpatialLpMollification.norm_le_radius_of_kernel_ne_zero (r j) hx)
  have hval : Tendsto (fun j => eLpNorm (fun x => a j x-q.toFun x)
      p.q (volume.restrict D)) atTop (𝓝 0) := by
    have ht : Tendsto (fun j => eLpNorm (fun x => a j x-F x)
        p.q (volume.restrict D)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hconv hF)
        (fun _ => zero_le) (fun _ => eLpNorm_restrict_le _ _ _ _)
    apply ht.congr
    intro j
    exact eLpNorm_congr_ae (EventuallyEq.rfl.sub hFu)
  have hgrad (i : Fin n) : Tendsto (fun j => eLpNorm
      (fun x => fderiv ℝ (a j) x (PParabolic.FunctionSpaces.Internal.basisVec i)-q.grad x i)
      p.q (volume.restrict D)) atTop (𝓝 0) := by
    have ht : Tendsto (fun j => eLpNorm
        (fun x => PParabolic.Analysis.Internal.SpatialLpMollification.smooth (r j) (fun y => G y i) x-G x i)
        p.q (volume.restrict D)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hconv (hG i))
        (fun _ => zero_le) (fun _ => eLpNorm_restrict_le _ _ _ _)
    apply ht.congr
    intro j
    apply eLpNorm_congr_ae
    filter_upwards [hGu i] with x hx
    rw [PParabolic.FunctionSpaces.Internal.SpatialLpMollification.fderiv_smooth_apply p hF (hweak i), hx]
  have hψval : Tendsto (fun j => eLpNorm (fun x => ψ j x-q.toFun x)
      p.q (volume.restrict D)) atTop (𝓝 0) := by
    apply hval.congr
    intro j
    exact eLpNorm_congr_ae (Eventually.of_forall (fun x => by rw [hψeq j]))
  have hψgrad (i : Fin n) : Tendsto (fun j => eLpNorm
      (fun x => fderiv ℝ (ψ j) x (PParabolic.FunctionSpaces.Internal.basisVec i)-q.grad x i)
      p.q (volume.restrict D)) atTop (𝓝 0) := by
    apply (hgrad i).congr
    intro j
    apply eLpNorm_congr_ae
    have hf := congrArg (fderiv ℝ) (hψeq j)
    filter_upwards [] with x
    rw [hf]
  refine ⟨hweak,hFu,δ,hδ,hbuffer,r,hr,hthick,ξ,ψ,?_,?_,?_,?_,hψval,?_⟩
  · intro j
    exact ⟨hξ j,hcξ j,hsξ j⟩
  · exact fun j x hx => hξone' j x hx
  · intro j
    funext x
    rfl
  · intro j
    exact ⟨hψsmooth j,hψcompact j,hψsupport j⟩
  · intro i
    exact hψgrad i

/-- The product-slice sequence formed by zero extension, spatial convolution,
and cutoff. -/
private def DR101_test_product_slice_sequence_statement {n : ℕ} (p : PParabolic.Exponent)
    {C : Set (PParabolic.Space n × ℝ)} (h0 : ℝ) (κ : ℝ → ℝ)
    (V : Set (PParabolic.Space n × ℝ)) (u v : PParabolic.Space n × ℝ → ℝ)
    (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (χ : PParabolic.Space n × ℝ → ℝ) (m : ℕ) : Prop :=
  @DR101_test_product_Lp0_statement n p C h0 κ V u v G H χ m

/-- A countable family of genuine compactly supported smooth spatial tests is
 dense in the project spatial zero-trace Sobolev class. -/
private theorem DR101_test_countable_dense_smooth {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDcompact : IsCompact (closure D)) :
    ∃ ψ : ℕ → PParabolic.Space n → ℝ, ∃ hψ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j),
      ∃ hc : ∀ j, HasCompactSupport (ψ j),
      ∃ hs : ∀ j, tsupport (ψ j) ⊆ D,
        DenseRange (fun j => (⟨PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D (ψ j) (hψ j) (hc j),
          PParabolic.FunctionSpaces.Internal.supportedSmoothPair_mem_zeroTraceGraph p hD (ψ j) (hψ j) (hc j) (hs j)⟩ :
            PParabolic.FunctionSpaces.ZeroTraceClass p hD)) := by
  classical
  let S : Set (PParabolic.FunctionSpaces.ZeroTraceClass p hD) :=
    {z | z.val ∈ PParabolic.FunctionSpaces.Internal.supportedSmoothPairs p D}
  have himage : Subtype.val '' S = PParabolic.FunctionSpaces.Internal.supportedSmoothPairs p D := by
    apply Set.Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact hz
    · intro z hz
      exact ⟨⟨z, PParabolic.FunctionSpaces.Internal.supportedSmoothPairs_subset_zeroTraceGraph p hD hz⟩, hz, rfl⟩
  have hclosure := IsEmbedding.subtypeVal.closure_eq_preimage_closure_image S
  rw [himage, ← PParabolic.FunctionSpaces.Internal.zeroTraceGraph_eq_closure_supportedSmoothPairs p hD] at hclosure
  have hclosureAll : closure S = (Set.univ : Set (PParabolic.FunctionSpaces.ZeroTraceClass p hD)) := by
    rw [hclosure]
    ext z
    exact ⟨fun _ => True.intro, fun _ => z.property⟩
  have hS : Dense S := by
    rw [dense_iff_closure_eq]
    exact hclosureAll
  let ψ₀ : PParabolic.Space n → ℝ := 0
  have hψ₀ : ContDiff ℝ (⊤ : ℕ∞) ψ₀ := contDiff_const
  have hc₀ : HasCompactSupport ψ₀ := by
    simpa [ψ₀] using (HasCompactSupport.zero : HasCompactSupport (0 : PParabolic.Space n → ℝ))
  have hs₀ : tsupport ψ₀ ⊆ D := by simp [ψ₀]
  let z₀ : PParabolic.FunctionSpaces.ZeroTraceClass p hD :=
    ⟨PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D ψ₀ hψ₀ hc₀,
      PParabolic.FunctionSpaces.Internal.supportedSmoothPair_mem_zeroTraceGraph p hD ψ₀ hψ₀ hc₀ hs₀⟩
  have hz₀ : z₀ ∈ S := ⟨ψ₀,hψ₀,hc₀,hs₀,rfl⟩
  let _ : Nonempty ↥S := ⟨⟨z₀,hz₀⟩⟩
  have hDfinite : volume D < ∞ :=
    lt_of_le_of_lt (measure_mono subset_closure) hDcompact.measure_lt_top
  let hDb : Bornology.IsBounded D := hDcompact.isBounded.subset subset_closure
  let _ : Fact (p.q ≠ ⊤) := ⟨p.q_lt_top.ne⟩
  let _ : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let _ : TopologicalSpace.SeparableSpace (PParabolic.FunctionSpaces.ZeroTraceClass p hD) := inferInstance
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (↥S)
  have hdense := hS.denseRange_val.comp hu continuous_subtype_val
  have hrepr (j : ℕ) : ∃ f : PParabolic.Space n → ℝ, ∃ hf : ContDiff ℝ (⊤ : ℕ∞) f,
      ∃ hcf : HasCompactSupport f, ∃ hsf : tsupport f ⊆ D,
        (u j : PParabolic.FunctionSpaces.ZeroTraceClass p hD) =
          (⟨PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D f hf hcf,
            PParabolic.FunctionSpaces.Internal.supportedSmoothPair_mem_zeroTraceGraph p hD f hf hcf hsf⟩ :
              PParabolic.FunctionSpaces.ZeroTraceClass p hD) := by
    rcases (u j).property with ⟨f,hf,hcf,hsf,hval⟩
    refine ⟨f,hf,hcf,hsf,?_⟩
    apply Subtype.ext
    exact hval
  choose ψ hψ hc hs hrepr using hrepr
  refine ⟨ψ,hψ,hc,hs,?_⟩
  let zseq : ℕ → PParabolic.FunctionSpaces.ZeroTraceClass p hD := fun j =>
    ⟨PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D (ψ j) (hψ j) (hc j),
      PParabolic.FunctionSpaces.Internal.supportedSmoothPair_mem_zeroTraceGraph p hD (ψ j) (hψ j) (hc j) (hs j)⟩
  have hrange : Set.range zseq = Set.range (fun j => (u j : PParabolic.FunctionSpaces.ZeroTraceClass p hD)) := by
    ext z
    constructor
    · rintro ⟨j,hz⟩
      exact ⟨j,(hrepr j).trans hz⟩
    · rintro ⟨j,hz⟩
      exact ⟨j,(hrepr j).symm.trans hz⟩
  change Dense (Set.range zseq)
  rw [hrange]
  exact hdense

private theorem dr101_test_slice_ae_smooth {n : ℕ} (p : PParabolic.Exponent)
    {C : Set (PParabolic.Space n × ℝ)} {D : Set (PParabolic.Space n)}
    (hDcompact : IsCompact (closure D)) {a b : ℝ}
    (hbox : closure D ×ˢ Icc a b ⊆ interior C)
    (dh : PParabolic.Space n × ℝ → ℝ) (Fh : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hDh : MemLp dh p.dual.q (volume.restrict C))
    (hFh : MemLp Fh p.dual.q (volume.restrict C))
    (hEquation : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (interior C),
      Integrable (fun z => dh z * φ.val z +
        inner ℝ (Fh z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) (volume.restrict C) ∧
      (∫ z in C, dh z * φ.val z +
        inner ℝ (Fh z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) = 0)
    (ψ : PParabolic.Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ D) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      (∫ x in D, dh (x,t) * ψ x +
        inner ℝ (Fh (x,t)) (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x)) = 0 := by
  classical
  let μ : Measure (PParabolic.Space n) := volume.restrict D
  let ν : Measure ℝ := volume.restrict (Ioo a b)
  have hDfinite : volume D < ∞ :=
    lt_of_le_of_lt (measure_mono subset_closure) hDcompact.measure_lt_top
  have hμ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDfinite.ne
  have hν : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hrect : D ×ˢ Ioo a b ⊆ C := by
    intro z hz
    exact interior_subset (hbox ⟨subset_closure hz.1,
      Ioo_subset_Icc_self hz.2⟩)
  have hDhCprod : MemLp dh p.dual.q ((volume.prod volume).restrict C) := by
    simpa only [← Measure.volume_eq_prod] using hDh
  have hFhCprod : MemLp Fh p.dual.q ((volume.prod volume).restrict C) := by
    simpa only [← Measure.volume_eq_prod] using hFh
  have hle' : (volume.prod volume).restrict (D ×ˢ Ioo a b) ≤
      (volume.prod volume).restrict C := Measure.restrict_mono hrect le_rfl
  have hDhProd : MemLp dh p.dual.q (μ.prod ν) := by
    have ht := hDhCprod.mono_measure hle'
    simpa only [μ, ν, Measure.prod_restrict] using ht
  have hFhProd : MemLp Fh p.dual.q (μ.prod ν) := by
    have ht := hFhCprod.mono_measure hle'
    simpa only [μ, ν, Measure.prod_restrict] using ht
  have hψD : MemLp ψ p.q μ :=
    (hψ.continuous.memLp_of_hasCompactSupport hcψ).restrict D
  have hgradD : MemLp (PParabolic.FunctionSpaces.smoothSpatialGradient ψ) p.q μ :=
    PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p hψ hcψ
  have hψProd : MemLp (fun z : PParabolic.Space n × ℝ => ψ z.1) p.q (μ.prod ν) :=
    hψD.comp_fst ν
  have hgradProd : MemLp (fun z : PParabolic.Space n × ℝ => PParabolic.FunctionSpaces.smoothSpatialGradient ψ z.1)
      p.q (μ.prod ν) := hgradD.comp_fst ν
  let q : PParabolic.Space n × ℝ → ℝ := fun z =>
    dh z * ψ z.1 + inner ℝ (Fh z) (PParabolic.FunctionSpaces.smoothSpatialGradient ψ z.1)
  have hq : Integrable q (μ.prod ν) := by
    have ht := hDhProd.integrable_mul hψProd
    have hg := PParabolic.Analysis.Internal.integrable_dual_inner p hFhProd hgradProd
    change Integrable (fun z => dh z * ψ z.1 +
      inner ℝ (Fh z) (PParabolic.FunctionSpaces.smoothSpatialGradient ψ z.1)) (μ.prod ν)
    exact ht.add hg
  let g : ℝ → ℝ := fun t => ∫ x in D,
    dh (x,t) * ψ x + inner ℝ (Fh (x,t)) (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x)
  have hg : Integrable g ν := by
    change Integrable (fun t => ∫ x, q (x,t) ∂μ) ν
    simpa only [q, g, μ] using hq.integral_prod_right
  have hqintegrable (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
      (hcθ : HasCompactSupport θ) (hsθ : tsupport θ ⊆ Ioo a b) :
      Integrable (fun z : PParabolic.Space n × ℝ => θ z.2 * q z) (μ.prod ν) := by
    have hθν : MemLp θ ∞ ν := hθ.continuous.memLp_of_hasCompactSupport hcθ
    have hθprod : MemLp (fun z : PParabolic.Space n × ℝ => θ z.2) ∞ (μ.prod ν) :=
      hθν.comp_snd μ
    exact hq.mul_of_top_right hθprod
  have htimeTest (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
      (hcθ : HasCompactSupport θ) (hsθ : tsupport θ ⊆ Ioo a b) :
      (∫ t in Ioo a b, θ t * g t) = 0 := by
    let φ : PParabolic.Analysis.smoothTestSubmodule (interior C) :=
      ⟨PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest ψ θ,
        PParabolic.Equation.Internal.LocalEnergy.Weak.contDiff_tensorTest hψ hθ,
        PParabolic.Equation.Internal.LocalEnergy.Weak.hasCompactSupport_tensorTest hcψ hcθ,
        (PParabolic.Equation.Internal.LocalEnergy.Weak.tsupport_tensorTest_subset ψ θ).trans
          (prod_mono hsψ hsθ |>.trans fun z hz => hbox ⟨subset_closure hz.1,
            Ioo_subset_Icc_self hz.2⟩)⟩
    have hpoint (z : PParabolic.Space n × ℝ) :
        dh z * φ.val z + inner ℝ (Fh z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) =
          θ z.2 * q z := by
      change dh z * PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest ψ θ z +
        inner ℝ (Fh z)
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest ψ θ) z) = _
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.testSpatialGradient_tensorTest
        (hψ.of_le (by simp)) (hθ.of_le (by simp))]
      rw [inner_smul_right]
      simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest, q]
      ring
    have hzero (z : PParabolic.Space n × ℝ) (hz : z ∉ D ×ˢ Ioo a b) :
        θ z.2 * q z = 0 := by
      by_cases hx : z.1 ∈ D
      · have ht : z.2 ∉ Ioo a b := by
          intro ht
          exact hz ⟨hx, ht⟩
        have hθz : θ z.2 = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hm => ht (hsθ hm))
        rw [hθz, zero_mul]
      · have hψz : ψ z.1 = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hm => hx (hsψ hm))
        have hgradz : PParabolic.FunctionSpaces.smoothSpatialGradient ψ z.1 = 0 := by
          apply PiLp.ext
          intro i
          have hnotψ : z.1 ∉ tsupport ψ := fun hm => hx (hsψ hm)
          have hfd : fderiv ℝ ψ z.1 = 0 := fderiv_of_notMem_tsupport ℝ hnotψ
          change (fderiv ℝ ψ z.1) (PParabolic.FunctionSpaces.Internal.basisVec i) = 0
          rw [hfd]
          simp
        simp [q, hψz, hgradz]
    have hCzero (z : PParabolic.Space n × ℝ) (hz : z ∉ C) : θ z.2 * q z = 0 :=
      hzero z (fun hm => hz (hrect hm))
    have hCintegral : (∫ z in C, θ z.2 * q z) = 0 := by
      calc
        _ = ∫ z in C,
            dh z * φ.val z + inner ℝ (Fh z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) := by
              apply integral_congr_ae
              exact Eventually.of_forall fun z => (hpoint z).symm
        _ = 0 := (hEquation φ).2
    have hrectIntegral : (∫ z in D ×ˢ Ioo a b, θ z.2 * q z) = 0 := by
      calc
        _ = ∫ z, θ z.2 * q z :=
          setIntegral_eq_integral_of_forall_compl_eq_zero hzero
        _ = ∫ z in C, θ z.2 * q z :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero hCzero).symm
        _ = 0 := hCintegral
    have hprodIntegral : (∫ z, θ z.2 * q z ∂μ.prod ν) = 0 := by
      simpa only [μ, ν, Measure.prod_restrict, ← Measure.volume_eq_prod] using
        hrectIntegral
    have hiter := integral_prod_symm _ (hqintegrable θ hθ hcθ hsθ)
    have hinner (t : ℝ) :
        (∫ x, θ t * q (x,t) ∂μ) = θ t * g t := by
      rw [integral_const_mul]
    have houter : (fun t : ℝ => θ t * g t) =
        (fun t => ∫ x, θ t * q (x,t) ∂μ) := by
      funext t
      exact (hinner t).symm
    calc
      _ = ∫ t, θ t * g t ∂ν := by rfl
      _ = ∫ t, ∫ x, θ t * q (x,t) ∂μ ∂ν := by
        rw [houter]
      _ = ∫ z, θ z.2 * q z ∂μ.prod ν := hiter.symm
      _ = 0 := hprodIntegral
  have hgOn : IntegrableOn g (Ioo a b) volume := by
    simpa only [IntegrableOn, ν] using hg
  have hLoc : LocallyIntegrableOn g (Ioo a b) volume := hgOn.locallyIntegrableOn
  have hAE := (isOpen_Ioo : IsOpen (Ioo a b)).ae_eq_zero_of_integral_contDiff_smul_eq_zero
    hLoc (by
      intro θ hθ hcθ hsθ
      have hzero (t : ℝ) (ht : t ∉ Ioo a b) : θ t * g t = 0 := by
        rw [image_eq_zero_of_notMem_tsupport (fun hm => ht (hsθ hm)), zero_mul]
      calc
        _ = ∫ t in Ioo a b, θ t * g t :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
        _ = 0 := htimeTest θ hθ hcθ hsθ)
  filter_upwards [ae_restrict_of_ae hAE, ae_restrict_mem measurableSet_Ioo] with t ht hz
  exact ht hz

private theorem dr101_test_common_time_fixed {n : ℕ} (p : PParabolic.Exponent)
    {C : Set (PParabolic.Space n × ℝ)} {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDcompact : IsCompact (closure D)) (h : ℝ) (κ : ℝ → ℝ)
    (V : Set (PParabolic.Space n × ℝ)) (u v : PParabolic.Space n × ℝ → ℝ)
    (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) {a b : ℝ}
    (_hab : a < b) (hbox : closure D ×ˢ Icc a b ⊆ interior C)
    (dh : PParabolic.Space n × ℝ → ℝ) (Fh : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hDhEq : ∀ z, dh z = ∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h) *
      (V.indicator (fun y => u y-v y) (z.1,z.2-s)))
    (hFhEq : ∀ z, Fh z = ∫ s : ℝ, (h⁻¹*κ (s/h)) •
      (V.indicator (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y)) (z.1,z.2-s)))
    (hDh : MemLp dh p.dual.q (volume.restrict C))
    (hFh : MemLp Fh p.dual.q (volume.restrict C))
    (hEquation : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (interior C),
      Integrable (fun z => dh z * φ.val z +
        inner ℝ (Fh z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) (volume.restrict C) ∧
      (∫ z in C, dh z * φ.val z +
        inner ℝ (Fh z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) = 0)
    (hFlux : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∃ L : PParabolic.FunctionSpaces.ZeroTraceClass p hD →L[ℝ] ℝ,
        (∀ ψ, L ψ = ∫ x in D, inner ℝ
          ((fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, (h⁻¹*κ (s/h)) •
            (V.indicator (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y)))
              (z.1,z.2-s)) (x,t)) ((DR101_test_gradientMap p hD ψ) x)) ∧
        (∀ ψ, ‖L ψ‖ ≤ (eLpNorm
          (fun x => (fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, (h⁻¹*κ (s/h)) •
            (V.indicator (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y)))
              (z.1,z.2-s)) (x,t)) p.dual.q (volume.restrict D)).toReal *
            ‖DR101_test_gradientMap p hD ψ‖)) :
    ∃ ψ : ℕ → PParabolic.Space n → ℝ, ∃ hψ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j),
      ∃ hcψ : ∀ j, HasCompactSupport (ψ j),
        ∃ hsψ : ∀ j, tsupport (ψ j) ⊆ D,
          DenseRange (fun j => (⟨PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D (ψ j) (hψ j) (hcψ j),
            PParabolic.FunctionSpaces.Internal.supportedSmoothPair_mem_zeroTraceGraph p hD (ψ j) (hψ j) (hcψ j) (hsψ j)⟩ :
              PParabolic.FunctionSpaces.ZeroTraceClass p hD)) ∧
          (∀ j, ∀ᵐ t ∂volume.restrict (Ioo a b),
            (∫ x in D,
              (∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h) *
                (V.indicator (fun y => u y-v y) (x,t-s))) * ψ j x +
                inner ℝ
                  (∫ s : ℝ, (h⁻¹*κ (s/h)) •
                    (V.indicator (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y)) (x,t-s)))
                  (PParabolic.FunctionSpaces.smoothSpatialGradient (ψ j) x)) = 0) ∧
    ∃ T0 : Set ℝ,
      volume.restrict (Ioo a b) (Ioo a b ∩ T0ᶜ) = 0 ∧
      ∀ t ∈ T0,
        ∃ hdt : MemLp (fun x : PParabolic.Space n => ∫ s : ℝ,
          (h⁻¹)^2*deriv κ (s/h) * (V.indicator (fun y => u y-v y) (x,t-s)))
          p.dual.q (volume.restrict D),
        ∃ L : PParabolic.FunctionSpaces.ZeroTraceClass p hD →L[ℝ] ℝ,
          (∀ ψ, L ψ = ∫ x in D, inner ℝ
            ((fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, (h⁻¹*κ (s/h)) •
              (V.indicator (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y))
                (z.1,z.2-s))) (x,t)) ((DR101_test_gradientMap p hD ψ) x)) ∧
          (∀ ψ, ‖L ψ‖ ≤ (eLpNorm
            (fun x => (fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, (h⁻¹*κ (s/h)) •
              (V.indicator (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y))
                (z.1,z.2-s))) (x,t)) p.dual.q (volume.restrict D)).toReal *
              ‖DR101_test_gradientMap p hD ψ‖) ∧
          (∀ ψ, (((ContinuousLinearMap.mul ℝ ℝ).lpPairing
              (volume.restrict D) p.dual.q p.q
              (hdt.toLp (fun x : PParabolic.Space n => ∫ s : ℝ,
                (h⁻¹)^2*deriv κ (s/h) *
                  (V.indicator (fun y => u y-v y) (x,t-s))))
              (DR101_test_valueMap p hD ψ) + L ψ) = 0)) ∧
          (∀ ψ, ((∫ x in D,
            (∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h) *
              (V.indicator (fun y => u y-v y) (x,t-s))) *
                (DR101_test_valueMap p hD ψ) x +
              inner ℝ
                (∫ s : ℝ, (h⁻¹*κ (s/h)) • (V.indicator
                  (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y)) (x,t-s)))
                ((DR101_test_gradientMap p hD ψ) x)) = 0)) := by
  classical
  let μ : Measure (PParabolic.Space n) := volume.restrict D
  let ν : Measure ℝ := volume.restrict (Ioo a b)
  have hDfinite : volume D < ∞ :=
    lt_of_le_of_lt (measure_mono subset_closure) hDcompact.measure_lt_top
  have hμ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDfinite.ne
  have hν : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hrect : D ×ˢ Ioo a b ⊆ C := by
    intro z hz
    exact interior_subset (hbox ⟨subset_closure hz.1,
      Ioo_subset_Icc_self hz.2⟩)
  have hDhCprod : MemLp dh p.dual.q ((volume.prod volume).restrict C) := by
    simpa only [← Measure.volume_eq_prod] using hDh
  have hFhCprod : MemLp Fh p.dual.q ((volume.prod volume).restrict C) := by
    simpa only [← Measure.volume_eq_prod] using hFh
  have hle' : (volume.prod volume).restrict (D ×ˢ Ioo a b) ≤
      (volume.prod volume).restrict C := Measure.restrict_mono hrect le_rfl
  have hDhProd : MemLp dh p.dual.q (μ.prod ν) := by
    have ht := hDhCprod.mono_measure hle'
    simpa only [μ, ν, Measure.prod_restrict] using ht
  have hFhProd : MemLp Fh p.dual.q (μ.prod ν) := by
    have ht := hFhCprod.mono_measure hle'
    simpa only [μ, ν, Measure.prod_restrict] using ht
  have hDhSection : ∀ᵐ t ∂ν, MemLp (fun x => dh (x,t)) p.dual.q μ := by
    exact @PParabolic.Analysis.Internal.ae_memLp_sections (PParabolic.Space n) ℝ ℝ _ _ _ μ ν hμ hν
      p.dual dh hDhProd
  have hFhSection : ∀ᵐ t ∂ν, MemLp (fun x => Fh (x,t)) p.dual.q μ := by
    exact @PParabolic.Analysis.Internal.ae_memLp_sections (PParabolic.Space n) ℝ (PParabolic.HilbertVec n) _ _ _ μ ν hμ hν
      p.dual Fh hFhProd
  obtain ⟨ψ,hψ,hcψ,hsψ,hdense⟩ := DR101_test_countable_dense_smooth p hD hDcompact
  let zseq : ℕ → PParabolic.FunctionSpaces.ZeroTraceClass p hD := fun j =>
    ⟨PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D (ψ j) (hψ j) (hcψ j),
      PParabolic.FunctionSpaces.Internal.supportedSmoothPair_mem_zeroTraceGraph p hD (ψ j) (hψ j) (hcψ j) (hsψ j)⟩
  have hsmoothAE (j : ℕ) : ∀ᵐ t ∂ν,
      (∫ x in D, dh (x,t) * ψ j x +
        inner ℝ (Fh (x,t)) (PParabolic.FunctionSpaces.smoothSpatialGradient (ψ j) x)) = 0 :=
    dr101_test_slice_ae_smooth p hDcompact hbox dh Fh hDh hFh hEquation
      (ψ j) (hψ j) (hcψ j) (hsψ j)
  have hAllSmooth : ∀ᵐ t ∂ν, ∀ j, (∫ x in D, dh (x,t) * ψ j x +
      inner ℝ (Fh (x,t)) (PParabolic.FunctionSpaces.smoothSpatialGradient (ψ j) x)) = 0 :=
    ae_all_iff.mpr (fun j => hsmoothAE j)
  let dhSlice : ℝ → PParabolic.Space n → ℝ := fun t x => dh (x,t)
  let FhSlice : ℝ → PParabolic.Space n → PParabolic.HilbertVec n := fun t x => Fh (x,t)
  let Good : ℝ → Prop := fun t => t ∈ Ioo a b ∧
      (∀ j, (∫ x in D, dh (x,t) * ψ j x +
        inner ℝ (Fh (x,t)) (PParabolic.FunctionSpaces.smoothSpatialGradient (ψ j) x)) = 0) ∧
      MemLp (dhSlice t) p.dual.q μ ∧ MemLp (FhSlice t) p.dual.q μ ∧
      (∃ L : PParabolic.FunctionSpaces.ZeroTraceClass p hD →L[ℝ] ℝ,
        (∀ ψ₀, L ψ₀ = ∫ x in D, inner ℝ
          ((fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, (h⁻¹*κ (s/h)) •
            (V.indicator (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y))
              (z.1,z.2-s))) (x,t)) ((DR101_test_gradientMap p hD ψ₀) x)) ∧
        (∀ ψ₀, ‖L ψ₀‖ ≤ (eLpNorm
          (fun x => (fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, (h⁻¹*κ (s/h)) •
            (V.indicator (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y))
              (z.1,z.2-s))) (x,t)) p.dual.q μ).toReal *
            ‖DR101_test_gradientMap p hD ψ₀‖))
  have hT0AE : ∀ᵐ t ∂ν, Good t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hAllSmooth,
      hDhSection, hFhSection, hFlux] with t htI hsmooth hdt hft hL
    exact ⟨htI, hsmooth, hdt, hft, hL⟩
  let T0 : Set ℝ := {t | Good t}
  have hnull : ν (Ioo a b \ T0) = 0 := by
    have hcomp : ν T0ᶜ = 0 := (ae_iff.mp hT0AE)
    exact measure_mono_null (by
      intro t ht
      exact ht.2) hcomp
  have hDhFun : dh = fun z : PParabolic.Space n × ℝ =>
      ∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h) *
        (V.indicator (fun y => u y-v y) (z.1,z.2-s)) := by
    funext z
    exact hDhEq z
  have hFhFun : Fh = fun z : PParabolic.Space n × ℝ =>
      ∫ s : ℝ, (h⁻¹*κ (s/h)) •
        (V.indicator (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y)) (z.1,z.2-s)) := by
    funext z
    exact hFhEq z
  have hsmoothSourceAE : ∀ j, ∀ᵐ t ∂ν,
      (∫ x in D,
        (∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h) *
          (V.indicator (fun y => u y-v y) (x,t-s))) * ψ j x +
          inner ℝ
            (∫ s : ℝ, (h⁻¹*κ (s/h)) •
              (V.indicator (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y)) (x,t-s)))
            (PParabolic.FunctionSpaces.smoothSpatialGradient (ψ j) x)) = 0 := by
    intro j
    filter_upwards [hsmoothAE j] with t ht
    simpa only [hDhFun,hFhFun] using ht
  refine ⟨ψ,hψ,hcψ,hsψ,hdense,hsmoothSourceAE,T0,?_ ,?_⟩
  · simpa only [ν, Set.sdiff_eq] using hnull
  ·
    intro t ht
    rcases ht with ⟨htI,hEqSeq,hdt0,hft0,hLdata⟩
    let dhSource : PParabolic.Space n → ℝ := fun x => ∫ s : ℝ,
      (h⁻¹)^2*deriv κ (s/h) * (V.indicator (fun y => u y-v y) (x,t-s))
    have hdhEqSlice : dhSlice t =ᵐ[μ] dhSource := by
      filter_upwards [] with x
      change dh (x,t) = _
      exact hDhEq (x,t)
    have hdt : MemLp dhSource p.dual.q μ := by
      refine ⟨hdt0.1.congr hdhEqSlice, ?_⟩
      rw [← eLpNorm_congr_ae hdhEqSlice]
      exact hdt0.2
    refine ⟨hdt, ?_⟩
    rcases hLdata with ⟨L,hLrepr,hLbound⟩
    let P := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p.dual.q p.q
    let Ltime : PParabolic.FunctionSpaces.ZeroTraceClass p hD →L[ℝ] ℝ :=
      (P (hdt.toLp dhSource)).comp (DR101_test_valueMap p hD)
    let Ltotal : PParabolic.FunctionSpaces.ZeroTraceClass p hD →L[ℝ] ℝ := Ltime + L
    have hTimeSmooth (j : ℕ) : Ltime (zseq j) =
        ∫ x in D, dh (x,t) * ψ j x := by
      have hvAE : (DR101_test_valueMap p hD (zseq j) : PParabolic.Space n → ℝ) =ᵐ[μ]
          fun x => ψ j x := by
        change (zseq j).val.fst =ᵐ[μ] fun x => ψ j x
        simp only [zseq, PParabolic.FunctionSpaces.Internal.supportedSmoothPair, WithLp.toLp_fst]
        exact ((hψ j).continuous.memLp_of_hasCompactSupport (hcψ j)).restrict D |>.coeFn_toLp
      change P (hdt.toLp dhSource) (DR101_test_valueMap p hD (zseq j)) = _
      rw [ContinuousLinearMap.lpPairing_eq_integral]
      apply integral_congr_ae
      filter_upwards [hdt.coeFn_toLp,hvAE] with x hx₁ hx₂
      change (ContinuousLinearMap.mul ℝ ℝ)
        ((hdt.toLp dhSource : Lp ℝ p.dual.q μ) x)
        ((DR101_test_valueMap p hD (zseq j) : Lp ℝ p.q μ) x) = _
      rw [hx₁,hx₂]
      change (∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h) *
        (V.indicator (fun y => u y-v y) (x,t-s))) * ψ j x = dh (x,t) * ψ j x
      rw [← hDhEq (x,t)]
    have hFluxSmooth (j : ℕ) : L (zseq j) =
        ∫ x in D, inner ℝ (Fh (x,t)) (PParabolic.FunctionSpaces.smoothSpatialGradient (ψ j) x) := by
      rw [hLrepr]
      apply integral_congr_ae
      have hgAE : (DR101_test_gradientMap p hD (zseq j) : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μ]
          fun x => PParabolic.FunctionSpaces.smoothSpatialGradient (ψ j) x := by
        change (zseq j).val.snd =ᵐ[μ] fun x => PParabolic.FunctionSpaces.smoothSpatialGradient (ψ j) x
        simp only [zseq,PParabolic.FunctionSpaces.Internal.supportedSmoothPair,WithLp.toLp_snd]
        exact (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (hψ j) (hcψ j)).coeFn_toLp
      filter_upwards [hgAE] with x hx
      rw [hx, ← hFhEq (x,t)]
    have hzeroDense : ∀ j, Ltotal (zseq j) = 0 := by
      intro j
      change Ltime (zseq j) + L (zseq j) = 0
      have hψD : MemLp (ψ j) p.q μ :=
        ((hψ j).continuous.memLp_of_hasCompactSupport (hcψ j)).restrict D
      have hgradD : MemLp (PParabolic.FunctionSpaces.smoothSpatialGradient (ψ j)) p.q μ :=
        PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (hψ j) (hcψ j)
      have hIntVal : Integrable (fun x => dh (x,t) * ψ j x) μ := hdt0.integrable_mul hψD
      have hIntGrad : Integrable (fun x => inner ℝ (Fh (x,t))
          (PParabolic.FunctionSpaces.smoothSpatialGradient (ψ j) x)) μ := PParabolic.Analysis.Internal.integrable_dual_inner p hft0 hgradD
      have hsum := hEqSeq j
      rw [integral_add hIntVal hIntGrad] at hsum
      rw [hTimeSmooth j,hFluxSmooth j]
      exact hsum
    have hzeroAll : ∀ z : PParabolic.FunctionSpaces.ZeroTraceClass p hD, Ltotal z = 0 := by
      have hclosed : IsClosed {z : PParabolic.FunctionSpaces.ZeroTraceClass p hD | Ltotal z = 0} :=
        isClosed_eq Ltotal.continuous continuous_const
      have hseq : ∀ j, zseq j ∈ {z : PParabolic.FunctionSpaces.ZeroTraceClass p hD | Ltotal z = 0} := hzeroDense
      intro z
      exact @isClosed_property ℕ (PParabolic.FunctionSpaces.ZeroTraceClass p hD) _ zseq
        (fun z => Ltotal z = 0) hdense hclosed hseq z
    have hpairEq : ∀ ψ₀ : PParabolic.FunctionSpaces.ZeroTraceClass p hD,
        P (hdt.toLp dhSource) (DR101_test_valueMap p hD ψ₀) + L ψ₀ = 0 := by
      intro ψ₀
      change Ltime ψ₀ + L ψ₀ = 0
      exact hzeroAll ψ₀
    have hscalarEq : ∀ ψ₀ : PParabolic.FunctionSpaces.ZeroTraceClass p hD,
        (∫ x in D,
          (∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h) *
            (V.indicator (fun y => u y-v y) (x,t-s))) *
              (DR101_test_valueMap p hD ψ₀) x +
            inner ℝ
              (∫ s : ℝ, (h⁻¹*κ (s/h)) • (V.indicator
                (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y)) (x,t-s)))
              ((DR101_test_gradientMap p hD ψ₀) x)) = 0 := by
      intro ψ₀
      have hLtime : (P (hdt.toLp dhSource)
          (DR101_test_valueMap p hD ψ₀)) = ∫ x in D,
          (∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h) *
            (V.indicator (fun y => u y-v y) (x,t-s))) *
              (DR101_test_valueMap p hD ψ₀) x := by
        rw [ContinuousLinearMap.lpPairing_eq_integral]
        apply integral_congr_ae
        filter_upwards [hdt.coeFn_toLp] with x hx
        change (ContinuousLinearMap.mul ℝ ℝ)
          ((hdt.toLp dhSource : Lp ℝ p.dual.q μ) x)
          ((DR101_test_valueMap p hD ψ₀ : Lp ℝ p.q μ) x) = _
        rw [hx]
        change (∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h) *
          (V.indicator (fun y => u y-v y) (x,t-s))) *
            (DR101_test_valueMap p hD ψ₀) x = _
        rw [← hDhEq (x,t)]
      have hLflux : L ψ₀ = ∫ x in D,
          inner ℝ
            (∫ s : ℝ, (h⁻¹*κ (s/h)) • (V.indicator
              (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y)) (x,t-s)))
            ((DR101_test_gradientMap p hD ψ₀) x) := by
        rw [hLrepr]
      have hIntVal : Integrable (fun x =>
          (∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h) *
            (V.indicator (fun y => u y-v y) (x,t-s))) *
              (DR101_test_valueMap p hD ψ₀) x) μ := by
        exact hdt.integrable_mul (Lp.memLp (DR101_test_valueMap p hD ψ₀))
      have hIntGrad : Integrable (fun x =>
          inner ℝ
            (∫ s : ℝ, (h⁻¹*κ (s/h)) • (V.indicator
              (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y)) (x,t-s)))
            ((DR101_test_gradientMap p hD ψ₀) x)) μ := by
        have hg := PParabolic.Analysis.Internal.integrable_dual_inner p hft0
          (Lp.memLp (DR101_test_gradientMap p hD ψ₀))
        have hg' : Integrable (fun x => inner ℝ (Fh (x,t))
            ((DR101_test_gradientMap p hD ψ₀) x)) μ := by
          simpa only [FhSlice] using hg
        exact hg'.congr (Eventually.of_forall fun x =>
          congrArg (fun Y : PParabolic.HilbertVec n => inner ℝ Y
            ((DR101_test_gradientMap p hD ψ₀) x)) (hFhEq (x,t)))
      have hz := hpairEq ψ₀
      rw [hLtime,hLflux] at hz
      rw [integral_add hIntVal hIntGrad]
      exact hz
    refine ⟨L,hLrepr,hLbound,?_⟩
    constructor
    · exact hpairEq
    · exact hscalarEq
private theorem dr101_test_product_Lp0_of_energy {n : ℕ} (p : PParabolic.Exponent)
    {C : Set (PParabolic.Space n × ℝ)} (h0 : ℝ) (κ : ℝ → ℝ)
    (V : Set (PParabolic.Space n × ℝ)) (u v : PParabolic.Space n × ℝ → ℝ)
    (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (χ : PParabolic.Space n × ℝ → ℝ) (m : ℕ)
    (hm : 1 ≤ m)
    (hcχ : HasCompactSupport χ)
    (hProductEnergy : @DR101_test_product_energy_statement n p C h0 κ V u v G H χ m) :
    @DR101_test_product_Lp0_statement n p C h0 κ V u v G H χ m := by
  classical
  dsimp only [DR101_test_product_Lp0_statement]
  intro h hh
  have hK : IsCompact (Prod.fst '' tsupport χ) :=
    hcχ.isCompact.image continuous_fst
  obtain ⟨hRaw, _hpow, _hgradpow, hcompact, hprodSupport, hgradSupport⟩ :=
    hProductEnergy h hh
  refine ⟨hcompact,hprodSupport,hgradSupport,?_⟩
  intro D hD hDcompact a b hab hbox hKD
  have hEnergy := hRaw.2.2 D hD hDcompact a b hab hbox
  obtain ⟨z, hz, hsec⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := hEnergy) hD
    (hDcompact.isBounded.subset subset_closure))
  refine ⟨z, hz, ?_⟩
  filter_upwards [hsec] with t hs
  rcases hs with ⟨hvalue, hgradient⟩
  have hvalueZero : ∀ᵐ x ∂volume.restrict D,
      x ∉ Prod.fst '' tsupport χ → (z t).val.fst x = 0 := by
    filter_upwards [hvalue] with x hx hxK
    have hχ : (x,t) ∉ tsupport χ := by
      intro hxt
      exact hxK ⟨(x,t),hxt,rfl⟩
    have hχzero : χ (x,t) = 0 := image_eq_zero_of_notMem_tsupport hχ
    have hm0 : m ≠ 0 := by omega
    have hzero : (χ (x,t) ^ m * χ (x,t) ^ m) *
        (∫ s : ℝ, (h⁻¹*κ (s/h))*(V.indicator
          (fun y => u y-v y) (x,t-s))) = 0 := by
      simp [hχzero, hm0]
    rw [hx]
    exact hzero
  have hzeroTrace := PParabolic.Sobolev.mem_zeroTraceGraph_of_compact_ae_support
    p hD (z t) hK hKD hvalueZero
  let q : PParabolic.FunctionSpaces.W1pFunction D p.q :=
    { toFun := (z t).val.fst
      grad := fun x i => (z t).val.snd x i
      memLp := Lp.memLp (z t).val.fst
      gradMemLp := fun i => (Lp.memLp (z t).val.snd).eval_piLp i
      hasWeakGradient := (z t).property }
  have hzero : ∀ᵐ x ∂volume.restrict D,
      x ∉ Prod.fst '' tsupport χ → q.toFun x = 0 := by
    filter_upwards [hvalueZero] with x hx hxK
    simpa [q] using hx hxK
  refine ⟨hvalue,hgradient,hzeroTrace,q,hvalue,?_,hzero,?_⟩
  · intro i
    filter_upwards [hgradient] with x hx
    simpa [q] using congrArg (fun y : PParabolic.HilbertVec n => y i) hx
  · exact DR101_source_spatial_mollification p hD hK hKD q hzero

private theorem dr101_denseRange_subseq_tendsto {X : Type*} [MetricSpace X]
    (s : ℕ → X) (hdense : DenseRange s) (x : X) :
    ∃ σ : ℕ → ℕ, Tendsto (fun j => s (σ j)) atTop (𝓝 x) := by
  classical
  have happ : ∀ j : ℕ, ∃ k : ℕ, dist (s k) x < 1 / ((j : ℝ) + 1) := by
    intro j
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    obtain ⟨k,hk⟩ := hdense.exists_dist_lt x (one_div_pos.mpr hj)
    exact ⟨k, by simpa only [dist_comm] using hk⟩
  choose σ hσ using happ
  refine ⟨σ, ?_⟩
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt ε⁻¹
  refine ⟨N, fun j hj => ?_⟩
  calc
    dist (s (σ j)) x < 1 / ((j : ℝ) + 1) := hσ j
    _ ≤ 1 / ((N : ℝ) + 1) := by
      apply one_div_le_one_div_of_le
      · positivity
      · exact_mod_cast Nat.add_le_add_right hj 1
    _ < ε := by
      apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)).2
      have hNreal : ε⁻¹ < (N : ℝ) := hN
      have hmul : 1 < ε * (N : ℝ) := by
        calc
          1 = ε * ε⁻¹ := (mul_inv_cancel₀ hε.ne').symm
          _ < ε * (N : ℝ) := mul_lt_mul_of_pos_left hNreal hε
      nlinarith

/-- The fixed countable smooth spatial family has, at almost every time, a
subsequence converging in the actual zero-trace `W^{1,p}` space to the fixed
cutoff-mollified value and gradient profile. -/
private theorem DR101_test_product_slice_sequence_of_energy {n : ℕ} (p : PParabolic.Exponent)
    {C : Set (PParabolic.Space n × ℝ)} (h0 : ℝ) (κ : ℝ → ℝ)
    (V : Set (PParabolic.Space n × ℝ)) (u v : PParabolic.Space n × ℝ → ℝ)
    (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (χ : PParabolic.Space n × ℝ → ℝ) (m : ℕ)
    (hm : 1 ≤ m) (hcχ : HasCompactSupport χ)
    (hProductEnergy : @DR101_test_product_energy_statement n p C h0 κ V u v G H χ m) :
    @DR101_test_product_slice_sequence_statement n p C h0 κ V u v G H χ m := by
  exact dr101_test_product_Lp0_of_energy p h0 κ V u v G H χ m hm hcχ
    hProductEnergy

private theorem DR101_test {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    {u v : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsPParabolic p U u) (hv : PParabolic.IsPParabolic p U v)
    {V : Set (PParabolic.Space n × ℝ)} (hV : IsOpen V)
    (hVcompact : IsCompact (closure V)) (hVsub : closure V ⊆ U)
    {C C' : Set (PParabolic.Space n × ℝ)} (hC : IsCompact C) (hC' : IsCompact C')
    (hCC' : C ⊆ C') (hC'V : C' ⊆ V) {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) κ) (hs : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hnκ : ∀ t, 0 ≤ κ t)
    (hiκ : ∫ t, κ t = 1)
    {χ : PParabolic.Space n × ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ interior C)
    (_hχrange : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    (m : ℕ) (hm : 1 ≤ m) (_hpm : p.val ≤ 2*m) :
    ∃ G H, ∃ (_hG : PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p V u G),
      ∃ (_hH : PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p V v H),
      ∃ (_hEquation : ∀ h ∈ Ioo 0 h0,
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule (interior C),
          Integrable (fun z =>
            (∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*
              (V.indicator (fun y => u y-v y)) (z.1,z.2-t))*φ.val z+
            inner ℝ
              (∫ s : ℝ, (h⁻¹*κ (s/h)) •
                (V.indicator (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y)) (z.1,z.2-s)))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) (volume.restrict C) ∧
          (∫ z in C,
            (∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*
              (V.indicator (fun y => u y-v y) (z.1,z.2-t)))*φ.val z+
            inner ℝ
              (∫ s : ℝ, (h⁻¹*κ (s/h)) •
                (V.indicator (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y)) (z.1,z.2-s)))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) = 0),
      let w := fun z => u z-v z
      let kh := fun h t : ℝ => h⁻¹*κ (t/h)
      let wh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) =>
        ∫ t : ℝ, kh h t*(V.indicator w) (z.1,z.2-t)
      let dh := fun (h : ℝ) (z : PParabolic.Space n × ℝ) =>
        ∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*(V.indicator w) (z.1,z.2-t)
      (∀ h ∈ Ioo 0 h0,
        MemLp (dh h) ∞ (volume.restrict C) ∧
        MemLp (dh h) 2 (volume.restrict C) ∧
        MemLp (dh h) p.q (volume.restrict C) ∧
        MemLp (dh h) p.dual.q (volume.restrict C) ∧
        (∃ L : Lp ℝ p.q (volume.restrict C) →L[ℝ] ℝ,
          ∀ f, (hf : MemLp f p.q (volume.restrict C)) →
            L (hf.toLp f) = ∫ z, dh h z*f z ∂volume.restrict C) ∧
        ∀ᵐ z ∂volume.restrict C,
          HasDerivAt (fun t => wh h (z.1,t)) (dh h z) z.2) ∧
      (∃ _hWtwo : MemLp (fun z => u z-v z) 2 (volume.restrict C'),
       ∃ _hJ : MemLp (fun z => PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)) p.dual.q
          (volume.restrict C'),
        @DR101_test_identity_statement n p u v G H C χ m ∧
        @DR101_test_approximation_statement n p V C h0 κ u v G H χ (2*m) ∧
        @DR101_test_product_energy_statement n p C h0 κ V u v G H χ m ∧
        @DR101_test_product_Lp0_statement n p C h0 κ V u v G H χ m ∧
        @DR101_test_product_slice_sequence_statement n p C h0 κ V u v G H χ m ∧
        @DR101_test_untruncated_identity_statement n p V C h0 κ u v G H χ m ∧
        @DR101_test_time_product_statement n p V C h0 κ u v χ m ∧
        @DR101_test_spatial_flux_statement n p C h0 κ V G H ∧
        @DR101_test_flux_space_time_statement n p C h0 κ V G H ∧
        @DR101_test_common_time_equation_statement n p C h0 κ V u v G H ∧
        (∀ (D : Set (PParabolic.Space n)) (hD : IsOpen D)
            (_hDcompact : IsCompact (closure D)),
          ∃ ψ : ℕ → PParabolic.Space n → ℝ, ∃ hψ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j),
            ∃ hc : ∀ j, HasCompactSupport (ψ j),
            ∃ hs : ∀ j, tsupport (ψ j) ⊆ D,
              DenseRange (fun j => (⟨PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D (ψ j) (hψ j) (hc j),
                PParabolic.FunctionSpaces.Internal.supportedSmoothPair_mem_zeroTraceGraph p hD (ψ j) (hψ j) (hc j) (hs j)⟩ :
                  PParabolic.FunctionSpaces.ZeroTraceClass p hD)))) := by
  obtain ⟨G,H,hG,hH,_hW,_hD,hJ,hWtwo,hEquation,_hOriginalDifference,hConvolutions⟩ :=
    DR101_convolution_node_bundle hU hu hv hV hVcompact hVsub
      hC hC' hCC' hC'V hh0 hbuffer hc hs hks hnκ hiκ
  dsimp only at hConvolutions
  rcases hConvolutions with ⟨hMollifiedMembership,_hValue,_hValue2,_hGradient,_hFlux,
    hDerivative,_hMollifiedEnergy⟩
  have hApprox := DR101_test_approximation hU hu hv hV hVcompact hVsub
    hC hC' hCC' hC'V hh0 hbuffer hc hs hks hnκ hiκ
    hχ hcχ hsχ _hχrange hG hH hEquation (2*m) (by omega)
    (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using _hpm)
  let η : PParabolic.Analysis.smoothTestSubmodule (interior C) :=
    ⟨fun z => χ z ^ m, hχ.pow m,
      dr101_hasCompactSupport_pow hcχ (by omega),
      (dr101_tsupport_pow_subset (f := χ) (by omega)).trans hsχ⟩
  let w : PParabolic.Space n × ℝ → ℝ := fun z => u z-v z
  let J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
    fun z => PParabolic.Equation.pFlux p (G z)-PParabolic.Equation.pFlux p (H z)
  have hWraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p V w (G-H) := hG.1.sub hH.1
  have hRawEquation : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule V,
      (∫ z in V, -w z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
        inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) = 0 := by
    intro ψ
    have hGu := hG.2 ψ
    have hHv := hH.2 ψ
    have hpoint : (fun z => -w z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
        inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) =
        (fun z => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val z - PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H ψ.val z) := by
      funext z
      simp [w,J,PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,inner_sub_left]
      ring_nf
    calc
      _ = ∫ z in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val z - PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H ψ.val z := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun z => congrFun hpoint z)
      _ = (∫ z in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val z) -
          (∫ z in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H ψ.val z) := integral_sub hGu.1 hHv.1
      _ = 0 := by rw [hGu.2,hHv.2]; ring
  have hProductEnergy :
      @DR101_test_product_energy_statement n p C h0 κ V u v G H χ m := by
    dsimp only [DR101_test_product_energy_statement]
    intro h hh
    have hstep := PParabolic.Regularity.Internal.Resolutivity.mollified_product_test_step p hn hV hC hC' hCC' hC'V
      hh0 hbuffer hc hs hks hnκ hiκ hWraw hWtwo hJ hRawEquation η hh
    dsimp only [η,w,J] at hstep
    rcases hstep with ⟨_hwh2,_hwhp,_hghp,_hJhp,_hdh2,_hderiv,
      _hspaceEq,_hcutoffData,hEprod,_hproductIdentity,_htimeIdentity,_hfluxIdentity⟩
    have hGH : G-H = (fun y : PParabolic.Space n × ℝ => G y-H y) := by
      funext y
      rfl
    rw [hGH] at hEprod
    have hm0 : m ≠ 0 := by omega
    have hpow (z : PParabolic.Space n × ℝ) : χ z ^ m * χ z ^ m = χ z ^ (2*m) := by
      calc
        χ z ^ m * χ z ^ m = (χ z ^ m) ^ 2 := by ring
        _ = χ z ^ (m*2) := by rw [pow_mul]
        _ = χ z ^ (2*m) := by rw [Nat.mul_comm]
    have hfunpow : (fun y : PParabolic.Space n × ℝ => χ y ^ m * χ y ^ m) =
        (fun y => χ y ^ (2*m)) := funext hpow
    have hgradpowfun := congrArg PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient hfunpow
    have hgradpow : ∀ z, PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun y => χ y ^ m * χ y ^ m) z =
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun y => χ y ^ (2*m)) z := by
      intro z
      exact congrFun hgradpowfun z
    have hcζ : HasCompactSupport (fun z : PParabolic.Space n × ℝ => χ z ^ m * χ z ^ m) := by
      exact (dr101_hasCompactSupport_pow hcχ (by omega)).mul_left
    have hpowfun : (fun z : PParabolic.Space n × ℝ => χ z ^ m * χ z ^ m) =
        (fun z => χ z ^ (2*m)) := funext hpow
    have hζsupport : tsupport (fun z : PParabolic.Space n × ℝ => χ z ^ m * χ z ^ m) ⊆
        tsupport χ := by
      rw [hpowfun]
      exact dr101_tsupport_pow_subset (f := χ) (by omega)
    have hgradζsupport : tsupport (fun z : PParabolic.Space n × ℝ =>
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun y => χ y ^ m * χ y ^ m) z) ⊆ tsupport χ :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.tsupport_testSpatialGradient_subset
        (fun y => χ y ^ m * χ y ^ m)).trans hζsupport
    have hprodGradSupport : Function.support (fun z : PParabolic.Space n × ℝ =>
        (χ z ^ m * χ z ^ m) •
          (∫ t : ℝ, (h⁻¹*κ (t/h)) •
            (V.indicator (fun y => G y-H y)) (z.1,z.2-t)) +
        (∫ t : ℝ, (h⁻¹*κ (t/h)) *
            (V.indicator (fun y => u y-v y)) (z.1,z.2-t)) •
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun y => χ y ^ m * χ y ^ m) z)
        ⊆ tsupport χ := by
      intro z hz
      by_contra hzχ
      have hχz : χ z = 0 := image_eq_zero_of_notMem_tsupport hzχ
      have hcoeff : χ z ^ m * χ z ^ m = 0 := by simp [hχz, hm0]
      have hzGrad : z ∉ tsupport (fun y : PParabolic.Space n × ℝ =>
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun x => χ x ^ m * χ x ^ m) y) :=
        fun hz' => hzχ (hgradζsupport hz')
      have hgradz : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun y => χ y ^ m * χ y ^ m) z = 0 :=
        image_eq_zero_of_notMem_tsupport hzGrad
      apply hz
      simp [hcoeff, hgradz]
    have hprodSupport : Function.support (fun z : PParabolic.Space n × ℝ =>
        χ z ^ m * χ z ^ m *
          (∫ t : ℝ, (h⁻¹*κ (t/h))*(V.indicator (fun y => u y-v y) (z.1,z.2-t))))
        ⊆ tsupport χ := by
      intro z hz
      by_contra hzχ
      have hχz : χ z = 0 := image_eq_zero_of_notMem_tsupport hzχ
      apply hz
      simp [hχz, hm0]
    refine ⟨?_, hpow, hgradpow, ?_, hprodSupport, hprodGradSupport⟩
    · exact hEprod
    · change HasCompactSupport ((fun z : PParabolic.Space n × ℝ => χ z ^ m * χ z ^ m) *
          (fun z => ∫ t : ℝ, (h⁻¹*κ (t/h)) *
            (V.indicator (fun y => u y-v y)) (z.1,z.2-t)))
      exact hcζ.mul_right
  have hProductLp0 := dr101_test_product_Lp0_of_energy p h0 κ V u v G H χ m hm
    hcχ hProductEnergy
  have hProductSliceSequence := DR101_test_product_slice_sequence_of_energy
    p h0 κ V u v G H χ m hm hcχ hProductEnergy
  have hUntruncated :
      @DR101_test_untruncated_identity_statement n p V C h0 κ u v G H χ m := by
    dsimp only [DR101_test_untruncated_identity_statement]
    intro h hh
    have hstep := PParabolic.Regularity.Internal.Resolutivity.mollified_product_test_step p hn hV hC hC' hCC' hC'V
      hh0 hbuffer hc hs hks hnκ hiκ hWraw hWtwo hJ hRawEquation η hh
    dsimp only [η,w,J] at hstep
    rcases hstep with ⟨_hwh2,_hwhp,_hghp,_hJhp,_hdh2,_hderiv,
      _hspaceEq,_hcutoffData,_hproductEnergy,hproductIdentity,htimeIdentity,_hfluxIdentity⟩
    have hpowfun : (fun z => χ z ^ m * χ z ^ m) =
        (fun z => χ z ^ (2*m)) := by
      funext z
      calc
        χ z ^ m * χ z ^ m = (χ z ^ m)^2 := by ring
        _ = χ z ^ (m*2) := by rw [pow_mul]
        _ = χ z ^ (2*m) := by rw [Nat.mul_comm]
    have hgrad : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun z => χ z ^ m * χ z ^ m) =
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun z => χ z ^ (2*m)) := congrArg PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient hpowfun
    have hpow (z : PParabolic.Space n × ℝ) : χ z ^ m * χ z ^ m = χ z ^ (2*m) :=
      congrFun hpowfun z
    simpa only [hpow,hgrad] using hproductIdentity
  have hTimeProduct :
      @DR101_test_time_product_statement n p V C h0 κ u v χ m := by
    dsimp only [DR101_test_time_product_statement]
    intro h hh
    have hstep := PParabolic.Regularity.Internal.Resolutivity.mollified_product_test_step p hn hV hC hC' hCC' hC'V
      hh0 hbuffer hc hs hks hnκ hiκ hWraw hWtwo hJ hRawEquation η hh
    dsimp only [η,w,J] at hstep
    rcases hstep with ⟨_hwh2,_hwhp,_hghp,_hJhp,_hdh2,_hderiv,
      _hspaceEq,_hcutoffData,_hproductEnergy,_hproductIdentity,htimeIdentity,_hfluxIdentity⟩
    have hpowfun : (fun z => χ z ^ m * χ z ^ m) =
        (fun z => χ z ^ (2*m)) := by
      funext z
      calc
        χ z ^ m * χ z ^ m = (χ z ^ m)^2 := by ring
        _ = χ z ^ (m*2) := by rw [pow_mul]
        _ = χ z ^ (2*m) := by rw [Nat.mul_comm]
    have hpow (z : PParabolic.Space n × ℝ) : χ z ^ m * χ z ^ m = χ z ^ (2*m) :=
      congrFun hpowfun z
    have htimeCoeff (z : PParabolic.Space n × ℝ) :
        χ z ^ m * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => χ y ^ m) z =
          (1/2 : ℝ) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => χ y ^ (2*m)) z := by
      have hmD := dr101_testTimeDerivative_pow hχ m z
      have hkD := dr101_testTimeDerivative_pow hχ (2*m) z
      have hexp : m+(m-1)=2*m-1 := by omega
      rw [hmD,hkD]
      calc
        χ z ^ m * (↑m * χ z ^ (m-1) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ z) =
            ↑m * (χ z ^ m * χ z ^ (m-1)) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ z := by ring
        _ = ↑m * χ z ^ (2*m-1) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ z := by
          rw [← pow_add,hexp]
        _ = (1/2 : ℝ) * (↑(2*m) * χ z ^ (2*m-1) *
            PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative χ z) := by push_cast; ring
    have hleft :
        (∫ z in C, (χ z ^ m * χ z ^ m) * (∫ t : ℝ,
            (h⁻¹*κ (t/h))*(V.indicator w) (z.1,z.2-t)) *
            (∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*
              (V.indicator w) (z.1,z.2-t))) =
          (∫ z in C, (∫ t : ℝ, (h⁻¹)^2*deriv κ (t/h)*
              (V.indicator w) (z.1,z.2-t)) *
            (χ z ^ (2*m) * (∫ t : ℝ,
              (h⁻¹*κ (t/h))*(V.indicator w) (z.1,z.2-t)))) := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [hpow z]
      ring
    have hright :
        (∫ z in C, χ z ^ m *
            PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => χ y ^ m) z *
            (∫ t : ℝ, (h⁻¹*κ (t/h))*(V.indicator w) (z.1,z.2-t))^2) =
          (1/2 : ℝ) * (∫ z in C,
            PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => χ y ^ (2*m)) z *
            (∫ t : ℝ, (h⁻¹*κ (t/h))*(V.indicator w) (z.1,z.2-t))^2) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with z
      rw [htimeCoeff z]
      ring
    rw [hleft,hright] at htimeIdentity
    simpa only [w,neg_mul] using htimeIdentity
  have hSpatialFlux :
      @DR101_test_spatial_flux_statement n p C h0 κ V G H := by
    dsimp only [DR101_test_spatial_flux_statement]
    intro h hh D hD hDcompact a b hab hbox
    let μ : Measure (PParabolic.Space n) := volume.restrict D
    let ν : Measure ℝ := volume.restrict (Ioo a b)
    have hDbdd : Bornology.IsBounded D := hDcompact.isBounded.subset subset_closure
    have hμ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDbdd.measure_lt_top.ne
    have hν : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    have hrect : D ×ˢ Ioo a b ⊆ C := by
      intro z hz
      exact interior_subset (hbox ⟨subset_closure hz.1, Ioo_subset_Icc_self hz.2⟩)
    have hstep := PParabolic.Regularity.Internal.Resolutivity.mollified_product_test_step p hn hV hC hC' hCC' hC'V
      hh0 hbuffer hc hs hks hnκ hiκ hWraw hWtwo hJ hRawEquation η hh
    dsimp only [η,w,J] at hstep
    rcases hstep with ⟨_hwh2,_hwhp,_hghp,hJhp,_hdh2,_hderiv,
      _hspaceEq,_hcutoffData,_hproductEnergy,_hproductIdentity,
      _htimeIdentity,_hfluxIdentity⟩
    let Fh : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
      ∫ s : ℝ, (h⁻¹*κ (s/h)) • (V.indicator
        (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y))) (z.1,z.2-s)
    have hFhC : MemLp Fh p.dual.q (volume.restrict C) := by
      simpa only [Fh] using hJhp
    have hFhRect : MemLp Fh p.dual.q (μ.prod ν) := by
      have hle : volume.restrict (D ×ˢ Ioo a b) ≤ volume.restrict C :=
        Measure.restrict_mono hrect le_rfl
      have hFhCprod : MemLp Fh p.dual.q ((volume.prod volume).restrict C) := by
        simpa only [← Measure.volume_eq_prod] using hFhC
      have hle' : (volume.prod volume).restrict (D ×ˢ Ioo a b) ≤
          (volume.prod volume).restrict C := Measure.restrict_mono hrect le_rfl
      have htmp := hFhCprod.mono_measure hle'
      simpa only [μ,ν,Measure.prod_restrict] using htmp
    have hFhSection : ∀ᵐ t ∂ν, MemLp (fun x => Fh (x,t))
        p.dual.q μ := by
      exact @PParabolic.Analysis.Internal.ae_memLp_sections (PParabolic.Space n) ℝ (PParabolic.HilbertVec n) _ _ _ μ ν hμ hν
        p.dual Fh hFhRect
    filter_upwards [hFhSection] with t ht
    let f : Lp (PParabolic.HilbertVec n) p.dual.q μ := ht.toLp (fun x => Fh (x,t))
    let P := PParabolic.Analysis.Internal.fluxLpPairing (n := n) (μ := μ) p
    let L : PParabolic.FunctionSpaces.ZeroTraceClass p hD →L[ℝ] ℝ :=
      (P f).comp (DR101_test_gradientMap p hD)
    have hP : ‖P‖ ≤ 1 := dr101_norm_fluxPairing_le_one p
    refine ⟨L, ?_, ?_⟩
    · intro ψ
      change P f (DR101_test_gradientMap p hD ψ) = _
      exact (PParabolic.Analysis.Internal.fluxLpPairing_apply p f
        (DR101_test_gradientMap p hD ψ)).trans (integral_congr_ae (by
          filter_upwards [ht.coeFn_toLp] with x hx
          simp only [DR101_test_gradientMap, ContinuousLinearMap.comp_apply,
            WithLp.sndL_apply, Submodule.coe_subtypeL]
          rw [hx]))
    · intro ψ
      change ‖P f (DR101_test_gradientMap p hD ψ)‖ ≤ _
      calc
        _ ≤ ‖P f‖ * ‖DR101_test_gradientMap p hD ψ‖ :=
          (P f).le_opNorm _
        _ ≤ ‖f‖ * ‖DR101_test_gradientMap p hD ψ‖ := by
          gcongr
          calc
            ‖P f‖ ≤ ‖P‖ * ‖f‖ := P.le_opNorm _
            _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right hP (norm_nonneg _)
            _ = ‖f‖ := one_mul _
        _ = (eLpNorm (fun x => Fh (x,t)) p.dual.q μ).toReal *
            ‖DR101_test_gradientMap p hD ψ‖ := by
          have hfnorm : ‖f‖ =
              (eLpNorm (fun x => Fh (x,t)) p.dual.q μ).toReal := by
            change ‖ht.toLp (fun x => Fh (x,t))‖ = _
            exact Lp.norm_toLp _ ht
          rw [hfnorm]
  have hFluxSpaceTime : @DR101_test_flux_space_time_statement n p C h0 κ V G H := by
    dsimp only [DR101_test_flux_space_time_statement]
    intro h hh
    rcases hMollifiedMembership h hh with ⟨_,_,hFh⟩
    exact hFh
  have hCommonTime :
      @DR101_test_common_time_equation_statement n p C h0 κ V u v G H := by
    dsimp only [DR101_test_common_time_equation_statement]
    intro h hh D hD hDcompact a b hab hbox
    let dh : PParabolic.Space n × ℝ → ℝ := fun z =>
      ∫ s : ℝ, (h⁻¹)^2*deriv κ (s/h) *
        (V.indicator (fun y => u y-v y) (z.1,z.2-s))
    let Fh : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
      ∫ s : ℝ, (h⁻¹*κ (s/h)) •
        (V.indicator (fun y => PParabolic.Equation.pFlux p (G y)-PParabolic.Equation.pFlux p (H y)) (z.1,z.2-s))
    have hderivAt := hDerivative h hh
    rcases hderivAt with ⟨_,_,_,hDh,_,_⟩
    have hmembershipAt := hMollifiedMembership h hh
    rcases hmembershipAt with ⟨_,_,hFh⟩
    have hEqAt : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (interior C),
        Integrable (fun z => dh z * φ.val z +
          inner ℝ (Fh z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) (volume.restrict C) ∧
        (∫ z in C, dh z * φ.val z +
          inner ℝ (Fh z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) = 0 := by
      intro φ
      simpa only [dh,Fh] using hEquation h hh φ
    have hFluxAt := hSpatialFlux h hh D hD hDcompact a b hab hbox
    exact dr101_test_common_time_fixed p hD hDcompact h κ V u v G H
      hab hbox dh Fh (by intro z; rfl) (by intro z; rfl)
      (by simpa only [dh] using hDh) (by simpa only [Fh] using hFh)
      hEqAt hFluxAt
  exact ⟨G,H,hG,hH,hEquation,hDerivative,hWtwo,hJ,
    ⟨DR101_test_identity hn p hV hG hH
      hC hC' hCC' hC'V hh0 hbuffer hc hs hks hnκ hiκ
      hχ hcχ hsχ _hχrange m hm _hpm hWtwo hJ,
      hApprox,hProductEnergy,hProductLp0,hProductSliceSequence,hUntruncated,hTimeProduct,
      hSpatialFlux,hFluxSpaceTime,hCommonTime,
      fun D hD hDcompact => DR101_test_countable_dense_smooth p hD hDcompact⟩⟩

private noncomputable def dr101_pair_distance {α : Type*} [TopologicalSpace α]
    (K : Set α) (v : ℕ → α → ℝ) (i j : ℕ) : ℝ :=
  sSup (((fun x => |v i x-v j x|) '' K) ∪ {0})

private theorem dr101_pair_distance_tendsto {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : ℕ → PParabolic.Space n × ℝ → ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    {K : Set (PParabolic.Space n × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hv : ∀ j, ContinuousOn (v j) U)
    (hlim : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      TendstoUniformlyOn v u atTop E) :
    Tendsto (fun ij : ℕ × ℕ => dr101_pair_distance K v ij.1 ij.2)
      (atTop ×ˢ atTop) (𝓝 0) := by
  obtain ⟨M,hM⟩ := dr101_local_uniform_bound hK hKU hv hlim
  let B : ℝ := max 0 M
  have hB : 0 ≤ B := le_max_left _ _
  have hpairBound (i j : ℕ) :
      BddAbove (((fun x : PParabolic.Space n × ℝ => |v i x-v j x|) '' K) ∪ {0}) := by
    refine ⟨2*B,?_⟩
    rintro a (ha | ha)
    · rcases ha with ⟨x,hx,rfl⟩
      have hi := hM i x hx
      have hj := hM j x hx
      have htriangle : |v i x-v j x| ≤ |v i x|+|v j x| :=
        by simpa only [sub_zero, zero_sub, abs_neg] using
          abs_sub_le (v i x) 0 (v j x)
      have hi' : |v i x| ≤ B := hi.trans (le_max_right 0 M)
      have hj' : |v j x| ≤ B := hj.trans (le_max_right 0 M)
      nlinarith only [htriangle,hi',hj']
    · simpa only [Set.mem_singleton_iff.mp ha] using (mul_nonneg (by norm_num) hB)
  have hsmall := Metric.tendstoUniformlyOn_iff.mp (hlim K hK hKU)
  apply Metric.tendsto_nhds.2
  intro ε hε
  let r : ℝ := ε/4
  have hr : 0 < r := by dsimp [r]; linarith
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hsmall r hr)
  have hevent : ∀ᶠ ij : ℕ × ℕ in atTop,
      N ≤ ij.1 ∧ N ≤ ij.2 :=
    Filter.eventually_atTop_prod_self.mpr ⟨N, fun i j hi hj => ⟨hi,hj⟩⟩
  have hupper (i j : ℕ) (hi : N ≤ i) (hj : N ≤ j) :
      dr101_pair_distance K v i j ≤ ε/2 := by
    have hsSup :
        sSup (((fun x : PParabolic.Space n × ℝ => |v i x-v j x|) '' K) ∪ {0}) ≤ ε/2 := by
      apply csSup_le (s := ((fun x : PParabolic.Space n × ℝ => |v i x-v j x|) '' K) ∪ {0})
        ⟨0,Or.inr (Set.mem_singleton 0)⟩
      rintro a (ha | ha)
      · rcases ha with ⟨x,hx,rfl⟩
        have hix := hN i hi x hx
        have hjx := hN j hj x hx
        have hix' : dist (v i x) (u x) < r := by
          simpa only [dist_comm] using hix
        have hjx' : dist (u x) (v j x) < r := hjx
        have hdist : dist (v i x) (v j x) < ε/2 := by
          calc
            dist (v i x) (v j x) ≤ dist (v i x) (u x)+dist (u x) (v j x) :=
              dist_triangle _ _ _
            _ < r+r := add_lt_add hix' hjx'
            _ = ε/2 := by dsimp [r]; ring
        simpa only [Real.dist_eq] using hdist.le
      · simpa only [Set.mem_singleton_iff.mp ha] using (by linarith : (0 : ℝ) ≤ ε/2)
    dsimp [dr101_pair_distance]
    exact hsSup
  have hsmallAtTop : ∀ᶠ ij : ℕ × ℕ in atTop,
      dist (dr101_pair_distance K v ij.1 ij.2) 0 < ε := by
    filter_upwards [hevent] with ij hij
    have hdnonneg : 0 ≤ dr101_pair_distance K v ij.1 ij.2 := by
      change 0 ≤ sSup (((fun x => |v ij.1 x-v ij.2 x|) '' K) ∪ {0})
      exact le_csSup (hpairBound ij.1 ij.2) (Or.inr (Set.mem_singleton 0))
    have hlt : dr101_pair_distance K v ij.1 ij.2 < ε :=
      lt_of_le_of_lt (hupper ij.1 ij.2 hij.1 hij.2) (by linarith)
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hdnonneg] using hlt
  simpa only [Filter.prod_atTop_atTop_eq] using hsmallAtTop

private theorem dr101_uniform_raw_gradient_power_bound {n : ℕ}
    (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)} (_hU : IsOpen U)
    {v : ℕ → PParabolic.Space n × ℝ → ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    (hP : ∀ j, PParabolic.IsPParabolic p U (v j))
    (hlim : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      TendstoUniformlyOn v u atTop E)
    {V : Set (PParabolic.Space n × ℝ)} (hV : IsOpen V)
    (hVcompact : IsCompact (closure V)) (hVsub : closure V ⊆ U)
    {C : Set (PParabolic.Space n × ℝ)} (hC : IsCompact C) (hCV : C ⊆ V)
    {G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hG : ∀ j, PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p V (v j) (G j)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ j,
      (∫ z in C, ‖G j z‖ ^ p.val) ≤ A ∧
      (∀ z, ‖PParabolic.Equation.pFlux p (G j z)‖ ^ p.dual.val = ‖G j z‖ ^ p.val) ∧
      (∫ z in C, ‖PParabolic.Equation.pFlux p (G j z)‖ ^ p.dual.val) ≤ A := by
  obtain ⟨M,hM⟩ := dr101_local_uniform_bound hVcompact hVsub
    (fun j => (hP j).1) hlim
  let Cshift : ℝ := max M 0 + 1
  have hCpos : 0 < Cshift := by dsimp [Cshift]; linarith [le_max_right M 0]
  have hMleC : M ≤ Cshift := by dsimp [Cshift]; linarith [le_max_left M 0]
  have hsuper (j : ℕ) :
      PParabolic.IsWeakSupersolutionWith p V (fun z => v j z+Cshift) (G j) := by
    exact dr101_rawHomogeneous_add_const_supersolution (hG j) Cshift
  have hbound (j : ℕ) : ∀ᵐ z ∂volume.restrict V,
      0 ≤ v j z+Cshift ∧ v j z+Cshift ≤ 2*Cshift := by
    apply (ae_restrict_iff' hV.measurableSet).2
    filter_upwards [] with z hz
    have habs := hM j z (subset_closure hz)
    rw [abs_le] at habs
    constructor <;> dsimp [Cshift] <;> linarith [hMleC, le_max_right M 0]
  obtain ⟨A,hA,hEnergyBound⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_bounded_gradient_power_compact p V hV (2*Cshift) C hC hCV
  refine ⟨A,hA,?_⟩
  intro j
  obtain ⟨hGpow,hGbound⟩ := hEnergyBound (fun z => v j z+Cshift) (G j)
    (hsuper j) (hbound j)
  have hfluxEq (z : PParabolic.Space n × ℝ) :
      ‖PParabolic.Equation.pFlux p (G j z)‖ ^ p.dual.val = ‖G j z‖ ^ p.val := by
    rw [PParabolic.Equation.Internal.norm_pFlux,← Real.rpow_mul (norm_nonneg _)]
    congr 1
    exact p.real_holder_conjugate.sub_one_mul_conj
  have hfluxEqAE : (fun z => ‖PParabolic.Equation.pFlux p (G j z)‖ ^ p.dual.val) =ᵐ[volume.restrict C]
      fun z => ‖G j z‖ ^ p.val := Eventually.of_forall hfluxEq
  have hfluxInt : Integrable (fun z => ‖PParabolic.Equation.pFlux p (G j z)‖ ^ p.dual.val)
      (volume.restrict C) := hGpow.congr hfluxEqAE.symm
  have hfluxBound : (∫ z in C, ‖PParabolic.Equation.pFlux p (G j z)‖ ^ p.dual.val) ≤ A := by
    rw [integral_congr_ae hfluxEqAE]
    exact hGbound
  exact ⟨hGbound,hfluxEq,hfluxBound⟩

end Wiener.Resolutivity
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
open Wiener.LocalEnergy.Weak
namespace Wiener.Resolutivity

/-- First cutoff term in the defect identity, with the
same-pair uniform distance on the compact carrier. -/
private theorem DR101_defect_time_bound {n : ℕ} {C : Set (PParabolic.Space n × ℝ)}
    (hC : IsCompact C) {χ : PParabolic.Space n × ℝ → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hcχ : HasCompactSupport χ)
    (hsχ : tsupport χ ⊆ interior C) (m : ℕ) (hm : 1 ≤ m)
    {w : PParabolic.Space n × ℝ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hbound : ∀ᵐ z ∂volume.restrict C, |w z| ≤ d)
    (hwsm : AEStronglyMeasurable (fun z => w z ^ 2) (volume.restrict C)) :
    |(1/2 : ℝ) * (∫ z in C,
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => χ y ^ (2*m)) z * w z ^ 2)| ≤
      (1/2 : ℝ) * d^2 *
        (∫ z in C, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => χ y ^ (2*m)) z|) := by
  let η : PParabolic.Analysis.smoothTestSubmodule (interior C) :=
    ⟨fun z => χ z ^ (2*m), hχ.pow (2*m),
      dr101_hasCompactSupport_pow hcχ (by omega),
      (dr101_tsupport_pow_subset (f := χ) (by omega)).trans hsχ⟩
  have hdt : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val) 1 volume :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative η.property.1 η.property.2.1 1 volume
  let μ := volume.restrict C
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hC.measure_lt_top.ne
  have hdtC : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val) 1 μ :=
    hdt.mono_measure Measure.restrict_le_self
  have hdtInt : Integrable (fun z => |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z|) μ := by
    exact (hdtC.integrable (by norm_num : 1 ≤ (1 : ℝ≥0∞))).norm
  have hboundSq : ∀ᵐ z ∂μ, |w z ^ 2| ≤ d^2 := by
    filter_upwards [hbound] with z hz
    rw [abs_of_nonneg (sq_nonneg (w z))]
    have hsquare : |w z| ^ 2 ≤ d^2 :=
      (sq_le_sq₀ (abs_nonneg _) hd).2 hz
    simpa only [sq_abs] using hsquare
  have hderivInt : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val) μ :=
    hdtC.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 1)
  have hprodInt : Integrable
      (fun z => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z * w z ^ 2) μ := by
    have hprod := hderivInt.bdd_mul hwsm hboundSq
    convert hprod using 1
    · funext z
      ring
  have hpoint : ∀ᵐ z ∂μ,
      |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z * w z ^ 2| ≤
        d^2 * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z| := by
    filter_upwards [hbound] with z hz
    rw [abs_mul]
    have hzsq : |w z ^ 2| ≤ d^2 := by
      rw [abs_of_nonneg (sq_nonneg (w z))]
      have hsquare : |w z| ^ 2 ≤ d^2 :=
        (sq_le_sq₀ (abs_nonneg _) hd).2 hz
      simpa only [sq_abs] using hsquare
    calc
      |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z| * |w z ^ 2| ≤
          |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z| * d^2 :=
        mul_le_mul_of_nonneg_left hzsq (abs_nonneg _)
      _ = d^2 * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z| := by ring
  have hrightInt : Integrable (fun z => d^2 * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z|) μ :=
    hdtInt.const_mul _
  have hint := integral_mono_ae hprodInt.norm hrightInt hpoint
  have habs : |∫ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z * w z ^ 2 ∂μ| ≤
      ∫ z, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z * w z ^ 2| ∂μ :=
    abs_integral_le_integral_abs
  have hfinish :
      |∫ z in C, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z * w z ^ 2| ≤
        d^2 * (∫ z in C, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z|) := by
    calc
      _ ≤ ∫ z in C, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z * w z ^ 2| := habs
      _ ≤ ∫ z in C, d^2 * |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z| := hint
      _ = d^2 * (∫ z in C, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z|) := by rw [integral_const_mul]
  have hfinish' :
      |∫ z in C, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => χ y ^ (2*m)) z * w z ^ 2| ≤
        d^2 * (∫ z in C, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => χ y ^ (2*m)) z|) := by
    simpa only [η] using hfinish
  calc
    |(1/2 : ℝ) * (∫ z in C,
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => χ y ^ (2*m)) z * w z ^ 2)| =
        (1/2 : ℝ) * |∫ z in C,
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => χ y ^ (2*m)) z * w z ^ 2| := by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    _ ≤ (1/2 : ℝ) * (d^2 *
        (∫ z in C, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => χ y ^ (2*m)) z|)) :=
          mul_le_mul_of_nonneg_left hfinish' (by norm_num)
    _ = (1/2 : ℝ) * d^2 * (∫ z in C, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z|) := by ring

end Wiener.Resolutivity
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
open Wiener.LocalEnergy.Weak
namespace Wiener.Resolutivity

/-- Flux cutoff term in the defect identity, in the displayed
dual-Lp and Lp norms. -/
private theorem DR101_defect_flux_bound {n : ℕ} (p : PParabolic.Exponent)
    {C : Set (PParabolic.Space n × ℝ)} (hC : IsCompact C)
    {χ : PParabolic.Space n × ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ interior C)
    (hχrange : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    (m : ℕ) (hm : 1 ≤ m)
    {w : PParabolic.Space n × ℝ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hbound : ∀ᵐ z ∂volume.restrict C, |w z| ≤ d)
    (hwsm : AEStronglyMeasurable w (volume.restrict C))
    {F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hF : MemLp F p.dual.q (volume.restrict C)) :
    |(2*m : ℝ) * (∫ z in C,
      χ z ^ (2*m-1) * w z *
        inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z))| ≤
      (2*m : ℝ) * d *
        (eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ) p.q (volume.restrict C)).toReal *
        (eLpNorm F p.dual.q (volume.restrict C)).toReal := by
  let μ := volume.restrict C
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hC.measure_lt_top.ne
  let a : PParabolic.Space n × ℝ → ℝ := fun z => χ z ^ (2*m-1) * w z
  let η : PParabolic.Analysis.smoothTestSubmodule (interior C) :=
    ⟨χ, hχ, hcχ, hsχ⟩
  have hgrad : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ) p.q μ :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient η.property.1 η.property.2.1 p.q volume).mono_measure
      Measure.restrict_le_self
  have hasm : AEStronglyMeasurable a μ := by
    apply (hχ.continuous.pow (2*m-1)).aestronglyMeasurable.mul hwsm
  have hcoefBound : ∀ᵐ z ∂μ, ‖a z‖ ≤ d := by
    filter_upwards [hbound] with z hz
    have hpow : χ z ^ (2*m-1) ≤ 1 :=
      pow_le_one₀ (hχrange z).1 (hχrange z).2
    have hnonneg : 0 ≤ χ z ^ (2*m-1) :=
      pow_nonneg (hχrange z).1 _
    have hcoef : |χ z ^ (2*m-1) * w z| ≤ d := by
      rw [abs_mul, abs_of_nonneg hnonneg]
      calc
        χ z ^ (2*m-1) * |w z| ≤ 1 * d :=
          mul_le_mul hpow hz (abs_nonneg _) (by norm_num)
        _ = d := one_mul d
    simpa only [a, Real.norm_eq_abs] using hcoef
  have hcoefTop : MemLp a ∞ μ := MemLp.of_bound hasm d hcoefBound
  let : ENNReal.HolderTriple ∞ p.dual.q p.dual.q :=
    (ENNReal.holderTriple_iff ∞ p.dual.q p.dual.q).2 (by simp)
  have hweighted : MemLp (fun z => a z • F z) p.dual.q μ :=
    MemLp.smul (p := ∞) (q := p.dual.q) (r := p.dual.q) hF hcoefTop
  have hweightedPoint : ∀ᵐ z ∂μ, ‖a z • F z‖ ≤ d * ‖F z‖ := by
    filter_upwards [hcoefBound] with z hz
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  have hweightedNorm :
      eLpNorm (fun z => a z • F z) p.dual.q μ ≤
        ENNReal.ofReal d * eLpNorm F p.dual.q μ :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul hweightedPoint p.dual.q
  let b : PParabolic.Space n × ℝ → ℝ := fun z => inner ℝ (a z • F z)
    (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z)
  have hbInt : Integrable b μ := PParabolic.Analysis.Internal.integrable_dual_inner p hweighted hgrad
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hbHolder := eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm
    (p := p.dual.q) (q := p.q) (r := 1)
    hweighted.1 hgrad.1 (inner ℝ) 1
    (Eventually.of_forall (fun z : PParabolic.Space n × ℝ => by
      simpa only [one_mul] using nnnorm_inner_le_nnnorm
        (a z • F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z)))
  have hbHolder' : eLpNorm b 1 μ ≤
      eLpNorm (fun z => a z • F z) p.dual.q μ *
        eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ) p.q μ := by
    simpa only [b, ENNReal.coe_one, one_mul] using hbHolder
  have hbL1 : (eLpNorm b 1 μ).toReal = ∫ z, ‖b z‖ ∂μ := by
    rw [eLpNorm_one_eq_lintegral_enorm,
      ← ofReal_integral_norm_eq_lintegral_enorm hbInt]
    exact ENNReal.toReal_ofReal (integral_nonneg fun z => norm_nonneg (b z))
  have hFfinite : eLpNorm F p.dual.q μ ≠ ∞ := hF.eLpNorm_ne_top
  have hgradfinite : eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ) p.q μ ≠ ∞ :=
    hgrad.eLpNorm_ne_top
  have hweightedfinite : eLpNorm (fun z => a z • F z) p.dual.q μ ≠ ∞ :=
    hweighted.eLpNorm_ne_top
  have hweightedReal :
      (eLpNorm (fun z => a z • F z) p.dual.q μ).toReal ≤
        d * (eLpNorm F p.dual.q μ).toReal := by
    have hh := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFfinite) hweightedNorm
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hd] at hh
    exact hh
  have hbHolderReal :
      (eLpNorm b 1 μ).toReal ≤
        (eLpNorm (fun z => a z • F z) p.dual.q μ).toReal *
          (eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ) p.q μ).toReal := by
    have hh := ENNReal.toReal_mono
      (ENNReal.mul_ne_top hweightedfinite hgradfinite) hbHolder'
    rw [ENNReal.toReal_mul] at hh
    exact hh
  have hintegral :
      |∫ z in C, χ z ^ (2*m-1) * w z *
          inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z)| ≤
        (eLpNorm b 1 μ).toReal := by
    have hbEq : b = (fun z => χ z ^ (2*m-1) * w z *
        inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z)) := by
      funext z
      dsimp [b, a]
      rw [real_inner_smul_left]
    have hIntEq : (∫ z in C, χ z ^ (2*m-1) * w z *
        inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z)) = ∫ z in C, b z := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun z => (congrFun hbEq z).symm)
    rw [hIntEq]
    have habs : |∫ z in C, b z| ≤ ∫ z in C, |b z| :=
      abs_integral_le_integral_abs
    calc
      _ ≤ ∫ z in C, |b z| := habs
      _ = ∫ z, ‖b z‖ ∂μ := by simp only [μ, Real.norm_eq_abs]
      _ = (eLpNorm b 1 μ).toReal := by rw [hbL1]
  have hk : 0 ≤ (2*m : ℝ) := by positivity
  calc
    |(2*m : ℝ) * (∫ z in C,
        χ z ^ (2*m-1) * w z *
          inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z))| =
        (2*m : ℝ) * |∫ z in C,
          χ z ^ (2*m-1) * w z *
            inner ℝ (F z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z)| := by
              rw [abs_mul, abs_of_nonneg hk]
    _ ≤ (2*m : ℝ) * (eLpNorm b 1 μ).toReal :=
      mul_le_mul_of_nonneg_left hintegral hk
    _ ≤ (2*m : ℝ) *
        ((eLpNorm (fun z => a z • F z) p.dual.q μ).toReal *
          (eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ) p.q μ).toReal) :=
      mul_le_mul_of_nonneg_left hbHolderReal hk
    _ ≤ (2*m : ℝ) *
        (d * (eLpNorm F p.dual.q μ).toReal *
          (eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ) p.q μ).toReal) := by
      apply mul_le_mul_of_nonneg_left _ hk
      exact mul_le_mul_of_nonneg_right hweightedReal
        (ENNReal.toReal_nonneg)
    _ = (2*m : ℝ) * d *
        (eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ) p.q μ).toReal *
        (eLpNorm F p.dual.q μ).toReal := by ring

end Wiener.Resolutivity


noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
open Wiener.LocalEnergy.Weak
namespace Wiener.Resolutivity

private theorem dr101_pair_distance_pointwise {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : ℕ → PParabolic.Space n × ℝ → ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    {K : Set (PParabolic.Space n × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hv : ∀ j, ContinuousOn (v j) U)
    (hlim : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      TendstoUniformlyOn v u atTop E) (i j : ℕ) :
    0 ≤ dr101_pair_distance K v i j ∧
      ∀ z ∈ K, |v i z-v j z| ≤ dr101_pair_distance K v i j := by
  obtain ⟨M,hM⟩ := dr101_local_uniform_bound hK hKU hv hlim
  let B : ℝ := max 0 M
  have hB : 0 ≤ B := le_max_left _ _
  have hpairBound :
      BddAbove (((fun x : PParabolic.Space n × ℝ => |v i x-v j x|) '' K) ∪ {0}) := by
    refine ⟨2*B,?_⟩
    rintro a (ha | ha)
    · rcases ha with ⟨x,hx,rfl⟩
      have hi := hM i x hx
      have hj := hM j x hx
      have htriangle : |v i x-v j x| ≤ |v i x|+|v j x| :=
        by simpa only [sub_zero, zero_sub, abs_neg] using
          abs_sub_le (v i x) 0 (v j x)
      have hi' : |v i x| ≤ B := hi.trans (le_max_right 0 M)
      have hj' : |v j x| ≤ B := hj.trans (le_max_right 0 M)
      nlinarith only [htriangle,hi',hj']
    · simpa only [Set.mem_singleton_iff.mp ha] using
        (mul_nonneg (by norm_num) hB)
  have hnonneg : 0 ≤ dr101_pair_distance K v i j := by
    change 0 ≤ sSup (((fun x => |v i x-v j x|) '' K) ∪ {0})
    exact le_csSup hpairBound (Or.inr (Set.mem_singleton 0))
  refine ⟨hnonneg,?_⟩
  intro z hz
  change |v i z-v j z| ≤
    sSup (((fun x => |v i x-v j x|) '' K) ∪ {0})
  exact le_csSup hpairBound (Or.inl ⟨z,hz,rfl⟩)

end Wiener.Resolutivity


noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
open Wiener.LocalEnergy.Weak
namespace Wiener.Resolutivity

/-- The two same-pair cutoff estimates and their uniform flux envelope for the
fixed gradients of the source sequence. -/
private theorem DR101_defect_pairwise_cutoff_bounds {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (hP : ∀ j, PParabolic.IsPParabolic p U (v j))
    (hlim : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      TendstoUniformlyOn v u atTop E)
    {V : Set (PParabolic.Space n × ℝ)} (hV : IsOpen V)
    (hVcompact : IsCompact (closure V)) (hVsub : closure V ⊆ U)
    {C C' : Set (PParabolic.Space n × ℝ)} (hC : IsCompact C) (hC' : IsCompact C')
    (hCC' : C ⊆ C') (hC'V : C' ⊆ V)
    {G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hG : ∀ j, PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p V (v j) (G j))
    {χ : PParabolic.Space n × ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ interior C)
    (hχrange : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1) (m : ℕ) (hm : 1 ≤ m) :
    (∃ B : ℝ, 0 ≤ B ∧ ∀ i j,
      eLpNorm (fun z => PParabolic.Equation.pFlux p (G i z)-PParabolic.Equation.pFlux p (G j z))
        p.dual.q (volume.restrict C) ≤ ENNReal.ofReal B) ∧
    (∀ i j,
      |(1/2 : ℝ) * (∫ z in C,
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => χ y ^ (2*m)) z *
          (v i z-v j z)^2)| ≤
        (1/2 : ℝ) *
          (sSup (((fun z => |v i z-v j z|) '' C') ∪ {0}))^2 *
          (∫ z in C, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => χ y ^ (2*m)) z|)) ∧
    (∀ i j,
      |(2*m : ℝ) * (∫ z in C,
        χ z ^ (2*m-1) * (v i z-v j z) *
          inner ℝ (PParabolic.Equation.pFlux p (G i z)-PParabolic.Equation.pFlux p (G j z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z))| ≤
        (2*m : ℝ) *
          (sSup (((fun z => |v i z-v j z|) '' C') ∪ {0})) *
          (eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ) p.q
            (volume.restrict C)).toReal *
          (eLpNorm (fun z => PParabolic.Equation.pFlux p (G i z)-PParabolic.Equation.pFlux p (G j z))
            p.dual.q (volume.restrict C)).toReal) := by
  have hVU : V ⊆ U := subset_closure.trans hVsub
  have hCV : C ⊆ V := hCC'.trans hC'V
  obtain ⟨A,hA,hPower⟩ := dr101_uniform_raw_gradient_power_bound
    p hU hP hlim hV hVcompact hVsub hC hCV hG
  have hFluxMem (j : ℕ) :
      MemLp (fun z => PParabolic.Equation.pFlux p (G j z)) p.dual.q (volume.restrict C) := by
    have hGmem : MemLp (G j) p.q (volume.restrict C) :=
      ((hG j).1.memLp_compact hV hC hCV).2
    exact PParabolic.Equation.Internal.memLp_pFlux p hGmem
  have hFluxNorm (j : ℕ) :
      eLpNorm (fun z => PParabolic.Equation.pFlux p (G j z)) p.dual.q
        (volume.restrict C) ≤ ENNReal.ofReal (A ^ (1/p.dual.val)) := by
    have hqInt : Integrable
        (fun z => ‖PParabolic.Equation.pFlux p (G j z)‖ ^ p.dual.val)
        (volume.restrict C) := by
      simpa only [p.dual.q_toReal] using
        (hFluxMem j).integrable_norm_rpow p.dual.q_ne_zero p.dual.q_lt_top.ne
    have hq0 : ∀ᵐ z ∂volume.restrict C,
        0 ≤ ‖PParabolic.Equation.pFlux p (G j z)‖ ^ p.dual.val :=
      Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _
    have hqLin :
        (∫⁻ z, ENNReal.ofReal
          (‖PParabolic.Equation.pFlux p (G j z)‖ ^ p.dual.val)
          ∂volume.restrict C) ≤ ENNReal.ofReal A := by
      rw [← ofReal_integral_eq_lintegral_ofReal hqInt hq0]
      exact ENNReal.ofReal_le_ofReal (hPower j).2.2
    exact dr101_eLpNorm_bound_of_power_integral p.dual hA hqLin
  have hFluxPairNorm (i j : ℕ) :
      eLpNorm (fun z => PParabolic.Equation.pFlux p (G i z)-PParabolic.Equation.pFlux p (G j z))
        p.dual.q (volume.restrict C) ≤
        ENNReal.ofReal (2 * A ^ (1/p.dual.val)) := by
    let μ := volume.restrict C
    have hsum := eLpNorm_add_le (hFluxMem i).1
      ((hFluxMem j).neg).1 p.dual.q_one_lt.le
    have hnegNorm :
        eLpNorm (fun z => -(PParabolic.Equation.pFlux p (G j z))) p.dual.q
          (volume.restrict C) =
        eLpNorm (fun z => PParabolic.Equation.pFlux p (G j z)) p.dual.q
          (volume.restrict C) := by
      exact (eLpNorm_congr_ae (ae_of_all _ fun z =>
        (Pi.neg_apply (fun z => PParabolic.Equation.pFlux p (G j z)) z).symm)).trans
          (eLpNorm_neg _ _ _)
    have hpointEq :
        (fun z => PParabolic.Equation.pFlux p (G i z)-PParabolic.Equation.pFlux p (G j z)) =
          (fun z => PParabolic.Equation.pFlux p (G i z)+ -(PParabolic.Equation.pFlux p (G j z))) := by
      funext z
      abel
    rw [hpointEq]
    calc
      _ ≤ eLpNorm (fun z => PParabolic.Equation.pFlux p (G i z)) p.dual.q μ +
          eLpNorm (fun z => -(PParabolic.Equation.pFlux p (G j z))) p.dual.q μ := hsum
      _ = eLpNorm (fun z => PParabolic.Equation.pFlux p (G i z)) p.dual.q μ +
          eLpNorm (fun z => PParabolic.Equation.pFlux p (G j z)) p.dual.q μ := by
            rw [hnegNorm]
      _ ≤ ENNReal.ofReal (A ^ (1/p.dual.val)) +
          ENNReal.ofReal (A ^ (1/p.dual.val)) :=
            add_le_add (hFluxNorm i) (hFluxNorm j)
      _ = ENNReal.ofReal (2 * A ^ (1/p.dual.val)) := by
            have hArpow : 0 ≤ A ^ (1/p.dual.val) := Real.rpow_nonneg hA _
            rw [← ENNReal.ofReal_add hArpow hArpow]
            congr 1
            ring
  refine ⟨⟨2 * A ^ (1/p.dual.val), by positivity, hFluxPairNorm⟩, ?_, ?_⟩
  · intro i j
    have hdist := dr101_pair_distance_pointwise hC'
      (hC'V.trans hVU)
      (fun j => (hP j).1) hlim i j
    have hdistC : ∀ z ∈ C,
        |v i z-v j z| ≤ sSup (((fun z => |v i z-v j z|) '' C') ∪ {0}) :=
      fun z hz => hdist.2 z (hCC' hz)
    have hwsm : AEStronglyMeasurable (fun z => (v i z-v j z)^2)
        (volume.restrict C) :=
      ((((hP i).1.sub (hP j).1).pow 2).mono (hCV.trans hVU)).aestronglyMeasurable
        hC.measurableSet
    have hbound :
        ∀ᵐ z ∂volume.restrict C,
          |v i z-v j z| ≤ sSup (((fun z => |v i z-v j z|) '' C') ∪ {0}) :=
      by filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
         exact hdistC z hz
    exact DR101_defect_time_bound hC hχ hcχ hsχ m hm
      hdist.1 hbound hwsm
  · intro i j
    have hdist := dr101_pair_distance_pointwise hC'
      (hC'V.trans hVU)
      (fun j => (hP j).1) hlim i j
    have hdistC : ∀ z ∈ C,
        |v i z-v j z| ≤ sSup (((fun z => |v i z-v j z|) '' C') ∪ {0}) :=
      fun z hz => hdist.2 z (hCC' hz)
    have hwsm : AEStronglyMeasurable (fun z => v i z-v j z)
        (volume.restrict C) :=
      (((hP i).1.sub (hP j).1).mono (hCV.trans hVU)).aestronglyMeasurable
        hC.measurableSet
    have hbound :
        ∀ᵐ z ∂volume.restrict C,
          |v i z-v j z| ≤ sSup (((fun z => |v i z-v j z|) '' C') ∪ {0}) :=
      by filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
         exact hdistC z hz
    have hF : MemLp (fun z => PParabolic.Equation.pFlux p (G i z)-PParabolic.Equation.pFlux p (G j z))
        p.dual.q (volume.restrict C) := (hFluxMem i).sub (hFluxMem j)
    exact DR101_defect_flux_bound p hC hχ hcχ hsχ hχrange m hm
      hdist.1 hbound hwsm hF

end Wiener.Resolutivity

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
open Wiener.LocalEnergy.Weak
namespace Wiener.Resolutivity

/-- The fixed source gradients have uniformly bounded
same-pair cutoff terms, and their nonnegative monotonicity defect on `Q0`
tends to zero as both indices tend to infinity. -/
private theorem DR101_defect {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (hP : ∀ j, PParabolic.IsPParabolic p U (v j))
    (hlim : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ U →
      TendstoUniformlyOn v u atTop E)
    {V : Set (PParabolic.Space n × ℝ)} (hV : IsOpen V)
    (hVcompact : IsCompact (closure V)) (hVsub : closure V ⊆ U)
    {C C' : Set (PParabolic.Space n × ℝ)} (hC : IsCompact C) (hC' : IsCompact C')
    (hCC' : C ⊆ C') (hC'V : C' ⊆ V) {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1, z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) κ) (hs : HasCompactSupport κ)
    (hks : tsupport κ ⊆ Icc (-1) 1) (hnκ : ∀ t, 0 ≤ κ t)
    (hiκ : ∫ t, κ t = 1)
    {χ : PParabolic.Space n × ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ interior C)
    (hχrange : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    (m : ℕ) (hm : 1 ≤ m) (hpm : p.val ≤ 2*m)
    {Q0 : Set (PParabolic.Space n × ℝ)} (hQ0meas : MeasurableSet Q0)
    (hQ0C : Q0 ⊆ C) (hχone : ∀ z ∈ Q0, χ z = 1) :
    ∃ G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (v j) (G j)) ∧
      (∀ j, PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p V (v j) (G j)) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ i j,
        eLpNorm (fun z => PParabolic.Equation.pFlux p (G i z)-PParabolic.Equation.pFlux p (G j z))
          p.dual.q (volume.restrict C) ≤ ENNReal.ofReal B) ∧
      (∀ i j,
        |(1/2 : ℝ) * (∫ z in C,
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => χ y ^ (2*m)) z *
            (v i z-v j z)^2)| ≤
        (1/2 : ℝ) *
          (sSup (((fun z => |v i z-v j z|) '' C') ∪ {0}))^2 *
          (∫ z in C,
            |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => χ y ^ (2*m)) z|)) ∧
      (∀ i j,
        |(2*m : ℝ) * (∫ z in C,
          χ z ^ (2*m-1) * (v i z-v j z) *
            inner ℝ (PParabolic.Equation.pFlux p (G i z)-PParabolic.Equation.pFlux p (G j z))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z))| ≤
        (2*m : ℝ) *
          (sSup (((fun z => |v i z-v j z|) '' C') ∪ {0})) *
          (eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ) p.q
            (volume.restrict C)).toReal *
          (eLpNorm (fun z => PParabolic.Equation.pFlux p (G i z)-PParabolic.Equation.pFlux p (G j z))
            p.dual.q (volume.restrict C)).toReal) ∧
      (∀ ij : ℕ × ℕ,
        0 ≤ ∫ z in Q0,
          inner ℝ (PParabolic.Equation.pFlux p (G ij.1 z)-PParabolic.Equation.pFlux p (G ij.2 z))
            (G ij.1 z-G ij.2 z)) ∧
      (∀ ij : ℕ × ℕ,
        (∫ z in Q0,
          inner ℝ (PParabolic.Equation.pFlux p (G ij.1 z)-PParabolic.Equation.pFlux p (G ij.2 z))
            (G ij.1 z-G ij.2 z)) ≤
        ∫ z in C, χ z ^ (2*m) *
          inner ℝ (PParabolic.Equation.pFlux p (G ij.1 z)-PParabolic.Equation.pFlux p (G ij.2 z))
            (G ij.1 z-G ij.2 z)) ∧
      Tendsto (fun ij : ℕ × ℕ =>
        sSup (((fun z => |v ij.1 z-v ij.2 z|) '' C') ∪ {0}))
        (atTop ×ˢ atTop) (𝓝 0) ∧
      Tendsto
        (fun ij : ℕ × ℕ =>
          ∫ z in Q0,
            inner ℝ (PParabolic.Equation.pFlux p (G ij.1 z)-PParabolic.Equation.pFlux p (G ij.2 z))
              (G ij.1 z-G ij.2 z))
        (atTop ×ˢ atTop) (𝓝 0) ∧
      (∀ ij : ℕ × ℕ, 0 ≤ ∫ z in C, χ z ^ (2*m) *
        inner ℝ (PParabolic.Equation.pFlux p (G ij.1 z)-PParabolic.Equation.pFlux p (G ij.2 z))
          (G ij.1 z-G ij.2 z)) ∧
      Tendsto (fun ij : ℕ × ℕ =>
        ∫ z in C, χ z ^ (2*m) *
          inner ℝ (PParabolic.Equation.pFlux p (G ij.1 z)-PParabolic.Equation.pFlux p (G ij.2 z))
            (G ij.1 z-G ij.2 z)) (atTop ×ˢ atTop) (𝓝 0) ∧
      (∀ i j,
        |(1/2 : ℝ) * (∫ z in C,
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => χ y ^ (2*m)) z *
            (v i z-v j z)^2)| ≤
        (1/2 : ℝ) *
          (sSup (((fun z => |v i z-v j z|) '' C) ∪ {0}))^2 *
          (∫ z in C, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => χ y ^ (2*m)) z|)) ∧
      (∀ i j,
        |(2*m : ℝ) * (∫ z in C,
          χ z ^ (2*m-1) * (v i z-v j z) *
          inner ℝ (PParabolic.Equation.pFlux p (G i z)-PParabolic.Equation.pFlux p (G j z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z))| ≤
        (2*m : ℝ) *
          sSup (((fun z => |v i z-v j z|) '' C) ∪ {0}) *
          (eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ) p.q
            (volume.restrict C)).toReal *
          (eLpNorm (fun z => PParabolic.Equation.pFlux p (G i z)-PParabolic.Equation.pFlux p (G j z))
            p.dual.q (volume.restrict C)).toReal) := by
  have hVU : V ⊆ U := subset_closure.trans hVsub
  have hCU : C ⊆ U := hCC'.trans (hC'V.trans hVU)
  obtain ⟨_hu,G,_H,hGraw,_hHraw,hGcoh,_hHcoh,_hgrad⟩ :=
    DR101_gradient hn p U hU v u hP hlim
  let hG : ∀ j, PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p V (v j) (G j) :=
    fun j => dr101_rawHomogeneous_restrict (hGraw j) hVU
  have hbounds := DR101_defect_pairwise_cutoff_bounds p U hU v u hP hlim
    hV hVcompact hVsub hC hC' hCC' hC'V hG hχ hcχ hsχ hχrange m hm
  have hSameDomainBounds := DR101_defect_pairwise_cutoff_bounds p U hU v u hP hlim
    hV hVcompact hVsub hC hC (by intro z hz; exact hz) (hCC'.trans hC'V)
    hG hχ hcχ hsχ hχrange m hm
  have hC'area := dr101_local_uniform_bound hC'
    (hC'V.trans hVU) (fun j => (hP j).1) hlim
  obtain ⟨M,hM⟩ := hC'area
  let Bv : ℝ := max 0 M
  have hBv : 0 ≤ Bv := le_max_left _ _
  have hvbound (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ C') :
      |v j z| ≤ Bv := (hM j z hz).trans (le_max_right _ _)
  have hwsm (i j : ℕ) : AEStronglyMeasurable
      (fun z => v i z-v j z) (volume.restrict C') :=
    (((hP i).1.sub (hP j).1).mono (hC'V.trans hVU)).aestronglyMeasurable
      hC'.measurableSet
  have hwbound (i j : ℕ) : ∀ᵐ z ∂volume.restrict C',
      |v i z-v j z| ≤ 2*Bv := by
    filter_upwards [ae_restrict_mem hC'.measurableSet] with z hz
    have hi := hvbound i z hz
    have hj := hvbound j z hz
    have htri : |v i z-v j z| ≤ |v i z|+|v j z| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        abs_sub_le (v i z) 0 (v j z)
    nlinarith
  let : IsFiniteMeasure (volume.restrict C') :=
    isFiniteMeasure_restrict.mpr hC'.measure_lt_top.ne
  have hWtwo (i j : ℕ) : MemLp (fun z => v i z-v j z) 2
      (volume.restrict C') :=
    MemLp.of_bound (hwsm i j) (2*Bv) (hwbound i j)
  have hGmem (j : ℕ) : MemLp (G j) p.q (volume.restrict C') :=
    ((hG j).1.memLp_compact hV hC' hC'V).2
  have hFluxmem (j : ℕ) : MemLp (fun z => PParabolic.Equation.pFlux p (G j z))
      p.dual.q (volume.restrict C') := PParabolic.Equation.Internal.memLp_pFlux p (hGmem j)
  have hJ (i j : ℕ) : MemLp
      (fun z => PParabolic.Equation.pFlux p (G i z)-PParabolic.Equation.pFlux p (G j z))
      p.dual.q (volume.restrict C') := (hFluxmem i).sub (hFluxmem j)
  have hIdentity (i j : ℕ) :
      (∫ z in C, χ z ^ (2*m) *
        inner ℝ (PParabolic.Equation.pFlux p (G i z)-PParabolic.Equation.pFlux p (G j z)) (G i z-G j z)) =
      (1/2 : ℝ) * (∫ z in C,
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => χ y ^ (2*m)) z *
          (v i z-v j z)^2) -
      (2*m : ℝ) * (∫ z in C,
        χ z ^ (2*m-1) * (v i z-v j z) *
          inner ℝ (PParabolic.Equation.pFlux p (G i z)-PParabolic.Equation.pFlux p (G j z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z)) := by
    exact DR101_test_identity hn p hV (hG i) (hG j)
      hC hC' hCC' hC'V hh0 hbuffer hc hs hks hnκ hiκ
      hχ hcχ hsχ hχrange m hm hpm (hWtwo i j) (hJ i j)
  have hPairdist := dr101_pair_distance_tendsto hC'
    (hC'V.trans hVU) (fun j => (hP j).1) hlim
  have hBexport := hbounds.1
  rcases hBexport with ⟨B,hB,hFluxPair⟩
  have hBnorm (i j : ℕ) :
      (eLpNorm (fun z => PParabolic.Equation.pFlux p (G i z)-PParabolic.Equation.pFlux p (G j z))
        p.dual.q (volume.restrict C)).toReal ≤ B := by
    have hfinite : eLpNorm
        (fun z => PParabolic.Equation.pFlux p (G i z)-PParabolic.Equation.pFlux p (G j z)) p.dual.q
        (volume.restrict C) ≠ ∞ := by
      have hFi : MemLp (fun z => PParabolic.Equation.pFlux p (G i z)) p.dual.q
          (volume.restrict C) := by
        have hGi : MemLp (G i) p.q (volume.restrict C) :=
          ((hG i).1.memLp_compact hV hC (hCC'.trans hC'V)).2
        exact PParabolic.Equation.Internal.memLp_pFlux p hGi
      have hFj : MemLp (fun z => PParabolic.Equation.pFlux p (G j z)) p.dual.q
          (volume.restrict C) := by
        have hGj : MemLp (G j) p.q (volume.restrict C) :=
          ((hG j).1.memLp_compact hV hC (hCC'.trans hC'V)).2
        exact PParabolic.Equation.Internal.memLp_pFlux p hGj
      exact ((hFi.sub hFj).eLpNorm_ne_top)
    have hh := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) (hFluxPair i j)
    rw [ENNReal.toReal_ofReal hB] at hh
    exact hh
  have hdefectBound (ij : ℕ × ℕ) :
      0 ≤ (∫ z in Q0,
        inner ℝ (PParabolic.Equation.pFlux p (G ij.1 z)-PParabolic.Equation.pFlux p (G ij.2 z))
          (G ij.1 z-G ij.2 z)) ∧
      (∫ z in Q0,
        inner ℝ (PParabolic.Equation.pFlux p (G ij.1 z)-PParabolic.Equation.pFlux p (G ij.2 z))
          (G ij.1 z-G ij.2 z)) ≤
        (∫ z in C,
          χ z ^ (2*m) * inner ℝ (PParabolic.Equation.pFlux p (G ij.1 z)-PParabolic.Equation.pFlux p (G ij.2 z))
            (G ij.1 z-G ij.2 z)) ∧
      (∫ z in Q0,
        inner ℝ (PParabolic.Equation.pFlux p (G ij.1 z)-PParabolic.Equation.pFlux p (G ij.2 z))
          (G ij.1 z-G ij.2 z)) ≤
        (1/2 : ℝ) * (dr101_pair_distance C' v ij.1 ij.2)^2 *
            (∫ z in C,
              |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => χ y ^ (2*m)) z|) +
          (2*m : ℝ) * dr101_pair_distance C' v ij.1 ij.2 *
            (eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ) p.q
              (volume.restrict C)).toReal * B ∧
      0 ≤ ∫ z in C, χ z ^ (2*m) *
        inner ℝ (PParabolic.Equation.pFlux p (G ij.1 z)-PParabolic.Equation.pFlux p (G ij.2 z))
          (G ij.1 z-G ij.2 z) ∧
      (∫ z in C, χ z ^ (2*m) *
        inner ℝ (PParabolic.Equation.pFlux p (G ij.1 z)-PParabolic.Equation.pFlux p (G ij.2 z))
          (G ij.1 z-G ij.2 z)) ≤
        (1/2 : ℝ) * (dr101_pair_distance C' v ij.1 ij.2)^2 *
            (∫ z in C,
              |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => χ y ^ (2*m)) z|) +
          (2*m : ℝ) * dr101_pair_distance C' v ij.1 ij.2 *
            (eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ) p.q
              (volume.restrict C)).toReal * B := by
    let J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
      fun z => PParabolic.Equation.pFlux p (G ij.1 z)-PParabolic.Equation.pFlux p (G ij.2 z)
    let D : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => G ij.1 z-G ij.2 z
    let f : PParabolic.Space n × ℝ → ℝ := fun z => χ z ^ (2*m) * inner ℝ (J z) (D z)
    have hGmemC (j : ℕ) : MemLp (G j) p.q (volume.restrict C) :=
      ((hG j).1.memLp_compact hV hC (hCC'.trans hC'V)).2
    have hFmemC (j : ℕ) : MemLp (fun z => PParabolic.Equation.pFlux p (G j z))
        p.dual.q (volume.restrict C) := PParabolic.Equation.Internal.memLp_pFlux p (hGmemC j)
    have hJmemC : MemLp J p.dual.q (volume.restrict C) := by
      exact (hFmemC ij.1).sub (hFmemC ij.2)
    have hDmemC : MemLp D p.q (volume.restrict C) :=
      (hGmemC ij.1).sub (hGmemC ij.2)
    have hinner : Integrable (fun z => inner ℝ (J z) (D z))
        (volume.restrict C) := PParabolic.Analysis.Internal.integrable_dual_inner p hJmemC hDmemC
    have hχsm : AEStronglyMeasurable (fun z => χ z ^ (2*m))
        (volume.restrict C) :=
      (hχ.continuous.pow (2*m)).aestronglyMeasurable
    have hpbound : ∀ᵐ z ∂volume.restrict C,
        ‖χ z ^ (2*m)‖ ≤ 1 := by
      filter_upwards [] with z
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hχrange z).1 _)]
      exact pow_le_one₀ (hχrange z).1 (hχrange z).2
    have hfint : Integrable f (volume.restrict C) := by
      have hmul := hinner.bdd_mul hχsm hpbound
      simpa only [f,J,D,Pi.sub_apply] using hmul
    have hnonnegAE : 0 ≤ᵐ[volume.restrict C] f := by
      filter_upwards [] with z
      have hmono := PParabolic.Equation.Internal.pFlux_monotone p (G ij.1 z) (G ij.2 z)
      have hpow : 0 ≤ χ z ^ (2*m) := pow_nonneg (hχrange z).1 _
      simpa only [Pi.zero_apply,f,J,D,Pi.sub_apply] using mul_nonneg hpow hmono
    have hC0 := setIntegral_mono_set hfint hnonnegAE
      (Eventually.of_forall (fun z hz => hQ0C hz))
    have hQ0eq :
        (∫ z in Q0,
          inner ℝ (PParabolic.Equation.pFlux p (G ij.1 z)-PParabolic.Equation.pFlux p (G ij.2 z))
            (G ij.1 z-G ij.2 z)) = ∫ z in Q0, f z := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hQ0meas] with z hz
      have hχz := hχone z hz
      simp only [f,J,D]
      rw [hχz]
      simp
    have hDnonneg : 0 ≤ ∫ z in Q0,
        inner ℝ (PParabolic.Equation.pFlux p (G ij.1 z)-PParabolic.Equation.pFlux p (G ij.2 z))
          (G ij.1 z-G ij.2 z) := by
      apply integral_nonneg_of_ae
      filter_upwards [] with z
      exact PParabolic.Equation.Internal.pFlux_monotone p (G ij.1 z) (G ij.2 z)
    let T : ℝ := (1/2 : ℝ) * (∫ z in C,
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => χ y ^ (2*m)) z *
        (v ij.1 z-v ij.2 z)^2)
    let S : ℝ := (2*m : ℝ) * (∫ z in C,
      χ z ^ (2*m-1) * (v ij.1 z-v ij.2 z) *
        inner ℝ (PParabolic.Equation.pFlux p (G ij.1 z)-PParabolic.Equation.pFlux p (G ij.2 z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z))
    have hIdC : (∫ z in C, f z) = T-S := by
      simpa only [f,J,D,Pi.sub_apply,T,S] using hIdentity ij.1 ij.2
    have htime := hbounds.2.1 ij.1 ij.2
    have hflux := hbounds.2.2 ij.1 ij.2
    have hdnonneg : 0 ≤ dr101_pair_distance C' v ij.1 ij.2 :=
      (dr101_pair_distance_pointwise hC'
        (hC'V.trans hVU) (fun j => (hP j).1) hlim ij.1 ij.2).1
    have hgradnonneg : 0 ≤
        (eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ) p.q
          (volume.restrict C)).toReal := ENNReal.toReal_nonneg
    have hcoefnonneg : 0 ≤ (2*m : ℝ) *
        dr101_pair_distance C' v ij.1 ij.2 *
        (eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ) p.q
          (volume.restrict C)).toReal :=
      mul_nonneg (mul_nonneg (by positivity) hdnonneg) hgradnonneg
    have hfluxB : |S| ≤ (2*m : ℝ) *
        dr101_pair_distance C' v ij.1 ij.2 *
        (eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ) p.q
          (volume.restrict C)).toReal * B := by
      dsimp [S]
      calc
        |(2*m : ℝ) * (∫ z in C,
            χ z ^ (2*m-1) * (v ij.1 z-v ij.2 z) *
              inner ℝ (PParabolic.Equation.pFlux p (G ij.1 z)-PParabolic.Equation.pFlux p (G ij.2 z))
                (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ z))| ≤
            (2*m : ℝ) * dr101_pair_distance C' v ij.1 ij.2 *
              (eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ) p.q
                (volume.restrict C)).toReal *
              (eLpNorm (fun z => PParabolic.Equation.pFlux p (G ij.1 z)-PParabolic.Equation.pFlux p (G ij.2 z))
                p.dual.q (volume.restrict C)).toReal := hflux
        _ ≤ (2*m : ℝ) * dr101_pair_distance C' v ij.1 ij.2 *
              (eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ) p.q
                (volume.restrict C)).toReal * B := by
          have hn := mul_le_mul_of_nonneg_left (hBnorm ij.1 ij.2)
            hcoefnonneg
          nlinarith [hn]
    have hsum : |T-S| ≤ |T|+|S| := by
      have hh := abs_sub_le T 0 S
      simpa only [sub_zero, zero_sub, abs_neg, add_comm] using hh
    have hwhole : (∫ z in C, f z) ≤
        (1/2 : ℝ) * (dr101_pair_distance C' v ij.1 ij.2)^2 *
            (∫ z in C,
              |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => χ y ^ (2*m)) z|) +
        (2*m : ℝ) * dr101_pair_distance C' v ij.1 ij.2 *
            (eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ) p.q
              (volume.restrict C)).toReal * B := by
      rw [hIdC]
      have htime' : |T| ≤ (1/2 : ℝ) *
          (dr101_pair_distance C' v ij.1 ij.2)^2 *
            (∫ z in C,
              |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => χ y ^ (2*m)) z|) := by
        simpa only [T, dr101_pair_distance] using htime
      calc
        T-S ≤ |T-S| := le_abs_self _
        _ ≤ |T|+|S| := hsum
        _ ≤ (1/2 : ℝ) *
              (dr101_pair_distance C' v ij.1 ij.2)^2 *
                (∫ z in C,
                  |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => χ y ^ (2*m)) z|) +
              ((2*m : ℝ) * dr101_pair_distance C' v ij.1 ij.2 *
                (eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ) p.q
                  (volume.restrict C)).toReal * B) :=
          add_le_add htime' hfluxB
    have hDom :
        (∫ z in Q0,
          inner ℝ (PParabolic.Equation.pFlux p (G ij.1 z)-PParabolic.Equation.pFlux p (G ij.2 z))
            (G ij.1 z-G ij.2 z)) ≤
        ∫ z in C,
          χ z ^ (2*m) * inner ℝ (PParabolic.Equation.pFlux p (G ij.1 z)-PParabolic.Equation.pFlux p (G ij.2 z))
            (G ij.1 z-G ij.2 z) := by
      calc
        _ = ∫ z in Q0, f z := hQ0eq
        _ ≤ ∫ z in C, f z := hC0
        _ = _ := by
          exact integral_congr_ae (Eventually.of_forall fun z => rfl)
    have hDle :
        (∫ z in Q0,
          inner ℝ (PParabolic.Equation.pFlux p (G ij.1 z)-PParabolic.Equation.pFlux p (G ij.2 z))
            (G ij.1 z-G ij.2 z)) ≤
        (1/2 : ℝ) * (dr101_pair_distance C' v ij.1 ij.2)^2 *
            (∫ z in C,
              |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => χ y ^ (2*m)) z|) +
        (2*m : ℝ) * dr101_pair_distance C' v ij.1 ij.2 *
            (eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ) p.q
              (volume.restrict C)).toReal * B := by
      calc
        _ = ∫ z in Q0, f z := hQ0eq
        _ ≤ ∫ z in C, f z := hC0
        _ ≤ _ := hwhole
    have hweightNonneg : 0 ≤ ∫ z in C, f z :=
      integral_nonneg_of_ae hnonnegAE
    exact ⟨hDnonneg,hDom,hDle,hweightNonneg,hwhole⟩
  have herrorTendsto : Tendsto
      (fun ij : ℕ × ℕ =>
        (1/2 : ℝ) * (dr101_pair_distance C' v ij.1 ij.2)^2 *
            (∫ z in C,
              |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => χ y ^ (2*m)) z|) +
        (2*m : ℝ) * dr101_pair_distance C' v ij.1 ij.2 *
            (eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ) p.q
              (volume.restrict C)).toReal * B)
      (atTop ×ˢ atTop) (𝓝 0) := by
    let d : ℕ × ℕ → ℝ := fun ij => dr101_pair_distance C' v ij.1 ij.2
    have hd : Tendsto d (atTop ×ˢ atTop) (𝓝 0) := by
      simpa only [d] using hPairdist
    have hd2 := hd.pow 2
    have htime' := hd2.const_mul
      ((1/2 : ℝ) * (∫ z in C,
        |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => χ y ^ (2*m)) z|))
    have hflux' := hd.const_mul
      ((2*m : ℝ) * (eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ) p.q
        (volume.restrict C)).toReal * B)
    have hsum := htime'.add hflux'
    simpa [d, mul_assoc, mul_left_comm, mul_comm] using hsum
  have hDnonneg : ∀ ij : ℕ × ℕ, 0 ≤
      ∫ z in Q0,
        inner ℝ (PParabolic.Equation.pFlux p (G ij.1 z)-PParabolic.Equation.pFlux p (G ij.2 z))
          (G ij.1 z-G ij.2 z) := fun ij => (hdefectBound ij).1
  have hDomination (ij : ℕ × ℕ) :
      (∫ z in Q0,
        inner ℝ (PParabolic.Equation.pFlux p (G ij.1 z)-PParabolic.Equation.pFlux p (G ij.2 z))
          (G ij.1 z-G ij.2 z)) ≤
      ∫ z in C, χ z ^ (2*m) *
        inner ℝ (PParabolic.Equation.pFlux p (G ij.1 z)-PParabolic.Equation.pFlux p (G ij.2 z))
          (G ij.1 z-G ij.2 z) := (hdefectBound ij).2.1
  have hDlim : Tendsto
      (fun ij : ℕ × ℕ =>
        ∫ z in Q0,
          inner ℝ (PParabolic.Equation.pFlux p (G ij.1 z)-PParabolic.Equation.pFlux p (G ij.2 z))
            (G ij.1 z-G ij.2 z))
      (atTop ×ˢ atTop) (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hsmall := herrorTendsto.eventually (Iio_mem_nhds hε)
    filter_upwards [hsmall] with ij hij
    have hle := (hdefectBound ij).2.2.1
    have hdist : dist
        (∫ z in Q0,
          inner ℝ (PParabolic.Equation.pFlux p (G ij.1 z)-PParabolic.Equation.pFlux p (G ij.2 z))
            (G ij.1 z-G ij.2 z)) 0 < ε := by
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (hDnonneg ij)]
      exact lt_of_le_of_lt hle hij
    exact hdist
  have hWeightedNonneg : ∀ ij : ℕ × ℕ, 0 ≤
      ∫ z in C, χ z ^ (2*m) *
        inner ℝ (PParabolic.Equation.pFlux p (G ij.1 z)-PParabolic.Equation.pFlux p (G ij.2 z))
          (G ij.1 z-G ij.2 z) := by
    intro ij
    exact (hdefectBound ij).2.2.2.1
  have hWeightedUpper : ∀ ij : ℕ × ℕ,
      (∫ z in C, χ z ^ (2*m) *
        inner ℝ (PParabolic.Equation.pFlux p (G ij.1 z)-PParabolic.Equation.pFlux p (G ij.2 z))
          (G ij.1 z-G ij.2 z)) ≤
      (1/2 : ℝ) * (dr101_pair_distance C' v ij.1 ij.2)^2 *
          (∫ z in C, |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => χ y ^ (2*m)) z|) +
        (2*m : ℝ) * dr101_pair_distance C' v ij.1 ij.2 *
          (eLpNorm (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient χ) p.q
            (volume.restrict C)).toReal * B := by
    intro ij
    exact (hdefectBound ij).2.2.2.2
  have hWeightedLim : Tendsto
      (fun ij : ℕ × ℕ =>
        ∫ z in C, χ z ^ (2*m) *
          inner ℝ (PParabolic.Equation.pFlux p (G ij.1 z)-PParabolic.Equation.pFlux p (G ij.2 z))
            (G ij.1 z-G ij.2 z))
      (atTop ×ˢ atTop) (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      herrorTendsto (fun ij => hWeightedNonneg ij)
      (fun ij => hWeightedUpper ij)
  exact ⟨G,hGcoh,hG,hbounds.1,hbounds.2.1,hbounds.2.2,
    hDnonneg,hDomination,
    (by simpa only [dr101_pair_distance] using hPairdist),hDlim,
    hWeightedNonneg,hWeightedLim,hSameDomainBounds.2.1,hSameDomainBounds.2.2⟩

end Wiener.Resolutivity
